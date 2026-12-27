import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s27517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 14630469648) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 945866978798223434) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 8560181056392919564330) (lf 7852679219) (lf 7852679219))) (node (node (lf 40133315338245) (lf 3539321) (lf 40133315338245) (lf 40133315338245)) (node (lf 92487031319406406334308386) (lf 136351522422836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134419) (lf 891787497708126216) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259417144) (lf 9002902928456405270596) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224996691971784712) (lf 878301993364799516) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135252212596886) (lf 8265123239698251857992) (lf 135252212596886) (lf 135252212596886)) (node (lf 1843297) (lf 8707745985290935238668) (lf 1843297) (lf 1843297)) (lf 2105567)) (node (node (lf 31338296188949) (lf 878301994975412276) (lf 31338296188949) (lf 31338296188949)) (node (lf 1728707) (lf 14965735460) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 93462246801444) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 1319069) (lf 113259898847256) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 630578717038575624) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727329415221) (lf 108863597101106) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 119860189937736) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 7748524298456525225992) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 129755660517446) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 74773166325768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 891794094777729044) (lf 1925349) (lf 1925349)) (lf 17249018081)) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 47833655336967) (lf 882796792805621798) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255266891) (lf 127550328602660) (lf 8255266891) (lf 8255266891)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1116976278525575192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062962225558880396) (lf 8707529810309797806088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712114405) (lf 891820483057057848) (lf 16712114405) (lf 16712114405))) (node (node (lf 42332338626571) (lf 119859854393360) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 666609714423037964) (lf 15101255833) (lf 15101255833)) (node (lf 14020102025499227619436) (lf 134156257230956) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 99516339658901) (lf 13826023502) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064504349) (lf 76972189581324) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 846758097833099284) (lf 7852597349) (lf 7852597349)) (lf 3408135)) (node (node (lf 15944730714125) (lf 113262784806990) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 11946156082) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1098987168514752548) (lf 68727060930637) (lf 68727060930637)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 13825065006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101173961) (lf 9002758780282980319240) (lf 15101173961) (lf 15101173961)) (node (lf 16712130791) (lf 16375513144) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 900827138058944536) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 963869282075574318) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 7305676342096147333132) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054703804)) (node (node (lf 5838659591) (lf 16644595832) (lf 5838659591) (lf 5838659591)) (node (lf 1135011022429913244) (lf 81370236256276) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449944167) (lf 8560181044298291658772) (lf 7449944167) (lf 7449944167)) (lf 3522833)) (node (node (lf 103914654638221) (lf 138551552344176) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490512009) (lf 1004411581708681284) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 8707745999584586399782) (lf 7584210991) (lf 7584210991)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 1269903) (lf 16912449552) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 14093639762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 882803388063350834) (lf 7718199347) (lf 7718199347))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 123157516910646) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 1098953083654176776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 115461874925636) (lf 16712130793) (lf 16712130793))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136309) (lf 8265105228598277226574) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922144) (lf 111060070252556) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2023663)) (node (node (lf 10330428900450345598984) (lf 1008913530995081268) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681079912863791333380) (lf 122608834625572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 1098971775351734308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 10201464856) (lf 1335331) (lf 1335331)) (node (lf 1495237412451287052) (lf 76974940848136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 68727329300533) (lf 111062620389426) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9597722763) (lf 286736) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 138551887888456) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 111059801817096) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 9003074066341757288518) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001394393267) (lf 801715506838388744) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1098959680723779604) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 6107389979) (lf 918844288233209928) (lf 6107389979) (lf 6107389979)) (node (lf 98530627489893313900199942) (lf 1004418176765280294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 12616957988) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 109961632350236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 801715503818375176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443547829) (lf 1062957271447273528) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797105876965343236) (lf 13087146000) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025196665124454420) (lf 14630649946) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2040009) (lf 8707529812508821061644) (lf 2040009) (lf 2040009)) (lf 14020102025498824900668)) (node (node (lf 12147957909) (lf 14631329882) (lf 12147957909) (lf 12147957909)) (node (lf 1423205656064114740) (lf 1004411577950584844) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7315693637) (lf 1062930883168108564) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 33537050976269) (lf 117660831318102) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 122608834625592) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 15570108452) (lf 139104127639757) (lf 139104127639757)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 128655344099490) (lf 917550) (lf 128655344099490) (lf 128655344099490)) (node (lf 15034073288) (lf 7453250292487068925960) (lf 15034073288) (lf 15034073288)) (node (lf 16577781975) (lf 8560172059089269456956) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 981891931351760920) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508503) (lf 1135043453861691438) (lf 65424767508503) (lf 65424767508503)) (node (lf 1126021967331868826) (lf 882782497342423052) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056879)) (node (node (lf 12282175639) (lf 107214597963822) (lf 12282175639) (lf 12282175639)) (node (lf 1548449) (lf 891794096455729172) (lf 1548449) (lf 1548449)) (node (lf 7986798631) (lf 8707773011286746021908) (lf 7986798631) (lf 7986798631)) (lf 3326229)) (node (node (lf 846764701413228692) (lf 1008889885857349648) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15638012101) (lf 14966882372) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 801734195918815274) (lf 16040911055) (lf 16040911055)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 15570108511) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880275) (lf 1062947375842525234) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 3506557) (lf 10268778629) (lf 10268778629)) (node (lf 102816619585683) (lf 109963645616186) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400389) (lf 7305793433487435923464) (lf 16443400389) (lf 16443400389)) (node (lf 17249018089) (lf 129755526299716) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570453523) (lf 107212853608476) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058262908980) (lf 9150593986731289870426) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 942181) (lf 134149814779916) (lf 942181) (lf 942181)) (lf 8658067569)) (node (node (lf 88520954912905) (lf 963877534855512118) (lf 88520954912905) (lf 88520954912905)) (node (lf 13490495621) (lf 778276) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 891810587452260388) (lf 15638257865) (lf 15638257865)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 819738698689396760) (lf 417827) (lf 417827)) (node (lf 15906480331) (lf 6272559592575707807752) (lf 15906480331) (lf 15906480331)) (node (lf 13724936103172250566708) (lf 9003056040948131495986) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11476787339) (lf 107214463729680) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 136353133035596) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 8707809033486695284744) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 134153975529546) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836929063844724740) (lf 13423108168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 1004411577682149384) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 9002776801278559600660) (lf 1990891) (lf 1990891)) (lf 3260675)) (node (node (lf 14698127515) (lf 109962102440008) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 1062972118746890278) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 909834881834975268) (lf 16846250187) (lf 16846250187)) (lf 3457327))) (node (node (node (lf 882786900221427845) (lf 3178861) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197967) (lf 909801896485879816) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 1062958370958917688) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 878287699444989976) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 891789696731217932) (lf 15101141145) (lf 15101141145)) (lf 141304224719085)) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (node (lf 16980091067) (lf 14966423564) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 9002857866071852417044) (lf 6778560549) (lf 6778560549)) (lf 3244301)) (node (node (lf 10478020867438799962124) (lf 119859854573658) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490512069) (lf 1826872) (lf 13490512069) (lf 13490512069)) (node (lf 130307833233612) (lf 1099005860212703268) (lf 130307833233612) (lf 130307833233612)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 102266661453876) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 7231925392399170682888) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 127555966140476) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 1116999920173121560) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 963869283820683316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1044912086343680012) (lf 794719) (lf 794719)) (lf 974959)) (node (node (lf 14429642887) (lf 117660831105070) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 945837291984273428) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3490073)) (node (node (lf 270363) (lf 376848) (lf 270363) (lf 270363)) (node (lf 1646729) (lf 909835982755938374) (lf 1646729) (lf 1646729)) (node (lf 13577380161132323242088) (lf 882798990016839722) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 100065759117336) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 16375513151) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 107764085456946) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 136351925076026) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007189) (lf 8560172030501967134728) (lf 2007189) (lf 2007189)) (node (lf 8389615707) (lf 9003074065242245660740) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1335342) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 630578720997998600) (lf 33539064422427) (lf 33539064422427)) (node (lf 942147) (lf 801722100888141844) (lf 942147) (lf 942147)) (lf 8657969249)) (node (node (lf 720660063086346376) (lf 107214598438966) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 1004396186532397094) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 103358120001572) (lf 1925227) (lf 1925227)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 1315079680977813508) (lf 810731503327019032) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15906480325) (lf 7305577260705321746440) (lf 15906480325) (lf 15906480325)) (node (lf 16443662517) (lf 12616958008) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624500363) (lf 109964249595920) (lf 13624500363) (lf 13624500363)) (node (lf 64325524332597) (lf 13825343566) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 8707908112678497615880) (lf 1761481) (lf 1761481)) (node (lf 68727732084845) (lf 8707908153360427843666) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876947) (lf 13691543628) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486450842) (lf 14966390792) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990819) (lf 7305712375291212873748) (lf 1990819) (lf 1990819)) (lf 3326211)) (node (node (lf 14698111115) (lf 963882483530252364) (lf 14698111115) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 11409285162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1098986069003108388) (lf 1941613) (lf 1941613)) (lf 3277107))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 1908873) (lf 12214255662) (lf 1908873) (lf 1908873)) (node (lf 8781650092016033906830) (lf 1062924286098178056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 14093533240) (lf 7986798679) (lf 7986798679))) (node (node (lf 918820095354028164) (lf 13087473688) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134152566751380) (lf 138555109113976) (lf 134152566751380) (lf 134152566751380)) (node (lf 67626072694859) (lf 1098955282677268492) (lf 67626072694859) (lf 67626072694859)) (lf 1153060609606975724)) (node (node (lf 1677910023) (lf 1597552) (lf 1677910023) (lf 1677910023)) (node (lf 12685058205) (lf 747678908379611156) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 8560172037099036901396) (lf 16443613413) (lf 16443613413)) (lf 3408145)) (node (node (lf 103914386186389) (lf 1117015865977405536) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646791) (lf 12616982588) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 6936777503711955402790) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594819598) (lf 117659824472116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 8560090965708674318344) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621024313) (lf 7453376426261984362564) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 18143082815497) (lf 10469531676) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418967) (lf 8043681238323460374586) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 9002857861673805905932) (lf 1843423) (lf 1843423)) (lf 115457138689183988937637950)) (node (node (lf 13745439023113) (lf 7516741678) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 1044916484390510612) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 846767993437601828) (lf 16577781959) (lf 16577781959)) (lf 3440925)) (node (node (lf 221199) (lf 13422362640) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 13288333382) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723048) (lf 7305793452179133595690) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375433))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 15033171984) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 13556768842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986896947) (lf 129753781469226) (lf 7986896947) (lf 7986896947))) (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (node (lf 92487031301390908245950482) (lf 138550545711156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 9127264264) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125199416) (lf 111063828348996) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971768328) (lf 878304192388087836) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135252212498582) (lf 9298276015816687157320) (lf 135252212498582) (lf 135252212498582)) (node (lf 193522637217886) (lf 9002893890470824935436) (lf 193522637217886) (lf 193522637217886)) (lf 2056439)) (node (node (lf 31337759285257) (lf 900827139937992756) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 107758515421220) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 882798990016725028) (lf 66528037642343) (lf 66528037642343)) (lf 3408159))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 7231754255613330292744) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867109) (lf 8560181060790966075442) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033287691) (lf 1335363) (lf 5033287691) (lf 5033287691)) (node (lf 31339638579237) (lf 123158724870216) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 108860778528776) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 134153707094086) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 122604673597448) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 9932406804) (lf 1990885) (lf 1990885)) (lf 2105593)) (node (node (lf 6107144219) (lf 981891933633462330) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 1004410480183771174) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 129749620293668) (lf 7181262891) (lf 7181262891)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 10469359644) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9002677715489687502856) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 909834881834975288) (lf 16712114357) (lf 16712114357))) (node (node (lf 42333143932939) (lf 123156241842192) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325524299813) (lf 14362214486) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843401) (lf 7231790286609372577804) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658419772) (lf 9003074085033454960744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537345173) (lf 14362632278) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860085) (lf 1004393985764278284) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 882786895388934164) (lf 7047258181) (lf 7047258181)) (lf 3457287)) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259987013) (lf 14966734898) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 13556596772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 3482023) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10994736881380117200906) (lf 14362001454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159128408264) (lf 765686707202113544) (lf 123159128408264) (lf 123159128408264)) (node (lf 16712130743) (lf 1062977062656868408) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 927848735823216664) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 1008905279020367918) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407790235) (lf 801717703244398604) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609204256956)) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 882786895388991508) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 8707754996888236507156) (lf 7986815079) (lf 7986815079)) (lf 3178773)) (node (node (lf 103914386137229) (lf 1135043458626453624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 909834883244310596) (lf 1646789) (lf 1646789)) (node (lf 7449927727) (lf 8707755006783841157158) (lf 7449927727) (lf 7449927727)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 1826971) (lf 918833285130780688) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 14966997074) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 891810587452309554) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133602945179827) (lf 12214730806) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728709) (lf 7231970428395444469768) (lf 1728709) (lf 1728709)) (node (lf 141303956283625) (lf 8560235113882099269700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 8265123242996786741326) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922144) (lf 115458116829196) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1153058960071049438)) (node (node (lf 84122774184073) (lf 107214464221236) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940559313576148996) (lf 111057050353700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 97860293378084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 136349643374616) (lf 303139) (lf 303139)) (node (lf 1495254455082893324) (lf 8559919828922833928200) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13724936103172250681396) (lf 115460666966066) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10403029131) (lf 1335312) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 117661435084876) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650899) (lf 8560199052099731406856) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 115462277578826) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496389) (lf 12483584058) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399583387) (lf 74773166489608) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 7231871355800711905300) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 10537361555) (lf 963880284506996808) (lf 10537361555) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 11140849702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 1044938474622779428) (lf 15906726059) (lf 15906726059)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 117658213859356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 74770549080072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298276040563618513076) (lf 1098986069003108408) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887797112474035109892) (lf 136350381572112) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996995733) (lf 136354072559706) (lf 103915996995733) (lf 103915996995733)) (node (lf 1646745) (lf 801717702841630732) (lf 1646745) (lf 1646745)) (lf 139105067245805)) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (node (lf 11658900734477227950108) (lf 945832893937762316) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693605) (lf 1098959680723943444) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 85835946946058649289785356) (lf 1117010368419266646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1477237857281687620) (lf 111057050353720) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104127590605) (lf 15838576676) (lf 139104127590605) (lf 139104127590605)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 128654337392778) (lf 16643981358) (lf 128654337392778) (lf 128654337392778)) (node (lf 15034056904) (lf 93467615510536) (lf 15034056904) (lf 15034056904)) (node (lf 16577781943) (lf 9002893916859104002108) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 1008913529116033048) (lf 3154239495) (lf 3154239495)) (node (lf 30239992635415) (lf 819754095744565300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331803290) (lf 891789696731381772) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056863)) (node (node (lf 12282159251) (lf 107214866432046) (lf 12282159251) (lf 12282159251)) (node (lf 2105533) (lf 1004411578487455764) (lf 2105533) (lf 2105533)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 846764701413228684) (lf 10469212176) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495625) (lf 1044942872669577284) (lf 13490495625) (lf 13490495625)) (node (lf 131407344877774) (lf 7231925411090868355114) (lf 131407344877774) (lf 131407344877774)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 2214830105) (lf 8264843990133075312664) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 15571083368) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880243) (lf 1098976173398360114) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400341) (lf 7453367386077380771848) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284712) (lf 134153572876356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262892568) (lf 1135030259722092640) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 876647) (lf 8707908114877520871436) (lf 876647) (lf 876647)) (lf 8658067553)) (node (node (lf 10805780629) (lf 981891933365026870) (lf 10805780629) (lf 10805780629)) (node (lf 15369609413) (lf 1826852) (lf 15369609413) (lf 15369609413)) (node (lf 16712016101) (lf 11945787428) (lf 16712016101) (lf 16712016101)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 1008889885857529880) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 6567707497755597504520) (lf 13758980237) (lf 13758980237)) (node (lf 139104933028083) (lf 882808885621522488) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 100066497314832) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 117661569302606) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 127552476479496) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 127557442535506) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931262867980292) (lf 13422362691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 945830694914506760) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 801722101290909716) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 12550627475) (lf 109964249923656) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 1099000915765919782) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 13153894436) (lf 16846250155) (lf 16846250155)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 1368201) (lf 138548935098396) (lf 1368201) (lf 1368201)) (node (lf 16040714439) (lf 945830694041714696) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 1098987168514752568) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095354028164) (lf 10200834072) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103366241173652) (lf 138553498501216) (lf 103366241173652) (lf 103366241173652)) (node (lf 16711950489) (lf 9395535884) (lf 16711950489) (lf 16711950489)) (lf 141304224719037)) (node (node (lf 6641530511650192507012) (lf 917539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399665309) (lf 1044912086343999500) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906709733) (lf 7305793440084505690132) (lf 15906709733) (lf 15906709733)) (lf 3293453)) (node (node (lf 10478020865789331144716) (lf 1117012567442522202) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512069) (lf 127550328922168) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817676) (lf 1099008059235991588) (lf 138554371817676) (lf 138554371817676)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 109963242962996) (lf 61026049810471) (lf 61026049810471)) (node (lf 63227757748243) (lf 7305712368694143107080) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295481) (lf 129754989428796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706439) (lf 1135014318682636312) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1008905280094470196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1062926485121597452) (lf 778331) (lf 778331)) (lf 974943)) (node (node (lf 14429905047) (lf 119859854393390) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 1004418175557320724) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3522841)) (node (node (lf 270359) (lf 12080021520) (lf 270359) (lf 270359)) (node (lf 15638012041) (lf 1004413780866187334) (lf 15638012041) (lf 15638012041)) (node (lf 13577380161132323242088) (lf 11408965674) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1138823) (lf 1138823)) (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 16375513183) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 8560172053591711318066) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 112163608428616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443285653) (lf 8707745983091911983112) (lf 16443285653) (lf 16443285653)) (node (lf 8389615675) (lf 115462009143366) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 548910) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 666607515869544456) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 81367618846740) (lf 942115) (lf 942115)) (lf 17249050873)) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1004400584578973734) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255283307) (lf 107756703383588) (lf 8255283307) (lf 8255283307)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 1315106070263537698) (lf 9297969744653746339864) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 13758931085) (lf 7453151213295266594824) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028069) (lf 1044938474622779448) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7453250302387237781643) (lf 112163272884240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 136353267253326) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 9003056017858387312648) (lf 2040023) (lf 2040023)) (node (lf 68727732019261) (lf 9003074072938827055186) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 99516339626131) (lf 13690830915) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126003273486385306) (lf 1044909887320743944) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8929278100447367282850) (lf 97866467393556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 14698373275) (lf 1117004870861127756) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 14966669354) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 13288128548) (lf 68727060930667) (lf 68727060930667)) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 15570616456) (lf 12482723886) (lf 15570616456) (lf 15570616456)) (node (lf 13893214409) (lf 1098953083654012936) (lf 13893214409) (lf 13893214409)) (node (lf 7986798647) (lf 1062964968028782648) (lf 7986798647) (lf 7986798647))) (node (node (lf 112160656171140) (lf 107212584632344) (lf 112160656171140) (lf 112160656171140)) (node (lf 1098981675319574676) (lf 819754091852234798) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 50033349713947) (lf 6936723446222775697420) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513900345131196)) (node (node (lf 3691192343) (lf 16643981347) (lf 3691192343) (lf 3691192343)) (node (lf 16980091061) (lf 1004393986301149204) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 8707745989688981749780) (lf 15906676933) (lf 15906676933)) (lf 3440913)) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012103) (lf 12617244732) (lf 15638012103) (lf 15638012103)) (node (lf 7584211051) (lf 11140530214) (lf 7584211051) (lf 7584211051)) (lf 3178813))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 8707664918298619166728) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515496) (lf 108864805060676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035172900632860393480) (lf 13087506460) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 8265069188806141919290) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 7305793435686459179020) (lf 1827035) (lf 1827035)) (lf 2105595)) (node (node (lf 31337759301653) (lf 13087146030) (lf 31337759301653) (lf 31337759301653)) (node (lf 1614019) (lf 1062972117538930708) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 882796790993436708) (lf 16577781927) (lf 16577781927)) (lf 3473693)) (node (node (lf 188431) (lf 13690830864) (lf 188431) (lf 188431)) (node (lf 58829040082955) (lf 14966898758) (lf 58829040082955) (lf 58829040082955)) (node (lf 1657395039200706664) (lf 107763548586026) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490121))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 917520) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 14966931530) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255332435) (lf 134151828045866) (lf 8255332435) (lf 8255332435))) (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319405306755432466) (lf 109963377180726) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 1044909887320424456) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 8560199085085080240196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 900827138327379996) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 8265105227498765598796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818464) (lf 8560181039900245147660) (lf 193520556818464) (lf 193520556818464)) (lf 2056431)) (node (node (lf 10330320810210796666888) (lf 918833290969448500) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940561512800755778) (lf 122608700391460) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642341) (lf 11408850980) (lf 66528037642341) (lf 66528037642341)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 1319065) (lf 119856968712216) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 7305541231908302716936) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 8707755013380910923826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885902347) (lf 138551552344099) (lf 2885902347) (lf 2885902347)) (node (lf 31339638579221) (lf 13422690376) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 8707754990291166740488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 8707908146763358076998) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 747672311309844488) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 1044916484390027284) (lf 1876163) (lf 1876163)) (lf 2105569)) (node (node (lf 3959644179) (lf 1008913531397734458) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883271) (lf 1004411579695415334) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040960235) (lf 134148203675684) (lf 16040960235) (lf 16040960235)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 98966515908636) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 747672307484622856) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549861) (lf 13153894456) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944059559941) (lf 123158389325840) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299797) (lf 136353804124246) (lf 64325524299797) (lf 64325524299797)) (node (lf 2040033) (lf 7453151215494289850380) (lf 2040033) (lf 2040033)) (lf 14020102025499227619388)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860061) (lf 76972189745164) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 9932570644) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 107758515421240) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 14093533220) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 14630469678) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13826097352) (lf 7231889363602151653384) (lf 13826097352) (lf 13826097352)) (node (lf 16577880279) (lf 1099008059235991608) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 963859940656201752) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 1116992771199516718) (lf 65424767508531) (lf 65424767508531)) (node (lf 1126021967331868874) (lf 6936777489418304241676) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1056891)) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 882786897200971796) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 9002902902068126203924) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 6936696433977169445004) (lf 702645106632753168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15638012101) (lf 945863680263340100) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 8707809049979369701414) (lf 7449731119) (lf 7449731119)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 1237135) (lf 1008905279020367888) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1044950569250971730) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 11945836594) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268778631) (lf 3441021) (lf 10268778631) (lf 10268778631)) (node (lf 102816485367955) (lf 136351656640566) (lf 102816485367955) (lf 102816485367955)) (node (lf 2007251) (lf 7453331357280361742344) (lf 2007251) (lf 2007251)) (node (lf 17249018101) (lf 8707809066472044118084) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570207763) (lf 1008895937198424092) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 8265123247394833252438) (lf 66524279119897) (lf 66524279119897)) (node (lf 2105569) (lf 127552744914956) (lf 2105569) (lf 2105569)) (lf 2105473)) (node (node (lf 10268893333) (lf 900827140072210486) (lf 10268893333) (lf 10268893333)) (node (lf 11953940561512599404548) (lf 115455096930340) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 846774590507466788) (lf 136904835915977) (lf 136904835915977)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 1495254455082844172) (lf 8707493781512778776584) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 13724918087124272316468) (lf 127555295051826) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476770955) (lf 548880) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 123158993305676) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134423) (lf 8707773004689676255240) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 127556905664586) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393259) (lf 882780298319224840) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 6567806583544469602324) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 10537361547) (lf 981894683016511560) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 14966636582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1098981670956531748) (lf 16040943819) (lf 16040943819)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 12282290311) (lf 123155772080156) (lf 12282290311) (lf 12282290311)) (node (lf 13893198023) (lf 882780298319003656) (lf 13893198023) (lf 13893198023)) (node (lf 8121147507) (lf 13288128568) (lf 8121147507) (lf 8121147507))) (node (node (lf 112710479093899) (lf 136352529055760) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859460787) (lf 138553095848026) (lf 134702859460787) (lf 134702859460787)) (node (lf 2039961) (lf 76969572335628) (lf 2039961) (lf 2039961)) (lf 139105067245757)) (node (node (lf 10537312389) (lf 15033720928) (lf 10537312389) (lf 10537312389)) (node (lf 12685107381) (lf 9395757068) (lf 12685107381) (lf 12685107381)) (node (lf 7852564549) (lf 7231970434992514236436) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 10477894764999764770828) (lf 1135024766928781398) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1477237857281687560) (lf 115455096930360) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1135037413930598604) (lf 16375513124) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3326265))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 16912449582) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 8560054936911655288840) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 111063291478076) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723143) (lf 89620399128600) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 8265060178308352278580) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 909804095509299212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1007735)) (node (node (lf 14429642899) (lf 109964249595950) (lf 14429642899) (lf 14429642899)) (node (lf 2105505) (lf 909808494965243924) (lf 2105505) (lf 2105505)) (node (lf 16040927463) (lf 8707809040083765051412) (lf 16040927463) (lf 16040927463)) (lf 3424537)) (node (node (lf 846763051944411276) (lf 85764994203664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595131529) (lf 1062957271447273535) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 97867943788586) (lf 62129856946281) (lf 62129856946281)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 10200924184) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 15838576735) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 9002857882564526833714) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 6863008549520194945170) (lf 123157785346106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007237) (lf 7748515291257270468616) (lf 2007237) (lf 2007237)) (node (lf 2056315) (lf 8707908145663846449220) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1135043453861691504) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 747678904554389524) (lf 942183) (lf 942183)) (lf 8658034801)) (node (node (lf 10268876937) (lf 1008913531129298998) (lf 10268876937) (lf 10268876937)) (node (lf 13758931077) (lf 127550328922148) (lf 13758931077) (lf 13758931077)) (node (lf 16712016073) (lf 1044932977064558628) (lf 16712016073) (lf 16712016073)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 1116976278525034520) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 666607515399782408) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712114419) (lf 891816085010481208) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476885643) (lf 107214597963792) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 119860592590926) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 129751499767816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 129756465823826) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331460) (lf 13423370312) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846779546229620890) (lf 9127321608) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925283) (lf 6936777493816350752788) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 14698111123) (lf 1117002671837872200) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 882798991828877354) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1044942872669356068) (lf 15772246187) (lf 15772246187)) (lf 3522863))) (node (node (node (lf 1543577607) (lf 3260781) (lf 1543577607) (lf 1543577607)) (node (lf 1908903) (lf 8264952078723155656732) (lf 1908903) (lf 1908903)) (node (lf 13893165199) (lf 9127100424) (lf 13893165199) (lf 13893165199)) (node (lf 7986896983) (lf 13556596792) (lf 7986896983) (lf 7986896983))) (node (node (lf 112159649513604) (lf 10939990040) (lf 112159649513604) (lf 112159649513604)) (node (lf 134153036538034) (lf 16643981424) (lf 134153036538034) (lf 134153036538034)) (node (lf 1117015867253129368) (lf 1044912086343516172) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224653501)) (node (node (lf 1237015) (lf 1335408) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 81370236092436) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443580645) (lf 7453367392674450538516) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 10478020867438799912972) (lf 1135026965952036954) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 128106595147973) (lf 129749620613176) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 7231889380094826070054) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 112162266251316) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470512453668972421186) (lf 7453286321284087955464) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122665) (lf 134153036005436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 113259295359110) (lf 10469269532) (lf 113259295359110) (lf 113259295359110)) (node (lf 100617327796375) (lf 1116992771199991862) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1098955282677432332) (lf 778327) (lf 778327)) (lf 909407)) (node (node (lf 7896026202252887867526) (lf 123158389325870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 9932890132) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8707908119275567382548) (lf 16040911047) (lf 16040911047)) (lf 3375389)) (node (node (lf 270351) (lf 12214255632) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 945864779774967878) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 1062942977796014122) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 109961363914776) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 16376389748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8707746006181656166450) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 113263120072776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154513055892) (lf 9002893888271801679880) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255332443) (lf 8707809067571555745862) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 1597486) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 666607518017028104) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 846758097832935444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050849)) (node (node (lf 1946378259) (lf 900827140340645946) (lf 1946378259) (lf 1946378259)) (node (lf 43435608825863) (lf 122606687027238) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315742795) (lf 108856349229092) (lf 7315742795) (lf 7315742795)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 819738702581776408) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480269) (lf 81372987424776) (lf 15906480269) (lf 15906480269)) (node (lf 16980582645) (lf 1062952873400696888) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 113262784528400) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 138552290541646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761433) (lf 9003074032256896827400) (lf 1761433) (lf 1761433)) (node (lf 70926889558125) (lf 129757942218856) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 13691805772) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 666609717040283660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 8560090972305744085012) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 1044928579018416170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 1044943972181000228) (lf 62129722712141) (lf 62129722712141)) (lf 3326259))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 13422362670) (lf 1400875) (lf 1400875)) (node (lf 15101190349) (lf 7231871349203642138632) (lf 15101190349) (lf 15101190349)) (node (lf 7986667575) (lf 15570108472) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 878301993096364056) (lf 1171471) (lf 1171471)) (node (lf 134153036538004) (lf 918833285130780718) (lf 134153036538004) (lf 134153036538004)) (node (lf 12765696389844703002650) (lf 765688906225369100) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1153060609606975676)) (node (node (lf 5838675991) (lf 16644333688) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 1004396185324437524) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 9002893894868871446548) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 88521223348365) (lf 136352529055856) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512009) (lf 14966816828) (lf 13490512009) (lf 13490512009)) (node (lf 7584211047) (lf 7453367402570055188518) (lf 7584211047) (lf 7584211047)) (lf 3277117))) (node (node (node (lf 40133852209159) (lf 3473785) (lf 40133852209159) (lf 40133852209159)) (node (lf 32439284441139) (lf 123157382692916) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 9002812823478508863496) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515448) (lf 8560181070686570725444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224988445433233416) (lf 107212853067804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617260679318) (lf 7896134315027861192776) (lf 100617260679318) (lf 100617260679318)) (node (lf 1827031) (lf 107761535320076) (lf 1827031) (lf 1827031)) (lf 2105591)) (node (node (lf 31337759301641) (lf 136352529055790) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 1099000914557960212) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 11140382756) (lf 15503777959) (lf 15503777959)) (lf 3490077)) (node (node (lf 778263) (lf 13825064976) (lf 778263) (lf 778263)) (node (lf 58829979639883) (lf 1044943972181205062) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 8560172049193664806954) (lf 1990771) (lf 1990771)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 16643981328) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 1044946171204460618) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255332403) (lf 846774590507515954) (lf 8255332403) (lf 8255332403))) (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619602099) (lf 117659958689846) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 1062924286098341896) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130805) (lf 8707773037675025088580) (lf 16712130805) (lf 16712130805))) (node (node (lf 1543675923) (lf 918823944650850332) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 8265123241897275113548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088922144) (lf 8707754992490189996044) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2056415)) (node (node (lf 10330428900450345598996) (lf 981891933230809140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953832472922519257092) (lf 108858027065380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 1044928579017981988) (lf 66528037642313) (lf 66528037642313)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 1843361) (lf 123155503644696) (lf 1843361) (lf 1843361)) (node (lf 59928551661581) (lf 7453115184498247565320) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528306044981) (lf 9002902918560800620594) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5033517067) (lf 107212852920336) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 136352864600136) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 9002902895471056437256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 9003056051943247773766) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648923) (lf 1004393985495842824) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 1062930883167944724) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 3959644171) (lf 1135014320964337722) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768226848834) (lf 1004413778718703654) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 882808885621522468) (lf 16846266603) (lf 16846266603)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 56628003266567) (lf 100066027552796) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 765686706262540296) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549813) (lf 1044942872669356088) (lf 16980549813) (lf 16980549813))) (node (node (lf 42333143965709) (lf 10939662352) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 123159932829786) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843353) (lf 81373255860236) (lf 1843353) (lf 1843353)) (lf 14020102025499227553852)) (node (node (lf 10268876933) (lf 14631067738) (lf 10268876933) (lf 10268876933)) (node (lf 68723570810909) (lf 891789698409218060) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 1044916484390191124) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 33537319477269) (lf 1008923977362178134) (lf 33537319477269) (lf 33537319477269)) (node (lf 57729259986953) (lf 108858027065400) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 1062964968028782628) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 102266058326154) (lf 15033172014) (lf 102266058326154) (lf 102266058326154)) (node (lf 15034073292) (lf 7305676339897124077576) (lf 15034073292) (lf 15034073292)) (node (lf 16577880247) (lf 107764756545596) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 963877532842246168) (lf 3154239499) (lf 3154239499)) (node (lf 31339772698647) (lf 102262098051118) (lf 31339772698647) (lf 31339772698647)) (node (lf 999919527894007962) (lf 846753699786588172) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056887)) (node (node (lf 10268893319) (lf 107214463729710) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 1004410478975811604) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 111060607123476) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 720662262378037388) (lf 10200743952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490495625) (lf 13154115652) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 129753513033766) (lf 16040943823) (lf 16040943823)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 1008916274136809488) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 113813212455051) (lf 1062964968028889170) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662515) (lf 1044932977064607794) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 133603213615283) (lf 138550679928886) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728661) (lf 103363220307976) (lf 1728661) (lf 1728661)) (node (lf 16712114409) (lf 127556503011396) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570256915) (lf 1008913529384468508) (lf 5570256915) (lf 5570256915)) (node (lf 1405154423445291032) (lf 1008926170815397978) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843361) (lf 129751768203276) (lf 1843361) (lf 1843361)) (lf 8658067577)) (node (node (lf 10268893321) (lf 927848737836482614) (lf 10268893321) (lf 10268893321)) (node (lf 13758963909) (lf 516132) (lf 13758963909) (lf 13758963909)) (node (lf 16712016103) (lf 882803388063301668) (lf 16712016103) (lf 16712016103)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 810731499300438040) (lf 352291) (lf 352291)) (node (lf 13758980293) (lf 666607514057605128) (lf 13758980293) (lf 13758980293)) (node (lf 13724936101522781798452) (lf 134152364916786) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624254603) (lf 1597456) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 13691125836) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 115457848393736) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 129755928952906) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331474) (lf 13422362659) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001394393243) (lf 882780300131205128) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892515) (lf 7231889370199221420052) (lf 1892515) (lf 1892515)) (lf 3227907)) (node (node (lf 12550643867) (lf 1008916280780783688) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 1044926379995160614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 891820483057057828) (lf 16040943787) (lf 16040943787)) (lf 3408175))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 10469900316) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 891787497707962376) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1044943972181000248) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 138551552344080) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 15033303136) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950537) (lf 882782497342259212) (lf 16711950537) (lf 16711950537)) (lf 139105067180221)) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (node (lf 12685107357) (lf 9396019212) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 103364025614356) (lf 7852564517) (lf 7852564517)) (lf 3178765)) (node (node (lf 10478020867438799962132) (lf 1008926176385433690) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1477237857281671176) (lf 778296) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554371817700) (lf 1062977062656868388) (lf 138554371817700) (lf 138554371817700)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 100067638165556) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 8707628889501600137224) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 115461338054716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 107212585173016) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 918833287546896436) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 9395699724) (lf 1826911) (lf 1826911)) (lf 1007727)) (node (node (lf 12282159239) (lf 113262784528430) (lf 12282159239) (lf 12282159239)) (node (lf 17181409440) (lf 1004413777510744084) (lf 17181409440) (lf 17181409440)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3473689)) (node (node (lf 846764701413179532) (lf 1008892084880637968) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1908937) (lf 1062957271447494724) (lf 1908937) (lf 1908937)) (node (lf 70926084186217) (lf 9002812842170206535722) (lf 70926084186217) (lf 70926084186217)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 98966247473176) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 15839518828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 7305793456577180106802) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273753084066) (lf 12483166266) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1613973) (lf 107761266884616) (lf 1613973) (lf 1613973)) (node (lf 8389615731) (lf 9003056050843736145988) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 376867) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1826879) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 765693303332306964) (lf 942187) (lf 942187)) (lf 8658034785)) (node (node (lf 10805780617) (lf 100066497790006) (lf 10805780617) (lf 10805780617)) (node (lf 8412634141899923931268) (lf 129749620613156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 1098976173398310948) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 7231790284410349322248) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980549875) (lf 909830483788398648) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 102265520603152) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286613) (lf 123159127523406) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843415) (lf 134149546344456) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 134154512400466) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190675) (lf 13690830883) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003273486450858) (lf 9127583752) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990851) (lf 7231925398996240449556) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 1004411579963850794) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 1062957271447273508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 12080021550) (lf 15637733513) (lf 15637733513)) (node (lf 16040714383) (lf 1044909887320260616) (lf 16040714383) (lf 16040714383)) (node (lf 7986896951) (lf 1062960569982206008) (lf 7986896951) (lf 7986896951))) (node (node (lf 112160656171146) (lf 10201096216) (lf 112160656171146) (lf 112160656171146)) (node (lf 1098981675319574676) (lf 16912449648) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 1062926485121433612) (lf 1794139) (lf 1794139)) (lf 139104664527037)) (node (node (lf 1677910035) (lf 917571) (lf 1677910035) (lf 1677910035)) (node (lf 139100906021021) (lf 122605478903828) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 3375377)) (node (node (lf 86322065875085) (lf 123158389456992) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 1004411581171810364) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371768524) (lf 801731996895559718) (lf 138554371768524) (lf 138554371768524)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 113261777895476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 97865662087176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 9003074060844199149628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 7527172404258653405242) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 8560136003903971360780) (lf 778319) (lf 778319)) (lf 909375)) (node (node (lf 1253401) (lf 7516569635) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 14966489108) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 221207) (lf 12482723856) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 1004418178912763974) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723052) (lf 1098971775351849002) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 112160387203096) (lf 10805813401) (lf 10805813401)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 9002893911361545863218) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7453376393276635529224) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 127556637229126) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 12080021539) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1004384089891045384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 882786895388770324) (lf 1892581) (lf 1892581)) (lf 2105597)) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1946378251) (lf 1946378251)) (node (lf 56630687899719) (lf 1004406082137194534) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742763) (lf 458788) (lf 7315742763) (lf 7315742763)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 8559955857719852957704) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028021) (lf 1098981670956531768) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944059559947) (lf 117660831105040) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864341) (lf 119861129461846) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255881) (lf 666609713080860684) (lf 15101255881) (lf 15101255881)) (node (lf 68727329366077) (lf 134155988795496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147925139) (lf 13825761358) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1004384090159480844) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002812830075578630164) (lf 7315726437) (lf 7315726437)) (lf 3383707)) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 1004411580500721714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1062958370958917668) (lf 68727060930661) (lf 68727060930661)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (node (lf 58827831894059) (lf 13690830894) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190345) (lf 7748380183268449107976) (lf 15101190345) (lf 15101190345)) (node (lf 16712130803) (lf 15838576696) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 878304192119652376) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 927840484519739438) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 7231889365801174908940) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1153060609606910140)) (node (node (lf 3691175955) (lf 16643981379) (lf 3691175955) (lf 3691175955)) (node (lf 139100905971869) (lf 1004400583371014164) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611204) (lf 108861583835156) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3490065)) (node (node (lf 103914654638229) (lf 138549404860528) (lf 103914654638229) (lf 103914654638229)) (node (lf 15638012103) (lf 891820484734795844) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 63225878437907) (lf 12080513076) (lf 63225878437907) (lf 63225878437907)) (node (lf 16309215443) (lf 882780298319167496) (lf 16309215443) (lf 16309215443)) (node (lf 13872496543863466164280) (lf 8707755023276515573828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1224996691971784716) (lf 878300893853155356) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135252212596902) (lf 8043744296414825070664) (lf 135252212596902) (lf 135252212596902)) (node (lf 1827023) (lf 8560172032700990390284) (lf 1827023) (lf 1827023)) (lf 2105583)) (node (node (lf 18143619751945) (lf 138551552344110) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 122606686879780) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 801734195516096548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845)) (node (node (lf 86441664369572614215221262) (lf 14362001424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 1099000917913403462) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679251) (lf 9002893906963499352106) (lf 7852679251) (lf 7852679251)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p27517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f41df438b86e60e2a7cac1a1039d3e4e10b8841039e1dfe3f0877e866f1aa419b450b89e2142a7c8c16905f93e3e41c887990f621e27c6cc8f187a07246144f8b8dfa1c0c36c4f8980961e6a7c3c201040e06623d5c59f013a1474130884b0fbe1eaa7c2cf81043e081c0f44f838af615dc385428384620a0a7c0c21f03313dfe35483389efb1c7c1b7474b90661d2a782c22506b60dba3d6cf050f593dee07182789ef315a430182ed0a3a092c124884a9eef1aa419d4f75835e07aa136c5b5017209b27b9c70f0c4a1b127b8c5430b153a1e2cf85a31d0d3dbe117809d04c53db66848cfd0842343a7b5c3c90a860e2a7b4c44f08393d9e77d874e9ecb1c443624f6388463a427b0c03d07193d7e11780a704c50e362a4838c8fd720cc3f54f5d821a00fc1638db11eb73454098476790661d9a7acc5590dae192a3b4c7df0ed12116294852b0d691e9e29085230d691d76392822706dd195e38f86de84bb087438c84f10bc20d9c0718315106a20ec44b88630f021eb444a875d10c23d5c13c80ff020217dc2fc825d0ace015c04e80310b3e14fc13187a90f4e20cc4398735108a1e74007851d0496057c32b81ff0df2066c34a833a9eaf17841b380e304ed3d56444888b10b93d4e27887190a113d462a38035109d3d3e2a5859f045e027478982611e9b3bec3c64f4b81b61c6c3854f49814e09823dbc8830f6d3d1e7a3854f0a963a627a3cdb70a8e36e27a2c12109110bc61b282f09e871d1c3f24f41806e0e2279fc0af082d3cf644b87ac9e7713c428481cd1e7320dc79bc88b0eed3cd62fc8f339e0a202a06dc6a50d4614ea06bc0d70026036a798c6a70dbd3cbe0d184de9e5b17842fc4f2b815e106a794c5530b52174241ec83f10793c9e35081a9063d3c9627d86b30e153c8e02783969e4318f436e41ef8c32048414c41ed83da08040f74f158a3a3c542e3423f8a8a08fa78fcec91e3b022478dc78f0e8f22143a3484f84560b0c120472d8fc60e2a371c7e50e5a213c3714f1990a61e4278bc7ef0fc50e161b983849e2b214444188429e2708ac01d82409e230dcc1c64f0f8b3e1712786c1e301a13c2e06881d703ba083a3f3c3890b8e1f9c429c87310a53c260f080d09e030b0c77ec6bf0c5d1cde3f587370f2a3b22399c73310da18ba77cc66d02e60c020c8c0ab03211ff63fe88830fc53bde22184649deb1ff4441878c847b00f411785510479064600d80130152025c0c8818b041d3bae2a6804107193b7630b86b305353b4608681329b63153c16382409b4f085c283c1ff0a0e1e0444b88349b070de42ff810d08f535ee0998d158f261d9642c8764970b1a14345870a90d701341cb47f182ba19440c487db8d021e8e3b8883f10fd1e8635384e88f3702b4068479987de165c394c6890d221c2a371c5150b150d2e1bd843907ca0e5a132c37b08763be208ac0ad04d502060a9802301a1002608a8113041d001e06e80e500fe02040718edd0dc63bac003843b06f600bc77c80350ab6372a003ceeb006e00d4019802f000e000c5c28d1f1b6e10f406d80d50ba6075c0ee81e3015a02bc35b820f1b4e360c6d885a3001236d43cd85d10b4e16943cc86d10e161e8417d87a51b1e366c150831704ca1e8c39487db06951e8603b825a8f3700dc01a853d0ab236e46cd8677057218c4435872d0f920c4a004c5d3006e00d45c285530ba214a42d385a50f361b4438586850b2e09541ed8d7b001236ba3cdc5530f33174c2e885a70e3e1b7239dc58b1dfa1e62371c0e3010201fc0728eeb0dc61e84768843b006a00cc01780d5015a345c3cd8d151dee348477a873b0fe13bde00d837b07a215f41de84bd14393b4624b87a08dc71e8401a802f1dc63722370c6e10df61b8a3d2c237059e3b423d0c037006a36ca3cdcf010f361cee39687a51ded092639d87a08013002400380010ad609241d5879f0feb20cc3fa4f078df217e444a8f05912e216a781c8830ff91fbe39487ee9e03001c000856704913bfe3f78efd91062132404c86310113bee44187a29df30f8c1cb4ef7800e000c2cf82608f9b1cec3e6481b8e66206a77ac00900023bce2b283aa9de31cb44274ee38aae3b8a3dcc7330f713bbe39687f09dbb06fc01b8035005e3b7477580db01a202b421d8d829ddb1ffc43988189dbb06fc07180e51dd600dc01a802f0012001c0018edd01b6168c20f8261080a200c3d44eeb806a00c46694ee98ffa220c4284ee78e2217e2772c8850f353b8e1bd83e508760e5a401c73710053b8644187989dbf21cc3d34edd81b60344057843b1b613b6e41d8ed990c61d722ebc16d02e200b22e9c5d70a42174a0b5c16f02d600b276bc16702ca00b239fc0e302011cf62f0871909e6038c10e8509106a20ec39f873d105a1d7443084df01fe10942fb4ed58466099a769c3bd08b60efa768c1170c1e0a62767ce450846395272bc7010dfe0df41bf84589c873b3c72b84271c853b3e21284231c913b2e73082c31b3d3b26115823c852708cc295829304a13b1e7648ec71d9636b41518e149d933b2415c82a1056a365a766c6fb035e0ce2765c2a7057a3632763cec71d933b2415682c31b153b266d282a91c253b1e6cc8e07056238fa762c06b00de083a1c3c373070d307e7628c1f006200d465f4c1f9d8a30bc01d8c1e9d8b00cc01c803f1841) (q (ReplayFast.packedGroup 6 0x1f5a821c5e104862222820c76d0e8540fe02b85671e9140f602580d0a077069418f47558eaa1fb281cc26300ae3f9e39a87a8825304a47f34ff7860e3fda81bc58b1de21f9281ac0471eba00b2819cf7b0a1540c62bc83bca05f3cdc0e84fdb84d6099c2da8fdaa05b209441c502b905e20da814c0e501fd409e7f9838a9e77177c0728f3aa04b170480447b9904220d4285473182b2055c14187b90e61400e0d09002a04706ac0d6802ca0070d14801502182b6062280fc2f50531407676c8780a03706ac09e81e88e7b06a4350873c90af1d5442b50199016112280bc6650e1540561fb90138bca1122309c6130e153dd61108f74a023162c807cef10f1d403641e850aa0171ac419d500981c6178479d5007842a3c2432dc3450cb5401607180fe8caf1aa432b50038d360c82800c5ab04d13ffe3538fd29ffb20942534ffb810a04027d8cfb10bed3fe62dc84409fef08740428ff58a163e8c0c44ff38f2e1fb27f8c08502063fbe76d850a9fdb3cf43ab4feb841a06627f4c6a107ee137a276c6b309d93f9e0ce81ce9fcb01dc0cc4fe387363f8632e8163094d196e34d81a106c61c4c10b84f1106a20dc3e78f3710da0c8418f81cf03a21b1c3628ed3013a167c300810b018e17144288efb0f6e1e2413082830cb6178c3c54fbb8bbe3eea7efc04b01a53f760f7833c9fb706ec275477f8efe224a3bdc1d10ef603fa7ecc1a909bd3f5e0b483029fab05740c44fd3836213aa7e8c47d09c93f3e2ef84489f9b15f41de4fcb8a963f267898fc79e32171a7e2c21f0286079a7e1c40f01753f0679e82769f7f102c2fdc1bb0d6613aa2fac5fb0dd217d27dec83d0f653eee07284489f733b640804fb783a23ce42854fb58d4e13aa7d9c1fb03090f361cd83cc9f63142c7d7c83d10c93cbe79781009f5b179413c477b9db21dea7d5c81b0fd13e7628586c71ef721b441b4f799f523dae76d81009ed321b43634f638fd61e127b0c78b10693d760328067041d3d2639a87849e8307fc4234f3b81fe17dc797c76110cd3c862a68f9c9e3f1a644394f0b81ca0402784c7130a153c063ec88409de7048430c829a9da71b142a386c68e5b15343964db180963c2a3d5c22f0f55369e1bf8f68914313c46d347e786e61f9a44fc22d1ef1227610b8f3a913700d478f48998a9e3c0244bc4251ec522562138f60911700dc7b5488986ce3dea442c22b1eb90e361b9838c91070dcc7a0487b8b463d22439c4f31e5d218e1ba8ef2907f00fc6d8423f845608fa419c0451e1120c638d8f20822b08d408a4239845608e213bc36704ed098e117826284c308bc130440986ee10221d3c375074d0eb61ba83ac85e70d94179424b845a092a13cc36704f110161bb8404847708ac11d424184560902142c23105090a0611882808fc30df4769438986e60e2223cc37908f10ea61ba83a887570dd41d543af86ea0eba23ac37908e911de1bc847689bf13cc26f444989ee11223bbc7e10eed1f663f087d88f8f1f843e347b58fc21ed23b9c7e10ee51d863f0876083ff20fc0ff477d907e1df2408c83f10211fee41f88308ebf20fc3af47df907e1fea3b8c83f0ee1003e3ef800e8f2f1f7c3cb47558fbe1d523a6c7df0e991ef63ef87bc8e6b20cc39a475390661d4a40ec83310391ce6431873890c3218c430480f90c6203a3d8c8630f611efe43d87be904b21ec412486d91162222417c88b105d201e44588068fa3222c3e8478b912e1e2a3a0c8970e8120b644b882c9043225c410480b912e202a3e7c8970f9d1f0644b87c090b3216443647dd90b21f723e5c8590f951ffe43987fe8ea321cc3a847c9910a1f223c4c8830f111c9e4418726902b220c40a46f9913a1be2425c8a10df1212644c86f8908f227c37c484391361be23c5c8950df11476423851c8f13210c28e4787909614723c2c8490a3907fe3c481fe8f031e1c0ff47778f1607fa3a1c78503fd1d063c081fe80c71d0403147398e86018a007c739001d1cd639a800e8e631cc4007472f8e5e003a395c72b001d1c9e393800e8a13085c2788509106e222c3bb81a1039e222434d86c5106a225c3e782b3063d0c8e1b18322863f0d8c18f432186c60c8226ec4f309b9129627a84a4894f13d4253444b89ee112a201c3770805101e1bb840688030ddc200447b86f211ea281c4f10a05141627885049f3708d47cd47a189f61e827d4c21d1ea53d7e2d18f5e9e7f0dfc79f4f458c323d12795c37f1e553bae1b98eea9e27152c7894edd846e3b72793c3631e4d3c8e1bd8f2290d70dec435434b8aae0d2a132c04d04c9116627f845884cf08d4133426b846a09aa134c23504d10e5e1bd839689cb13ec272441d86fe107220bc37f082d10561bf841484a308cc1284ed581623b5214ac23705290a6611b829889130e0424443bd86fa0ef225ac4fd09690a7611b829c852f08dc14b429b846e0a6a137c23504dd0efe1be83be87770df41dd43b786fa0eda1dcc37d077110661bf841888370dfc20d44ed89f613b2274c4fb09d1139e27d84e689d713ec2754f9786fa3e5a136c23504d907be11b81ee9dc701347714fa78aaa192a7d2c1871f4720e43b6c87b0ed91e0e3c181fe9f4301041c54f9f8a56192a414c83f10511f0e43d87c29f3b18b41c587eb10dd3e6e058826a9f331d9c437457b8af615cc3494f9780e6) (ReplayFast.packedGroup 6 0x584393809f09bd05860b083a5189e327c1638d7b22f2071407681fe80c700bc2a391810b3217fc1bc822f0c9e018c3c4464f845e178e3c6883f233d018e04e822f1df63dbc0318260848f178c8cf406386f22054393847b08f205840758247074a3c9c3e880628bc71ce413d8015005e013c024919d0b6a16a42cc85ff06f208ac2a7865904820434087878d0f262c7458d8c4118623bec3c4885911323d3c7b7862f0c5a178c34d870f0c9e21243e8831e8e730124027919f0cb204440868c328cb3153c0088015005e013c0248391233a17fc2d485b504821e4c42c862d0c5e1c3c115859906f21e343c488150a5211ec23c84f3093e1a641de91a118d61964115809d1e9e1c9c1b385e302c203ac12383a50e721be28d0cc6f194a02741d28726a33f012462a519da33a312662482b1056630ba624cc33058e31228cec29f0a620a6c18a919d185e0afc625519d8b6a16a4163854f188230c48738efb23371e3476451998c0a182418f5197809232da8a3d14705354596192826c9af735ec7894763902a1d8a40ec3bd18711eee8b2881d0f75465616281c91da1464e35384e4a32316ac2e8518f8a8a3b228c6c2c10392462e6bd8240883316a420c51898b6a106a77bcef722f1461e1bc810f01361c9a8c2c357053545e604f859d22f1460e2b283c700b20eaa202c59d080946061628efd039221bc3b38ed0a2ff1aa436d517d8ace41aa124c2490f0d45ee2b283c70b1545e621284048ed3207c3b48130a2ef3d6c7895175884e0e22848c66d212145ce290851f089a0eec8b8c01b083145be01d803518453b96772878ea2db15448b5c043048145a62a7860104820a0c3db878ca2cb04448b251678aa2010c76447378e6e3c428b2c60908f54436886884690ab216442a405b845a028402d800ea2c71c9c3b15161802a008c06a515f803603528aec41f01ad440e0229102a2b715c42cb51598aa6165a77ec5ff1df9455e87f8870a2ab19dc3165153802a007404b4f2b886e3caa8a8c7c30eb5453e3cb823a8b8b3c642e2514d878e44b28a5c09f080916262b28588a2931ea43a990e8a28f14c413751458d1e165a8a1c2bd0481450601b838b1e86022289fc7f50f0944f643187ef0fc60e2a3f9c7330fe544ee0618726a20b09a488282668e871f0c3a148278a521732407c80f104d44e628f85290ba144de0888726a26b045c14e5133808e06541f88096a263057484687a38f46061a897d0cf0f5a2222893c043224e0902896c059011544ae33b8a80a17b00fc0c190bca25314c432551278f1e3bc486f45bd8b7a1e22892c0590306022a891c78722431e5c764511fa04e3b2288ec035056208fa88dc59f0f1144660088396a22f168c20251158a521062889d00d0f89444608685ff08f140462a29011047d443e01a823e9e373c6c764510d89ee03bc0ff510b88f620743ca51098e6a1e52883c57d00e6094268ac03f0576060c68a51058a52006c1284f2b8b523caa881c0972203006c06950ff8f2e09021d3c565074d43f603483bca1f7029c2d184068ee31f143b88186a1f3048430c829ca1ef16a42e650f580920e5a879c55707d221aa878c23921cb439406450ef887e0e5a876c1311f3218b2875c60f052d43a604e80caa1cf167c7b750e58ea21e42871c0ad04cd34560988d15047d0eb61e3856500b20eb2870c03f0262345412050df878615947b850dd89520f7c86dc57107794366304811108f1435e12090d58c5a434e42c8792869701241a550d18c0218b2867c5e10bed43361b1869b0f15432e02183858e6e0e12243c4870969184e30b8612a1931a6c36350c7807e08e2862c55d10d5430e328867aa183161c2fa501381de404a85fd0330d81416e10e80e520b6142a374c0e5104e2084407883508961ba485450bd811642ee78d8240a173057438b90b7843642d60c3876d216720e428550b183761acc27450538e26414a857c1a1215b1a6c18f5029843a40a2855c38f093942a610e850aa14f057432884a4a14b10f42e950a38fa22122850c7970f0d427e13d861d05b542767bd86c8a13720e441d887910c21a0437885f0a1331f1c420509782d600b41448300a12b177c2fb5093842e068c7db4e8386163a0a179c30b02b6194c179509182e612d2847c6991f394236328867c9edb056c0ae8a869d07056c7fa48979eda225c74184271d5d046e08f811b041d422e2e08ad89feb1c5c10d8ff4a11306bc1075087835e0cea810c1b1082213aa80fc08520410a4e149901e9f8703c47e1504d82c64132842c59704b5420e0569080a06f40dc1c450818b5609aa7ecc6a11fb141fe0d78f7ea0fb412c0dd8fdb067541ee1048f9b0675409610a8711018e409283bc0c720ed41e60729077842a3c2483acedb01fd41ce1de8458828f04e40a3802ca0e3407407f506f9fde0402836c04501a1141e278815d0a0d417e82f81b5052941ae02b824aa0d302140c4505f83de417c14b50678b6609ba832c12d0426073a831c2171e11418634c86c6a08b41140e7505f8c2e13a282ec047012d416e224880f107541660fc831ea0af09f4793505584fa0c7a829c50b1ef61b12828c48909393cee10c8f3a9f3b1c4c7ce504f87020dfc273504d8cba0bc2825c413037213aa7fec01d02a520367fe880ca093058c32e8f40a08f1dfc0e850458efa))) (q (q (ReplayFast.packedGroup 6 0x1c5c10d87b9214d2dfe1e18fa096f704348704b6f8c1e192a5afc03f23150e161c28b5d892a2fa25adc1e31f112d5e021911e967f0aec1204b238ab23d6436b85310b9d0f8638b9092870b0f841e1854309f213fc2c08499070a01041c587ed0e9a1e5c7648b8108d20fc48928b22964f0c941b04707804600540684701883e119a32cc7f50f2910fe019912487c30f8427e84ff16fd0f862c08b3f070a0f842478b5a87c3160459f8bd10cb20f8459380350a8a08ac8d78379173e2ecc2ff843f0e021e245ab47018b322dbc5bd8bf2887f2e7c5d985ff06f22cfc2c0838517a21964025854504560f8459391af0e0e1c0427e84fb09fe3e5c5d18f2b174e2e943c485990b462e64056826f16ba1e543f5888b1736156c21f85d501b20d5c36e4b5d87c22c9c01a8545048244741618b5d064a2d7a5d2c3e1164e00d42a28b578f1a2d5c1204ba3973e2ecc2ff83790b022cfc5e8865907c22c9c01a8545045646bc5d88ba30f12466a5d1c5990b3a2dbc5d34b9f86f22cfc2c08385173e126c5cd4b9f87c22c9c01a91b911152e6e27e84ff17452cfe59f810d02162e6c5ad861916b92cfe1f08b271a2a2cfa5afc4fd09fe2d7a598c5450576345400590bc87c30f845984b9d807e46325cdc4fd09f60414086848916b52df60f1903c96f7168c08a8bb696bb13f427f8b5c96cf042c1414b5f97ae3e5c5cf4b5d977e3e5c5cd4b5b89fa13fc5d48f9717ed2cc61298ba4964f13f427f8b311f2e2c9a5abc2bd167f13f427f8bc91f2e2e7232cc4fd09fe196258fc4fd09fe181a3fbc74d0fed0e165e88b3f070a2dec21e91b68947156c02690ee870b2f4459f84a318262f4459f8385163e43fc5b3438596ae08ac5ae838516fa2d7c6098b5b0a8a0ddc3c287eb234e2d9c02184210711469e5e890ff167d0e1660991a7070946e63f68797231d2dbe27d84ff015e10725aec59d0b3e2dbc2508b5ca34f2c7c8d3438596ae2f4459f8c13234e0e14251c4a316dd2dce05680d4870b1514021842107092d7e27e84fb0bfe18045b986c916bd446e117853f22352f465e88b92a36717fc316519b8a8a466a5b5c02302a52c7e58f83c316d52f468db8bd11826107c01d854509f213fc2178be91d921e543f58739071146c608b8152a03b3c0c8bc4bff8a2a18b25c4c5ab04dd2dfe5bf8f9717112f8680e8100963f13f427f83c107920ee40348b1e97a32f445bb4b5b89fa13fc2b3856516b63e5c5b543e189fa13fc1f04ba397463e5c5f04bb389fa13fc5d98f9717fd46ae08b829a97a32f442648af697a346ac6028c13183a46c424b8be90846150478887e51de246cc33b8bd0a36f13e427f8466a367304c5f491b3235e15042c551b587e213528d9c4f909fa0f041e484d5032a2ce28d8c03d092e2fa28d7c4fd09fe159c2b291ad975a3e5c5fd4fb18e323ec28d5c49916ed46a62648468a34f12545b351a5862e3d7a8d1c60f022e0b3c14d51a18b56467e2ac86d70b9d1d568748755071946760228096894713ec27f84a2a32f19ec43c8842a30301842b583aa987717fc61d8ed0a1ff10ec27c84ff07c6118a85ac21b21471c5c40cc50b1f1e1a023ffc15d04361c4c85a44078ce21352001c4210b3a206440d87ff0fd2101c001838ca0af13f427f806907ae0ee27e6c4231e213e661f390f49e8b3c447f9916a991b13f427d84ff082e10540118c758a621222251c4331e7d128627d84ff017216d420e44478c1e0a6a222c4a30942111c2228f4081db006c06840e981d203b43934c6b8b56173a634c4fd09f61b2239bc0430e6d314632386dc98773e643174c3186020c0c145824f0a752d261ac81e8968710e458dc6c909392bde27c84ff08d10f861f08606911b085c3fd850a9093068c44e481d8e323ea43fdcfaf0bf11cbe3a8872e8fe31a8485190568e730f0423446c987023d1232ccb491f2e2d0a327c4fb09fe16a420a460780d20ee22f1c7130d910e7e35981bb06750a16303869b05090e4633e83559f1e142a123c0731f9905861aa8f7e80c7467c031919702c2091c1cf82c70bfe0e541c8804900263c4c3c68f03102a11ec26b841b1dee32a21cfc02f02c2465c2a78247231a0b1c11585ff00920de441f88850f1a1e543c988150ece216423d84791da218bc31684f302ba07140e0870f0d321944363888d112220943fd84a709be027c39a805d166a07fa123c04f009230f20b0c04f00920582031c049009e018c0b0c10d1879018e8cb82470bfe0e44024804f005e00440318c2f187608ac2a7809f233614a42cc8379102a1e243938479093e0e9440e4063809231548cb854f00c60acc11885990bfe00bc1bc883f110a1e343ca87930f6e20543c4876710b20a0c23c8ed10c5e18b418585e3038a1c3c2b287f080c70e7c8cf854f058e01240318161048e16642ff8391005e0de440f88710f0e11e431686710bc615941d282410a521e34393809f195a456465545e387220044294849f077a0124651439f805e467c2a782c721fd0586115822f18b216ac62340638092018c1158c5480c7151c2cc85ff06f2178c3c48063005e151c8c082470a5217fc1ca8391009200441bc8f03102a11ec23c849f077a05841cf8727074a3bdc64f439f813e314463a8c8d18d2327c1638d7b064a0e7c0618af682c313cc78183631e4e1a840d487d70ff6) (ReplayFast.packedGroup 6 0x108471b40d3808a034a3bfc3470efd49c66a08e07055e3662937cc89078a392a036c06d09694926143924906710ebe03083aea4db0ed403a4f1b9e36022a880c011220149ae1018302a4d30a2c30d5267a01e08ea932c3c30b112efe1e18bbea4c7398c67884271c8d3d861b18f60a4c3108c6ad525f8c1e0a6292ec0591135496e5e49096a46f13d491b52598aea0eda92bc51f24ad290610b8a40a4af14842f552558b0e32cc74fce9f078a3a3a929c0ab0152083a928c11d064e0a52036c06d0775444e328839b2226129a927c5af04d5493613e904ca49702d41074141843e05047c281e9012202340d581ad005a08dc1695249840e0c02923c70f0a153d862788f6123151dfe34c81a30efd49160d188a09fbb0e0485889d49fb742c47ed8fdca4870c2c56d5241a37619fa91fc5af04d1476e0ad865323b5473e2ba91cea47b038c530523b8a5614c42f5477f839e1dfc7b94af58e2604b457a52398fae0c7a91bc6512199120e241840b09c948d60258152a46716942e75231835e0d4c1438338a45f08cc11b82fea45b16bc08a522b8e0a1bfc36e4af58426142c41c88370eda3cdc57a8186910f433434d8345110e1b12822d0af068a068482252298ada165a913c5a50ba12ece2f48bb29f473e8c0c240d98032009c06c494587020df44a29091125146f611b83810c3214ea044c053011136f646a88d90a7525464ae89610a751b9e4a689510a751a0e6de83c51b6919fe34186e70cfd140e3898502903303d410741f38ca646f413e881910ea07cc3e08f2aa44b086c0ad8fa4901b03bc0b1880ca4471a640d186c50efe073a819d033219120361cd865d1019488624584b48e5f1cbc065487790ee19f23d1c7a30cf91fc627987f0a43f1c5c285521d818e292290dca811d0629ba90cc023003a03d27d2cfa50a090c160b98304a42f04b41a39063107220dc3b68f37030a07dc5cd521584261c3c2f1d0330bc5427638b86252139484e5db8bbf078e07528f3c16309494276831834721393e4e23085d29b2b2b441858a888fe30d943f84d919f26142a5dbcbb71b2236546e847f780b20eb43fb808883ab07548f35211869a0a7416c45f18b0e17c26cac2b3058e3652907c6ff0e121a4a906c35106b60a6a406c80d0895482e1438160a413056c795474781121cae3a3872aa1771c5c85d52078736481632884a690ef21b443b50bb843642ea901c15b030d480638c85029b232edc6924bbf977e36428dcc5872371444e0fd844aa177444c1794daf87920f1c6d74087a176021a8ffc565202147f60218f10a3f700240ba51f98ca60c2c34051b98e3246e428551f78c92157a820d041030d390e3248cf38726157a676ce4319e633a42108ceca3eb1afc73051f38d721e2a1d7c56b075d47c6210838ca3bf043423c4ea5892e122c6b7810d1d65378e0b98302879f0f3c3efc7df10c9358e01a803b185931f665c8e95078a3a92624c11d23bd310e6b183c71ae907c66f083c51bc507566248c43055e31f20e9c1d303e2075257ac1f7039d29068318f3903a914263898508947b28f45408aeb061628e251eca41061a0c2451e4a4195ea0c1c52051ef9cc6321c1e48e489b830acc68b4d919b8234841598d90a3a302ac8e851ed8092025a8f5c067096947a60dd833c8fb7194c3ed901ea3cf312462d51e58c4a423265dcca719760f0c64e51e3837606c41b051e180e212c41de51df864e0a6a8eec21b23b93fde0ad8ff6a3bb194c0ad87170a1620e48edc76d0f8621e47958187056619f28ecc70f0c4a19f28ebc71723ab086c28540ed802203b28e9c74b0f5147460ed80d0910710844414081809602028e7c45300e60eea6dfcdcf1b7e31628d3c013234d0f361cd83cd094e20843fc45f18e2a17c28e6c033189936fe1e38dbea3972a0c2e08a74a3930e6c25351c7822e0a628e2c00902a5470e1e383c91cfd46a626291a89ec31a847b0408183c602028e0c7b914f146fe08d84888f3b1d443ce51bd8ca61a027a1c03701123d0c44145f18ca617c434091bb90f2217a8dcc83b10c217c28d3c01b012d466e08c8298a32b01a41dd518f90ea19f28c6c9eb13ee0d14504472d86e61cb26bdc03b1af545de01d91768a0f086c2834ff184323fc26d3c5ad1b4d1f9e2a487e6a2ab15048aa4efd858a3bf28b4c2b122d144be2f0912ea24f150c89350bd857642f2149c06f0525407e10c901ea0fb1acc83e4509868614225fbc56d17ed462e10b850a976308745d8516f80763b2259fc03f167d3f3601e8fcc96ff150c5bf51258072465280ac0ef20293fa60d48fe8a23b154488e4bc982de2f2288fc035231d1996021916e890f199424350af868a42ba44ac3731129222e1b9888a90f708bc43d483f845620fa782c71f1e0944760218388974f15445d350ef813a3d662cf82609e8b15b42b7870a9e57194c1784e31836213a2713c2bb057e316a6bbc52d0a4a165a6b2c2070406079a5fbc5a50aa614ea5f9c57507752f5e036820e979309341814bbf977e0ac41578d64977f34e41638e26976f2edc71882c71a792ede15882af1aed239e309829a91cb2394473853a9767179c29d4bb181c641d47d44ba981ca177c2254ba780863d125d2c6ff0e0a1b625d1c22106dd2e7e2ef881c9733068c5cc4b9b842e073a5ccc21703a12e0638b908c8f73)) (q (ReplayFast.packedGroup 6 0x13fc380805f15ee2ce202fc55100860fcc6098ec90f2a1fac02f8389083e46da02fc3c107862c7c5fd405d89222ce427d84ff09422fa402e8c0500be10542908f9880bf12845f4805d085e301202ec491167212845f4805d0a96151460b834b182501765a8809f09222ce42508be920ae2fec01d822b1d92017c09a805d1839017e27c84ff17a20fb4234405da3b200ec764879310b21e543b3878d102a3bec04f837504562c5c27c84ef09fe403c1638735173a4384099862f0c2a018402f805d17ba084c0e087410f0607fc41a87d10f8a491c1799169178642bc6348f5f18162eec23c832507462bea09ac79520ae2fec1ba849b201e1cd4030813504ae2eb2250cb510076154476487950fd63f346028f11112a107c327449196a200ec2488c1d0a9e47642508c051d921e543f58b5d17d243141c54b5d80763b243c6822b09f613fc2178415191a105c2cc85211816004c1bc83970f120f948d78c128c9f193c60b44a1892230742a78b51013e0ddc250803b045613e427f8ec916ba1e345f48727201e432c5e84491894212425aec551218a4aa2250c4fd09fe015c02c91ac89232d4424884a1180a108c5ae44a1883e193c60b842716b912465a892f3180a12845dd809d15ee2fa42488c0b06f24a62979cb5106ee027c57b8be925334a64807849aa53300ec11584f909fe1cd43ca911f1826432e1f2846895ef154486290ca87e70fcc57b50c5878213f427f83c9078a304c9798bfa96ef10ec86242658aba099224dc49b16ed455e2a7915725314bde2a985cea01f0434085900ea3b318042ff900f978631a460545e38e26178a43ac545223e403c8bd41f7861209f4329869b03ee21d48ec41f78f821f3c0fb52f5842e414a7bfc0e320e120be1a88f7e8c8320bc41146358c8218d429d52f38ae20eda976c1b925d94bc635592e709d5411e82386c49eb7431c01f810b1eb54bbe112836ea5cf0dfc2ac92e6a5db06d401652eb882213923edc30b0fb513b60dd84ec8d571aac357853aa5d34b645c852e78b5214ea972c03d25ae1ff41c452e389ee13cc05385a308112cce2458b32a5c3125c5ba52df808e065404b52dd8b3e3f1a96dc0af00960352396c3a70fde1cb257fc4f309ea13c457f52d9858e443a57fcaff09862c3257ec4f709ea13c457e84c316114b5e27b84f325ad1d8e3b18ed09f5717fc27984f508e90e3627984f50bfe0e347d58474880313dc279859d08010e9e27b84f5074d4b5e04f8402a5ab3eac969c4f309ea043423b52d18fde0eb2967c0590751029677d80a504c6069439346098ab610e41cb42838c120a0a816cf53205a129a1c2c0ef07094b36331870aa31302e48c452cb80e64b32762cec504a1363e6c782c7056234da6d7cdf91bfa0f1c6324683a59636bc34152cd8afa0eea965cc57189a0f0c62750d7955229cc3128aa6a0cf0cb48334d8f9a3e0acc6c74b5f8c260a5a30ac54f21ad184630a86110e1518361638b5e8c171834305870a89071aac2414fad81de3eb2964c6f10d014b1e330865f0a754b1637786c2a5871c8c95f52c18ca21a02902c15d24094afe1ac8ba2a0d308648344dc18e2a42a441c883b10f2218433d86f10bf135fe6e08d7e8eab109c3aa414b8296033c0f65259876e4964945c5790e1549be7a285969ca749bc72952418b0e490480951bb8bc2404a861c5870bc246ec86147ad8bc209e43d69012a22717842fb87ad04f1404e38a928a870b1794809838504f1217e2ef87150b0e17e442f8865104a444a949c58725254af60b48198a57709640cc5085846614bc2939084a227204488952b98bc21e2a95bc931126a00b295ac60f05394ace28f85290b9d4a4e94985f8a37746ec2fc52b18b4e173a957c63d0d254ab631e86e0a5570d6c94e528d8e2a4a32953c25303314a7632386e0870b20443d94135870a304a097c55116f5001609a8005025d44268848238911b1c644465293a37619ea77ec5471df90a4e08c82928b5f16bc95352098aa24a728b7c5b9252541fe18592089bc7152c8b744878cda378a0b6c16d090d4086357902086af0d5c83f444589ee11121c8c70f07211cc60ad873099d733c467583c319d147ae03491ea8ff71fec7a94bf388a62fca7d1c21b1f454aa621190caa54f15dc2f54f1d8a8a0f1c02c8f1c8fcf00c421387e69f4b15d422985ea9857086c7d24c25984a0f0c6154ea787920f1475352a588724a8a88bc0a7222d4a8e2ad92269e9301847a45027a2da15440219026a54315346e84ff3a2da3fcc88e529f8a8a3b0a94ec5490a86373a94dc5450a96154474a4c5186b6314294cc5ff0c5d3c7601a8f1d048143c604e90f0a52f00fc61b52958a9609028c0ce7f23023782949c5491e8d1fee38c87faa5230fbc12d528f82923e1a910d22109a92be60d181a115f14a367a985870ff54a2e2c385f8a513068c5cd52878aa2432a900d2011f5f3ebc2fa4d05878a3412942c14f05b930c69178c30a507120426a52818d32068c26e4f01a0c63c04801527f8ab22dba3e3c4f70f8d49f638b835586aa2e027e2c45701e91f1e1b18653061209f442587c70fb207de79581f7063d3ede0d88fc49ef708747db4f739ef63dca7dbc0c71f6d49ee7799090a4f30184125527782f21d0293ac14f03d90f3604285870ca205741e65273861a2bd271bce331c7a) (ReplayFast.packedGroup 6 0x485419f8b350dfa19fc47888e911a2236c477869923160d141b385e1106a1e2c3288653133e237233fc33f07020dfc272871309e214dc29285330a5a086c285883512120d140e189510436142c41c88790dfa263c5c0867f0cfa194c4cf8991133212e42c3898c933f0df41c09091249226824c7c6fd061605ec4c7896b249225a24c7c6fd06ce228406e80ef1cae267c924898e9213244c47e890b122224241b3869925712cd647d861d242a0cfc0138533068a0dbc135892d04020cea57bc5370a6649dc82786b511b2187434a92a1067e1c1437d85370a4a14cc29688fb03862544389861d0436142c41c8879255219f494d8183166a442c1298af6a55319443298944a537086c285883910f20df41bf867d02f60dbc450820508b22502484c37d0702194432989088bcb057432885e4a4ef080437d86950c3a4a84886c33f06dd17962f2910ca42b0dec1bf838125421a5434d86990d2e13944d189d3121623a41a69215024e399c7368e6f000611ea3ddc1110c3a1eea829c1af16911eee79381250e2614dc29285330a5a36f44a4821b0d32142c829883510760cfc76c81ed017a086c27888af024a24745a4836701c6066c93b80fa8223187414f81111e4e053c38985370a4a14cc1bd852d06fe36f44a4821b0d32142c6ab8d671a4620dc5d3886d08421b02088c61d053e0e0424c929b067e0b346b58d3b02224a8434c87bb05094a8697a90530436234294dc7130c3a0dec1bf929b1aae359c95488d11216086c34c850b106e21b495086c0a5530dfc6b3837b1aae1c4c30e82170a1620dc43692a10d821a644a452a1853e10845d38d22a5370dfc1c0904f09ca080437d836ea53348347be527b976222fa93cc69b0d32268a939c36712e9492e2f08974a43b031c5d8520987ee3c7a8fdc36712cd082e105870aa3b30b7c12851b78cc60bfa7e6cf030fc63f328d7c365061d453e8a78870a35b08ac2a5859d2142090239bc5510e6d22c64588966a2ff149429985ce9dbb3b7427251778e264912458c0e3116122ee04288ba95ef0a1c17f82fd0e062bda441c549110545a649e85250a661744013837b00320dfc8a4c0d5112d44ee2b59278a2531c0c36d511b933642444e64941928203bc48e510b86ca0d9c4b450ff81c643b610e80fea0eb087483a850a9777173c22042a997760aa2865c21d1f61237e47484ed11bd43161be838102b60574846c9952122271a845c20106dd415e82b89d90e32277282bc7150e2e275a815c22106ba3df2484c9012122242280bcdcd1b260a9c6cf500f8bbe3ec2804c1e309393ffe0a7849c9fc70a1c16a4f3381ca108c2138fcf1e6642527d7c34521913d261bf838123251ba61cd86e91fc53cc6103820303d13c9e0d8904e9c5b3a3c64b8e2b878e39ea714c1610d520b3c36e4e21850e105270fc4471de604743d04e198342085c38b918b107220d441b88790f9e3cdc79381cf054a06ae159908c827706ac09d81e8969308845a44e158b823ec26cbc5590ba135766dc8e4b05763572156c2ad05860aa2156cd971a520ab468c4d9785560b146cb4419889a10622bcc169060615e433690fc9bdb085c6c84d8f8e364aba5eec42f17b913e66c784f89b6f16942d3870a9033494c40c4d7b868e49ca5abc55116ad34fe29091289a6b4a6c9048db70a7e36d231dc6330c7614ea572c30715c9323638f917e98ef078c91a4c69838604240994b5183462d4260ec21d243d203e328815d0bbe0394224880f094917ce7aa85f2860b19b418244f989f236e260bd14921cd304e11292bc83e7161c0f9447380b20de43f7872708e60eb2605c57d1df209425e1c42717863862602d21d13f116d622692ca817302e42da826a97f702cc228841697d314ac291859697872f0c24b8d3a97bb45cc22683970022004c88a83ba9787107c2128bdd00262fa45e18bfb072d2fa65f484951c5d2fa65ee84251c5202e46f68375083e2fa460585571b2638b441f85650f1a446c2ff8c0497d301646c98be918092f762458e2b18262f7402c84951c5e2fa46c94bdd9c420f445ee8521083e0e5c00884250a520eec2268e289827107c5ee852118173e6463b4bdd980a11b4086849517b930162458e2a97f738a48b98e2097d304341bc803904560b1c41f8d7b22761e325eec425083e38a46c98e2f1c56106c2ff883f09ae442a5e8c2c722ed2f0e1e88e2097770ac416182c71a690aa615482af05823852154cd51055234fa3a1c15b0e8641fa5d6c215018e40222f8c30b0be107460d0834503a12e4e39192ee96bb49ec77c4b51842e3d4c81584dc89fb13f480b4b398c260a7258fc5ff021a43b2242c1b5090a139a427c3270539040e2a7884e81fb03f40fa810283e71c640f94b1786ca056c3bb4afb8c4616fc3604af7840e0ce226fc3f70a1640ac26f485787b21162406cfaf1f5107de1a181f68f8b1c8c5d1443783623ffc79881e903d610dc96d40b184ce02c492547018bc22072141c1110505193e2a2823a8b2716a420d44ff8b1e164c29d44fba3f6083a27ccd8f1c3e0abc6ae44ef8a92150c2a68ec28943150c950449ba1162b52248c5290a42165a20ac66306010fce81181e487db1c3c18843a38bca20321c4c59f0b8d0d2e42b90e8826b08bc04e872680bb01745c9405f845a3d2202ec05f17d243fc02e405f89f2)))) (q (q (ReplayFast.packedGroup 6 0x6446680d0917b00ac010802700324adc2658110914f0d0470c48a586a23df2088c1110eab14dc29285330a5a36f20b0c7172315044606c8f490eaa04440b0883511820d6c3ae89d11f52273a0b0c0d91e922334088890b04261d540ae84f50f8222944b983670e82066c0d089a3241605844c9827b06163caa452c0d91e9204444528972888b243c93988c50346236c3a0411182221d5406c835b0eba14dc29285330a5a1b9a088c755119a036410d87170c8e057427a837d06fe044409291d70f7220e441a88a70eda209441681a3113a36440c29205067e1c7c7be8201040a1b7471486950e0a21cc22c88b1248a111407b88bc91630d8c1b3896a8223191c08848a790721f0c41a88a71162233c3a080e311f9233e0cd81a912060584905827b20fe2402458c36711f91fce2a087f310c51d560ae88cd0eaa03647a4802b003247ec0a988ff130e233c4c4871711624912467c37b07021274261861d1306259c464898a919b40ac06c475591b20364815875491931c54861475591921d54186829f003200ac0a9837b0702127430e91310e2a2562464c12d11f51d561098219114d036606c896481d7345c69682b11a61036606c80eb0a6e1494325802b06f600641c0875502a612723aac0270a6609ac06c85250a6e192c01582210eaa0dbc37d908705363b1c49247558a4a0364013853304d606fc07585370c9623248bf85370a4a14cc1bd852d124a23644a8830d0c4a392c6fb8e650eaa33d2464c37b07024022408c21b248d1d5601e87548f77421c37d8ba281d703ac29284c70032009c299837b06fe132c2e780d10cff1104235467b84a2096a075c5370a4a036432581430221036606c84c701d5136e4d68f27120903ae26d80d901d60524112867b0f760dbc45786fb0dfe009c299826b0e260df41bf867f215241ec19d883b08b23e1c76c8077128204023ddc67b069a19fe4ac871309e214dc29285330a5a3d4c41e8951125a1a6c33f467b843a22ba26dc0eb09b6087446744db81b2132c4db89e301d625fc4f081cd8bc24a32075c0d9099603ac48787bb08d503ae4ed89d90e1e03640a4837b07023c9c4e784f30d321274265861d135e275c07592732496161c8cb40eb86fa0e0432886532119036607581cd01b2243c0a784db13ae492c4ed89d90e1e49cc475837b07023c9c24e84b9139e18744e388dd0d321944421884b10f21ed433e830b132a25d45a492bf040e082437e8e57060626fc1218fac89b7275c92589db13b21c3c939837b06fa0e044d785871e4e127426a89cf0c3a42442798699232e194c4ca41cd8986036401080191aee025c40881cd11a2241445389110b0e021465941cd9022008400c8097096e19ec6bb84db06f60df41c0814f093a073446682191192495445c48cd86f60df446f88e0902312dc33d80d909b60dec1c088f1122623340a78219039a127226dc7110e1e27720e6cf2709b60df41bf8b49041207342ec8459138217844b741cd9e4e073447188dd0c3a204447488ef232e23cc4648587117123ce071897b0b0e25b2474c8cd01c625f2408cf27039a2d240cd88e311ba204447481ed017a23bc47889b5139623340ae80850e8203ee3ab80fa91df008400c80971aee194443e89aa91d31494299837b06fe076c2e78897088226ec32889b891c70d8c1b3905312d5237627a84f31389073634a869b0d3249e491881cd135a23044e889d313261f6e2c387da90233c9c26d8b49033608247a088111cae4afa408c8e302ba26f226dc0210032025c6bb84f711ba23844da89b3135622e44d6815d0e1e19442ef80e504321a6447488471e8220a440890a709b61122474c36712d923761bd837d10fa0e6c46e88e9010a232492a88cc91d30dec1be88f111bf495447748dd86fa328a43ec37b06fa272c92a89c88cf703641bd838113c624540a7849d0c3a130c25b89b7139a278432887150b0e19ec43e88611e5a25fa46dc0e312e91eee0df8525004e14cc1bd801906fe03445dd41cf8042006404b40d9837e009c00c80d101b2149429985cf06f60dfc220893c839b0dfc1c088de81b306fc20f85250a660dec1bf85d501b2225a088c37b07021272075c8d901d6073408887bb039e2522452c0e3118121fe1a28f94839f1c4c10b850b106e3cdc1bd837f0702127482784e5024a066c10086fb221a073a3ddc713034622bc3a3c2170a162104278891d06ce038c4508b1702ba251233fc91d06ce178495488468bcb20e48eb4471a30648120e6c11111f60dec1c08ffe81d723cc3dd89e30e2e086c45281110a0213c41b8837b06fa0e0424e8125029e24548eb8839106e1db44128f370cfe07342f28187030a0c2c018899b12fe42441b389cd09aa491485383c101ce038c07584710e8d1eee1be838102ba056c88d45e58cfe0df41bf838113aa3f7482784e5134e081c10487030d2a1c141b184b508b227344e185e512fd19fe0cd81a3209e2752088c11111e6278c33f814f23ae20ec76c835916924afc0f682091cae02f44e19029119d19fe08889e311e6187448a8717043613c41be838112fe0d9c3dd887f0cfe0c2c4cd9091139a05748eb883511b6491407188ce91b70d9c4ea904f0336233c07187408f7720f48eb467f8e2e0df41c0867d1702194c88d411182221eec57b838106fe1394389861d09e2) (q (ReplayFast.packedGroup 6 0x86c1c8473184621cc2457c03b21e11fde1a38af48dbf0f1c3fb456b8426491a19bc30d23b909c6138902b115d0bae8eb830b0ad620e2173c029002e131c0a942718eba09c411b8235115e0cdc45888af046e238a138c94d09e223dc10b8237046a22bc19b892b0342239448c836704660b9c6bc8d8d04e609c44aa871905da236a173c8f711ca009400b80d1123222ac071894d09e2085c11b8235115e0cdc49581a104be1adc11989550e3223447bd892705d60b9c8898dd90a9609f47e442e791a2249c457871f0e3224642f080e309e208dc11a833712560d9c17686df05ce381a36fc71909e21d040ff885b0fae17dc18f85b90d2a1b7a175c91901c60d9c11b823319b63394175907091cb246445588f7129a25547ab87190f6620f48c548e38c8e0b52177c2ef03fd227e18f889f064123862dd878891bf08dc11991b691bb24844ae81f7125522be45788db91a2249a457c237115e236616a849905a522be4908539046e00a42938235002e3b1c325872317262e8c1b7815304020cd44579271060e2352468c23704660bfc17e86fd119f080c1b748bb846e08cc7c8489f84be227a45cc2251ef922d621e927491632484495834111ed22be4908963068624aa43ec8611db208cc2ef8f0b0bf2208603b87558b02096a176c31d05d60bb47a0474789861192390c12d02a606ee11b8d330562346a015c1bb0055112e11181e686731c0c37e834d21160ce21cdc39b1016208422586f1239115ae329815b0eda1f0c43c818720fe19f429bc125213d14ce25482468a5b0ce419a85258b6604521c0c6870d1a1c2a1bec0af1fbd0646899819100ce01946d840d98cc215fa02fc56b00bd00ae11b82350d660cf200cc01901b214dc29285330a5a13143734019805600621bdc54d0715006649a895900320dec1be891d115e038c3808fa9043a160441d8ed902020e042d1c3c71c81136e27c8bbf176d111664083c319090e0600c837d06ff0f141e48e4e86e31104232424988b211a200cc249003109be06e8458803300643aa4249899a036200cc0190057132406c40278bc21d1a010c0e520dd0066222837d070222c443e9091117600644ce88b912da26ac26d821901c613d40ae8be0803322ec1be838110fa0b7c01384450a6609bc010801902ee025c06c837106f60dfc390868f04aa46dc0158c5d192a32446498c65189a327411680610ad6092c2ff85a30a9e0922015c537088a00ac14d829f06fa22d46538c5b18c2233c89d48b58a6e1114015829b053e0364338837d0702153445a862d0a2a17fc62f8ca118a6018412588cf9dca45b245ac86910e23b843cb916b188a44ec627472181b221f433184450a6e00ac39084150536190c45a80d88e43036443e8663041a233c3908692919f008400c8177012e22ec06c887d0c860df41bd82df088a14dc015829b0d06036434682030ce214cc1bd837d06de467c69a8499119e30cc61f8c3718720a8c89348cf85762cfc18887c98f921e3a390c0d90e42395c23448bb9176021445748bf8792380245dc02b0042009c00c92b689b706a40d084da916b1c8c349487d915e247410c844512520c1c0ad80210a5a09440158537053a00640bb809710fa021449a487d81b21c8c458887d257e249243ec92d01c623ec0d0887d164a2f8243ec0e305c22ca45f04747848609e2222c0d90e4622fc462844511f621f445a88af03f21d7407188db12fe1c4c3a3487d81b21c8c1b78203118a05dc0158525004e14cc1bd801906fe3884466815304a603442e784c910fa11047c688bb135122d645f80d90e462314222838106fe13b43ae88fb0a6e1494299852d221622d40ad86e707020dfc27688cf13aa491438c89e0919f45dc4a448b5916a2652466c663060522d606c899b132645dc25d815d1321111606c8723118a23ec1c0837f09da0df445f80d90e4623141a688b52122237419f88cd1292259410980d9034641943ba8f37106e3c2422284c52189111606c84c5088923361a68924916b0cfc46688cf0426442c06c8993130225a425d84f303462644832815d0eea1d0407188b4919f0c1c49248cd91fe0c1c48048c5869e2e8a45fc0d90e46009c29986a906a20dbc100826b067522f62c3870090fb107c29280270a660dec00c837f0baa45223edcecf19dd1f0638186dc8e571cac045467b8e2a1f6a0e7ceff22f5044664b8ca3078632ca06cc9610cf6132c08881cf01b219ec25e89ab12e227242c3887c8cf722f46bb837d07021f0484880210032025c010852d0cf522f625c87c1839e036408885370a4a14cc29688e50f82135243ec701117d1f064e4821b0e2e475c41d8ed910c21f044e4871710fa16e4867897090fb26e44e4837b06fe225c05e927b12e11f061bd837f08b622fc4de80e501fe425405e8ff886af1bbc22441cf8222131c26181cf098612dc4d58d7710f9036608880d9138e12f4475837d070242444ca830b02b63d244e788c504320d5c3b5901f097226ba1abc8c511b613cc93987c10e82111479581a904f60d5c4d241118222131c45e88cd099626ba466c0d90222131c45e89d72496415c9398f49139e194427a837b0702161c4ba90c31e0e1874350849d134a064c45248c1844a229245ec8af22d21c5c45e90a9107621841bd837f119a230422048cd8b7243044ac48c1804e) (ReplayFast.packedGroup 6 0x4ca237c46f0caa1292455cf13114700ec872487d8f1e3bc42c44851834637b2410c03520211f5e69f919e8fab109c943409580223ff2023c047012a46c20ddc2cb03751e8e1e490268e9f090c12d4721806a455a373c2e105051a76170913a8cbb011c0a9464b98ea1072314c03b0c29189e1f784d48c430f0c813452780aa1caa281c3e30939134e0a78b48860b057485b42f184360c3493e42e78a62148c2e842738022457a12fc63d1f1503ee10c80fa848b19748f342299fd220b441a850283fb0ce492483010df6233a0f9c5c90b96242a0e7c21905e6454407f414781e203cc0a341bb822e31da014c1cf0759008615f8183163d007e00f892104e20d6c4b180210052116c22f88ab003e09c448c89550bc225340dd821d1c2a241c1ac8984805300a44558955003e09c40dd88f706b224820ddc919204a24e2014c02108ba22ac014821d129900a64aa871112321784071801f04e20d9c29c85270a6a14bc49089310dce4a34278895111be249c4b087b30fae3d5c13c8359069a23dc49581a105da42ba012cccd19ea0ac4671401f92aa007c18281f304e20dac01288c506ba09cc182823700521a740dd82b3058e362a014c5270a6a173c0f983050c96007c48c8237045208cc493892b1146258c13e825f0c4218a46c58ce31bae384412290a11bc5009613889190bc2007c18288ab03e6009400b80d105e200a41a882731256192c48c8237045208cc12f82e7124e228c47b821d04fa06846c58ce31bae07f401d854f048a1a7c8914273846e384c493827d125500a6012801701a207cc182864b053e09c429385350b9e0d8418a80291b4a399467a90e71e9a378a014c29f002e0c14014827311ee05dc39042f1803e0c140f987190e220b9c4b1827106a224aa173c29f046e249c4a6827d05ce384c6c582ef858e34ca0fec91901c609c419f8367063e1f4c3eb87d50fb21f0c3d8888905de07f437982f085df0bbc42544738e22170486743fd8e9e43a200fc01f0a72149c29a852f11be2542182c01f0a7208dc2938535046614bc18291b712a10c161398307124d09ce00f847312b9007e00f8309061a08dc11989271f222352015c12d2081007e45581f3004209c448c8539046e00a400f8527004a14d4119852f002e192c01586250c4e0ff415882c71bae06ec139869d060a16e42e885cf12aa11741ae84d30dce46e422d92b68d3b09c401280171e190ff611b81f3202d0c161588e1119c62f0c96e8de2805707cc45582371c2636941578d4b053e08dc0148233002e0c140a98f9104e20cfc4aa892711ee1c5413e8215125600ac9118946860b19c4138823704660d741fe8963060a3e4417e88d512862594387815504321e8a325c237046a37a46c082b11bed171e0d1906487fb09c41ae834f11b907ce14f82710a72149c1fe864b06ba00840f9845f12aa22ac47b894d1232038c2f08233125a208444641f3853e149c29c83fd0c9609c400f801706a2421403b80971176131c4aa89310b8e232c45b88b311860c240f945c79232178429c85270a6a14bc07184d30c762542269c21d042a24321fec63d09920ff446f894d09a6231c4ef899713621c4c7fb84cd11d9134e1fe84c9129a22ac498871911be249c7fb8473899a23521ffc0e312590ff600f8233002e133c269868f012e096a010c95512ce22ac010880b106a3ea2010c955004222ac49f8967043a24642f08fbb175221f480a8fb1123225a41fe83ff06ee038c1148fa9125a2ec45cf88350062016429f8565105a171c78a88510d3a029423984dc92d3087438c8f57201a1eca43ec8ab12aa008449f8fbb12ce246438c85e110fa1ecc4328f57219e17e429f8969084a2ec24b4c3891dd243ea43ec83d1f5100864558967043a255448c8021102717847d84021927e008410e871920c621f441d4021927e246407185e1043a38544b487b304f23d5c2dd85bf0e3213c401088130ec2040407f8057114625aa010c91901c6178410e8e1512d21ecc13c8f570b7616fc38c84f11f762ea41bb8061004225ac5d84021843a1c64010496b8fae09c419f891906ce08a40188c1721d21a6c3a78847014a227a4b4c21d107a3c224b3c94d0e8e007c00b84c708c2025c2629084928f0d444b1402b925600ac4a349658a72149c29a852f0ca219744a888df124d23764b188dd124d258641e90a892b301c45eb49498e3e31424a2c90f03cd250610f8f8703c924f66d682b31b1910de110871f06ba10da49ac0f3005924b610e8f78925340ac2e949258a9e0af48a79154800300040058130875744fc1d5447b821a11ea03ac52f0ae615c403a802c923b08ac88440fb81ca0574042839b01f5245610c80850c773cbc80945758aea4a2a00cc0190c7513fe00c84fe8c6b006431a491380324bc2355c0190d55244600c92ec87e700641f9490f8032408a485c019258d242600c8c30920b006492d414180320502481c0191765240600c8bf691ff006484b41478032051a47ec019206923ee00c8f4a81b7006406d416b803205aa479c0191dad175e00c85d6805b0064016453b803214ea46dc21711b50ab619f82ac91e301cc60548ef88464b92475c6a70db1213e08e884e820700ec08144a18aa21282474c545167d2396056906691c70f445ee48db8e2640ca468c30923b522c610b92168723))) (q (q (ReplayFast.packedGroup 6 0x351c6d082af1c1d26f64de89bf084a109c6aa4cb38ab2246436585ce994f17ec7794ca5823a04641074ca38b5a106a2d8c71b0d2516b62d685b0994318d490748c3918612cc13848278a3e209a640c0431901325638d89a69917113488a9194990f1c6c36e4c858e2a2eb2334c03d0cd1320601d803f198531f631f86e098ef1c24382861b120531d629185ce988b156436889190ba12c4e5228a83068a29c257ac19515e919562e586548e430af4390499387e206421f9c27107e504ce01c81328d5f152c1c446178c2e311223ec7151625104e357847c837306e420949438e3e250a199c6170665024e1f38992811f024c0478c6d803e00b2633c4f52091318638a909a8e870d943a140a5845e02923ddc34f0f752bee38a8afa91ff48bc47f484f85820b0c6a547ab8c021eaa3bfc2d9109e0b723b8c2130efd18860d0906482d70c04917816a8baf1dc411982fc8b8721542e1448189aa4a0c84843359b3e391472686211cb901d62b7857109aa175c25a848100e90a361468334985b18444b54c2798c2309c2108c2c98c3109c2118cac98bf1c4c85f4c538786397227ec4fd0e15236e1a288da98a328745538a8515460cdc5394c4586520a5a20bc0b7082d30fe53e8a812382285a61cc4d5091e424261bc487151104de0a28137005930c655886511555309626a866d2441302e1bb91ac97ef322c71981831a99101e24f84069223244427340bb840e02ec0b543338666047414e4669808232fa2bfc6690afd2f862ad90f4810f00d40434bdd859a2dba010c03300412f5e2d98268978712f487e405f86ea017a2aec55d072d262e02e898b041d2efe71e8ce7084e38ca5ddc3b70772147c88c4ae58c2e0b5251ac6cf0b4e17524f7c21913dd277e47e8b7c8ee3199c18042f382b61dc417949c58c1627124b8c97113be0c3457249df93be28d25dbc02304cd2ece20685b69737154c4f04b858aa61742340c7150d012c4e38b870f16252e0663d8e25078a38725afc54d0aa245bc6e94b398aaa1b344834b35815e1162594c55322b24acc36a86cf120d1ac60c1812e8d5b1ab435884fe964b04fc01649dd8e06277257bce49190e0f14728432b865602c257ac095226528c60c791a693c719dc6fe49e19232173a2bdc57b0d26198c12849df861228c2196c5b3065927762db866693b743e424e49d98d6647a24ebc5591a7e173a4eac5cb0b92199a4d7c01b135d1dfe096877e865b0cb413449d38dfa241249fc723127d2746391857a939f231c47b49cd8cce1c2a159cda51b160acc68d49cb939630941e48d04936b368c4da8d48938f271c66749cb99f633fc1e38c229393169c356853a89fb13f4334853a938f33441e18cd489f7143c25b84fa938b184424e49c38032483a014c67700512706681867719fd26fe9308d68937b330c6648421198926ee2ba83ba937326e46ac8c3f078a35824dcc9b907920f0c61c49b9986e0f1c6a9466b9abe355c1e28c3c8ccf19ac333853a8b6316c438549b79f4647524dac2af1c2126ce6cd8da1078636724d8c66f0e1526be011817489f7083c27d81750237046c24e49ad8e160cf4309866e86570cac10744b38d9e1b54385407180e212ca4d5c6771cd526a663e91c319360f0c65248bf9b5e26a445f8c6693530f0c1e28c6c934f242c34949a5831a064c10749a39a5e060c6f849a1815a14b41334983930633da4cfc61305ee246429d499d8976091a4cdc209040a07a24ccc7030df61a4a4cbc2bb21c11836086860c932b38fc1638d409327156c21c90f49323242c461498f8ab610e42e8498d887a11924c5c4b1077126261639156930f48ec480418f831e065c1074985857e36b24c1c67719f1260647e80d492ff231c128497d99aa19dc66c490f921e083a4bdc117005925d60d18699208d25ce4b98cd70a7e33524b9c5450a96344a4b8ca81248628ba4b7ca19142a287451083a3144525b648884e892d71aac2724969919a0c0c2b7859692cf17fc86a49658c260a624b1c5b1083924f635584ea90e73bcc2fd86c88827104c27341b7836e06cc01644b3896640c23dec2051fd51a860b4820e89bb03c423442a9855224f468e43218c860b720fec287069a07f202dc6a1042e487c41a882d10e60ddc0d184dd106e3cdc3e788390f860d8c38b8b9917360c8418f919920ca027c09581270e624364450881f00b61ef4179828288fb11f49754961864a3bca4aec34d0eb925662a891fc92ab0f6429946e7854e1b9a037c06f00d6083a4a8c059078e060c019808a929b15347d0494783ae083a4a1c6a906a21b7249fc6630d2524e634d834525e9079611081af069e0792498caa5153624ae2e08aa89243083c487892080bb01744ac457580ba15d20c8c05d03210e0602e8380924f01745af492180ba471240cc05d1031246602e8db689f7017427d472980ba1ca2058c05d0161243602e8b3891cf0174473490780ba49ba47ec05d24a5184602e86108c17017430548fb80ba496247bc05d1d8923b602e92cc91bf01747a2461380ba184a46ec05d2111046e02e811a91ab017447e48cf80ba3d72465c05d1b61231e02e8f829187017447d48bb80ba2e123ccc05d0f31002602e80088e170174385420f80ba083a45bc05d0c2246fa459c05d12b20eea32ac05d04661b2c36885c91f0614ea099c1090382) (ReplayFast.packedGroup 6 0x1b1c404888e857335444ca82b9056a3732630ca3d0c263b1a5c4c54524ce162a5b5c0bb11992ce61ee8c8a962b0d3c7ba457f8bd215fa578c501162925ee1a88c8c883310c420c489f846e25ea03ac52f00e91bb6376889e85db0d8c176477b842a1dea1d5c37507552bb63698b3895d71c8c4d3499f846e267a56fc36518cd244e2ac891295b7132c02341eb9eea07ac0d68b88947b2b6c42749c9817635824c1c9c9210d011e261804692e3254c56b89570cb62a5a3a7c813201e2982023c0470cda0f041f183ef086210f420f85b9053e25c46cc8d050cee2bc474946678cce1d3a130c09d21d23d9c130497194562b445038ad514d60864409438f9306339a023c4c30cda0e3c56f866d083e0f042dc80470b92172c915871f1286383c7be8ec70422080c2eb8d9912e228f44098a7c95c30fc49484a2f80262daa3ddd24f0e1505360a6813d00590a5e3839234808f011c517866c808f2b7c7638297008e19b420f83c10b72116c1f7825b04861eec23e8ae115d629b4504912f15ad2bae3128dac95c311f45218a4f225e27aa3ddca5115762b445038ad5042a403a14bcadf1d8e31d48d587bb21063dd208ec299023a0a5a56fc66d109e28be2dc845b15d528362d58f9a8e9f02ec180466d8986174c7be82051e1a19b42e98467003e44e4506871f0e9e0a7c35b8f29089a119c22183c107e2123c51749ab935639a2517c33515da28bc8138e890e423a4a517cdbb1b8a37246e680591c01283616e866d8cda24a42dc84c31502283438b8a2f14fd2b6e8e38ec68cdb19b417385d3128646ac763466d899619b2517c9f314ea295c5d68a4493cb22740fc90748e9f156c762466d8b72174c494884f0cda1d3a3e0c21b13c91d3e5408f7d0eba08445068717145e142c53f8adb0616318474190bb0b0201dc3a7466d909e174c4948f7d0eba0844102866d0ab61f02336ca810b72283438b85d30e3e17442d489190cda142c41c883b104a218456f47c18ba61f044a1900095bf2a0438b8ae115be28ba3e0c5d31efa080c1008f7715c61f0256fd205073229fc8078fb11026176422c8ade8f831f041804aeb942e29fc53e8e8114ed28e66d292871c9526566d482bd1ce9213e427898595d626544c28d1c932b0ae415b8d28909f26544278da5058a346a517ca39102628ba765c3db08b135467658e3895d70aec15a82bd1aa12b6e56d881315d53d7633389089cd709542434db9994a0a526dacd4f1b520b1c73a4c2d8a5630b230bc61724a2273a0efcc4903cd07660ef81d9119d128673584a11b7215046da4f4d9cce2e9c6d44f4b80764482655c545173931ce1e18c72993f327c65583c319253d2624e84b710e53d1635388de9e5f12dc8284daf83ba36ba578d2871b992b8657090cf15e1321636586d1120d2bce3778fb085d7086c1754aed992e409c62a4ae39de6127252ac7150bed28365408ae314aa2bcc5768c8514193cae38b867c9e4f00dc0208c2e9e2b03cc1284f0da456215e42b84668f3b1e7487443b589aa123c1da84b49dff17844234b1588fa1c4c38c8b149dab3b54385493581e224d2774c9191f4a1c2a772c47f0c353b5e652890c8f831bf43e0457f876615fa6d6c3471b593b5646385ea9d9f3ef44444ec581b61b72756c1c91a1939ae250854f0a8a3a5a6d6cdad250e39aa753c295124e0a5c6528457247534167538d049c7b1bf471e4ea79d1e34342118eac9d03086c8074e578362139a124c4310491393e1b38f7e9c7f031c07e4e3d8e061c2427e4e2d8aea14ea6f4cde9060e0c345464e2994ea2ac41868a1e997732ec7538e81078e3a5a315c845003600743154e259406031c52648b388aa22ca710c0db0db538663338fd6828f051c3de4e1391e63e020c6c18d1c2323f481e4e0f822e239a276c0b909d930166028a9a804319dc2a080208b4726a44e584271c5911161db83b90a5245c21bfc5a306fe1112703c01d01ea3292700c5ff0fe5097e12f869286fb10cc1be45b3a3ea397a198c3310b653766785923d020136465248345152105c60b88dd895cb2b946c84df78b3e17124e2c4bb138a41426f7c427192d2cd60548b349bd328645158309142d0f865138a2b14220f845124dd981e649b26ebc44d112d168e72385a318fd02ee10680ba9b7b39846a282c71b3d36de7228db199de109c72f4daf827a075c02e802c93d308544f449e5843a085c4f24d999c8a3fcc6cf4c898c6e191429d45c58a9617141204c3599120b1c61a4d9185aa44d416e4d819c664a1c6cc4d47803a351a3e4c3130f9209022d9c5b30d6935fe5ab8e3280e301c422c4d798ae211626bbc36b065a1c2a6b4c0e31ed5358633383029a9b0bfc03882fc9a9710cc06a4d498e1615d43374d47803606f40374d418cce0bfa699c1e301ad34c61b58369065a441491f8ed50e160bec1954d2d887a035a318cca5053918ae0de805c8a2318c4288862a964b05445924d1788b6174a08ec11d067526564ca8d98998b329414d40eb81d6331415782c71bdd31d62988c749a0b3a3c5d38dc8908b21141de4cf9949a068454a42ad8a9e3b0a154c2ad055133de67e81c91aad2116422857499cb1b4436589cc99b707840ed820e93bb1c244ee4cd58a3e3e7a668c29b2476239a622cc450ba5332669083c31a3d33166bf8d88997f29f490d8a16937f)) (q (ReplayFast.packedGroup 6 0x75c0ee806f15c213540b8846882eb02bc6a541138976131426484cd0932125c24782970d221a24694846b235235e4089801b01da2df43e24113803e012c86d84590e0a179c147811302ea00b4066815324d213fa147cba50e0a176420f8581003e012c4658023019a23f40a98211053e13fc30d81bb051e057c7a68d1b231a1fec4b885049af3007c102820d015203cc0a68e109a5310f466ec91917090a5e2668d2901020a5c0ee901b0932007c0258d7919ba24d48d44d79899a0a5c0ee81d7098a132400f804b1b5e01745f980a9019a1f9a694c4bb099212640a7903d01da02a44cc8cdd0e4615d266ed20f08b246a2642c6910b1e3b146314231846244da17ed2291af2165a0b7c16f05f91cee1f784648b6716cc71c469f8e7645f213fc69f04fe40ea63fc5591909318e2a992b31736165a1d1c3a314e52e6e3488689173530fe103832a935726ac71944358b5210d2593c29f164e213a529c447109d017e5408a7d00be29e205dc0bb13ba0c0a528c8f1048d1ac615d86b0949f15548a24a478a9e00d48a1498980662622407d17b0b12460c1d6880f22590f5e03483d7012d10d62ad84350ba1064e696902b214906360c9818c94870f642da44a5905207fc8c384a490fb151488f83c710f928462a283c700b216824f5c3c70b11268e33185b08ea315f403988f107b20ef21c4c9f313ce0c1c4fa40cb813a3b7c3a8885321ce032c1a28388928b02dc51848b383c222cc66d48f98866035a47ace4718fe39046cd8857a306196488f47f5883639523f3c85708d51e766fa8cdd18c61f9c6f846058dfa44a2283c01f002a00748b0894483bf077c0f64417898e467212fc6d904be1a9435184fe821f3cfc20b81e680bf29fc3388a1714ae17841b3815d0ca2127c10d87170a0213c48eb8c3f205a20d441d8f3d0f163b6443089f30c0a17841b3821b219e038c3808f57020243b413c859b0a0e14fc04e807f021e017a038c20d00e1162e262846888932a0450b8a7f14e6295c42689f286970d340de43379346319216bc1ef2162417a0afc15f1422131c5268a4f05ae29440af833685af11240afc7f5149a086c52789eb1ea620ec4308ed9106a3cf442082d70696294c38988f911ea290c2f0815f0e010b5e3fa8a4d149e0d2c529871309e2475c41c8835107621e443082d7148e0d94185865323f219f469490cf14850b5e3fa8a4d149e27ac8eb82d710763b6441a8f3d04360b7c521858b0bc23d5c44480e30e0201fc8be879d01fd3cae2f087fa94970ca41b04a49907607ec7dc434b94920d2c5284a498fea293410d89eb149e13247d48a4910760214525434b8d6e1fd4526821b05ae475c41a883b1e7a3b645278a4313d61c047ab881301c6162c2c2838921da01fc1a54a4b9db2162a3fac9eb149e130c5248a43109a1fd2522c15d20d1213607185e112291fd62628a508b171cfc521447181ca3c2c1cd875688931334508415fa19e14fc10d84f106ce038c4448f5721da040402b85670b3e00c404e80850b1621347708727014a41ac0af877685af293c16b8337942227ac10e8a430bc24a342658a4885af1c5c8eb88390f8621e4224815b06160cdc329907f216e2914795827b024a18747dd82d706b6294a224ca4313d6475c41d8ed90436038c080807921da291c430883510163cf441c88250e2e433c2f08701084a112413c85830486092c243879f14961fd42384fbb93d61c4c10e850b107621842398a429b2f16a46cb47bba0ce1eea7dac59f04c519a664086689bd30a7c6f44d959b2a289a7d6cd9f0e6e39127d2cde9197d3e8e32388ea9e37436c6e84eed9db603f24c8c553132245622d0c0351e3513662d084d908f63bb420441238412048a031ccaf00c630a2175c71705d53e860278608951f19ec54743b7896e0eda7cfc53309393e3e38b8f8e9f37125c2204f958bc249027c7c71915a93e3637890a29f07155c1cb4f81934206bc87143bf877612fc1df4f7f8daa1b3c2e484fc8fbf161c80987df07952eee25b8bba8d8f1704363493d9f6a4acc49e4f79893a12a443943318c260cc4385496392c611027bbc56704953dd636a85d292c723ac4b186d89ecf3b5412d4ce78a963f1c6f145758aea0ef2613c0b908b11a066138ce689c73e3c340420b88b202dc271820a9e8f484416e4b5f96be3d1a3b4c7691b053c3631f85cb1d05230e2f588c29d271b547494ed5a57a3e1c47b4e9392323a22271c4e308353a2636a86cf1da93a0e13880db190d3a06567858715a139e671e84b489df13bc73c8e970a8e3a5273cc53f0a823a62734c2c121c120c635488309c9f31947af8c929b2336445544e0f93b60b5a700c2bf225532ce1bf8683057a32ea270cd0d1d7a109c747411f823e1382325c7030df632ca1d1ca7714f229bc1d18a5689c302dc270864a9ba3091c12d4dcf9c02373c2a38dd09c0315142a0853f1ba536b62ad85d1244e44e430485a9002241ca6a8c5d322723b12156c241252a0ab2694c5ed23e5048e1068123126927a610989e8916f22dc90c84889a3b08647274d1b949a2b4c1a28a9499cf326c649842518451fc632987150fe1323648c8e2c9917038c07789fc98cf29b45218a5b11b6299a584c0a901e926562e48466911f0dcc1ba8e78901313c427a84f71611073e07281ce8d831c3c36046c7885a) (ReplayFast.packedGroup 6 0xacc1778d73055e38ba177c2b105dd0c7e0d0831e84db094c7eb809681df04b46a740eb87d62f82017c21720c63ce40e8402b8056125c0174095953a0e1452e402fa0561d741ad802b15ea131422e84610e4a131c24c8081145e258c5948095003e096c36785c91d1227544bf402b81d600ac0178725044e118422e84c50eba03bc3f8835b04da046e22484c1023509b622e841f09f209b43678737098e12dc47d84db15da367a136c6d90cd21a8c79740eb80561c94113846108ba13143ae87f106b61adc21c842f08761b6435186a5065a007c20f84c7072a0e4c224866701d637a4493402b892a1d743668725044e1184815845d098a03bc3f8835b06a2107c26384b7091a23ec0af811b074626cc57e8a9f13f22a745488a1d04da2bb401549b392da04b44d98a19199126ce4d987371a8525b65158587145100ae0ae821501ca0d8c015479d85460aec69e8d37078634e2136c19b0f422be20eac9b905760dfa0b5c2a3057634f208dca8114e629fc53b885f14f100be392822708c240ac22e84c50eba03bc3f8835b06a2107c383811b02d61b3424a844104da005424a8725003a26ec81587070046007c35b84c7091a025c4b6802f083a16642248ba506fe07543ce4ba594321a0c576caa7061a287250cc73705460aec69b43a3937e372439b82bb1ab105ae392822708c240ac22e84c50eba1fc408d8023002a0d6c35b86d91f16419c0b5801d0046005422e841f074526d615e8d72924f26d46cf859f19ce30fc67a43a3898e025c25b802f074637a40ea80ea8237007401186d7087203d408d47f186a20d6c3e3ccd10046381a077c75d06b60d4419f84c5044e11843928be91652095457686d9174a3e2c0779299124e046418140ef8d2a3e2c12a846108ba0bfc0778a73154e2a9454e8a91150a29742f087150f8d03be230845d1f16095417f866904b240ac0af84c701dd07564da8d9f0a963b2478c86ae81df11240ea80ef010a28ac50d8a291432289450a85e10fe103be4fb89e713fa28044f88a0713ea06a410984f701de09f43a1406d841a01b2710c2191ff53216109920297874a342c38f8c921f09ec4ec47478e8e119a345c21f121d111622684448d0b1564119860f24fe14ec36586d1118d00662a9868b0d0a163c48c801913c1264e7cc83d707ce147c5e146a19fda03fa2d7c3c524b90cae2a98c8485f70da4196836b118e264c47b8d31064a3be419586a105f635dc2d7845b08ba1352150c2b505420adc68c4df5811a06626d7c30d23c935e61b38efe8d3f159c34f4d4b9baa3d7c6ee4d29811a02440db4ced8cee35ca672c08d012200b2671c543206d33061f8915298fb15440218ec90f2a1fac44a4c3f853e0b1c1588cc1238e338a602c2cb18912f5e33b917a977705fc0bc8f408143014c050872696fb0c5c0538fb496073ab47384769821a1da257fc71920e917462d484310ba1170e2a385c30c5d2b366768681030626f255fc21b0ff501c605c80b117ae48fc038870a886b156c21a848b12d52ad62f0827893d33c3463e4447859a111a043d0e10016021a4efcd831363207c3cb883e84630de41184993841230fa4b8c54324c9251e1e98bba8cd31c7447543d780920f5a038c70900e1195e1a88656851b0e0c33441b383660a32447c21713d10dde1bb888e863707744a342ed86360bb20f5c22103d50bce18582f2921709c471048cb8ab2339244ecccd250e33a244dc1f91ef521261b2870f0ca61be23ccca491fe91dee1f791588eeb1c543888b028d9312dc364467b9c7233bc0e48d448bd738f448584d4897f1c7425f89b089fb172c06d84fc8b4316942f5434b86b20d2a099c10922c604ca017c02f01a2307a09bc2dd026e417227fc5590b9d13ee1e1928687c3036c3cc439b8ba640ac60242978cf23cca147c5d305ce45848c280d68377131c235414d878e016401a85a11d92226c43a887d04321e3438a913125a1044e1518e2e81f7018c75983c71d35020604084b9009605d400f848f029a006c48883c115fe130c05580a9134a008c08980bd024a03ec06b815308b606ec19f835b069a057c1f0884904262b4c5688ac714062b0455b8acf152a33e423e869901ca057432885df06c63d020ddc081009605d40a680fb004602ac05489a502a634b4261801f091e006c4888113093202f409286e105aa13fc5698a0914da2ec456b40fb898602a40f180cd17461bfc3f34081829a02ac05489a5051e02041ad814d015602a44d2828f03c6035c0dd833f009605d400f848f003624440898499092e02f4092815f052e3be426a845d0a1e277c0aa84fb01f628844f38a2301ca0e6c3ba81d289f72a844fc8a9d034603943bd40fb842613ec3bc81cb03462ad455f80fb140113ee3b68825030a02144fe8a07240e27fa14bc15f109213ec14b867b07c121265788a4121262b3233dcacf15a2280c33d8a888c373a4465a83c51d410a3e0a680ab015226940258175003e123c00d89110046044c24c80bd024a0a3c69681530dc20b543ae82970eba13fc56b8ad915a628b450487151fe113fe0af85b30c362bc427f81f9034641d4500461b84f636544f48287208a2a5227fcaf111390a5e0af8aa915462a843898848851f053406681718eba11aa0a6c14d0a1a40f45be8ba2829b012c4c98175022640f40a1801f029a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc403480af015244cc5e580d316c210f42468bd5179a000c969402d966e025c0558103005200b40d8849916d106c604b8103015600b45c3802911d21e3440a92d3091a2fd2016c0b707e202a400f8045005201a4057825701a644cc0168177087a041424681b100820ebc5c5838d172d06c605b801f008a2d540d88b70875f150c4cb40978156040c05b8bfd16762e541ec8069008a15448998097003e02a45bc8177005a2f4c08289968157040c01483af092a2f7c5c183f100d202ac899880516ca2f143cb88e917d50ebe0148495165d0ea605480d487474b5444540d3803e095c1ee804501a502be057868a815702dc00f8257008a12a405580d391e6034c263862108c509ae44187fd0841095e1ee8069233906c608180b709ee13cc27a841f086625643f18f03102a11dc0068105080600b40348bf08327155491391390c9622ec8ac4103805212340818c0882eb02dc0c98c0e827b24a469640ab816e107c21e843317de10045f140a9815202ac5184103823e040c01483c30206043496988171dde05d41e083ef07e204f20bac3af174205d412b81b1165e2fbc5e281831706152c4cb4175875e2e8427b8beb2306094c597410382064b4c0ba8b748207205c777810307460ebc014826b0752095c24c8b588753094c5d7426b875205d458e41038206205c777881f0f2e13c45ca8bd30aa22cfa0d8c0290d1e02dc3bd843d18fe209a05bc42302ea10645a78b75016e0fc40d88bf902063044278801f0fde09ac3f18895182906c61f881b10846113425b8606816f05d45ba842308322d3c0148b37091a3024969881710363bbc3f483a9111622545fc8c11182a0f6c05b44f187520ebc59b82571755108e5a7842318064b5c78187e3083225645c841b189e613c40d88ac686fb156436885c91c5906c620c8383005213d427881b106fa11a420584411582192c7e8437d89ee13c44b141b183622d3c278831b9c4a2ab20d8c17500520c6c0d881ed06fa40848cf437d89e613c456341b1863610641c1844109e606c418d84f108162c3c22d8b01083e1cb4014861d0dea1bcc37584bb25262c4218dc17509e613c418d851106fa2c1a18dc17503da00a427984f10ab21b5c2ea8a350b523f4c3b141b189e613c427b8b0b036205d418d4763960e108e20c8b4f0846300a396c4f309ea13c44048b0508162c32288c419169e109c60a4419823e2f9a1e1c49916c90e9e0d8844a86fb06c418dc22103cd05d624c8028827b0e9c09e8b3a823f12540144103878610645bf40298206047c014817509162d2a0bac103023e05d459e8c1b09e6360c40f8797107e2d0208fc0291dc6122c08f831b1812306c7d5881f0f2e4ba4608431b82ea2dd208fc17516ea0c6c5c8802909160f8c21d8c1b18120b1c01f84f3023e1da40df817722050c6e0148c1b09e62ccc4ef8b2082eb125c014413d89ee13d4967405d809605d2014cbe7027a00dc288805d009600a460a838d02ea300a02ecbe7027a00dc0148c1b16ea0c6c396881517f23eac1be841f00ba3bac3f68797107e2e5a1bec029182a30241c687f118050c6e60d878d107e2e4209ec13d17cd07760338065063504f6288801f0052305459b876316ea2e44021838d180602bc1be81d703ba04f446a476380523054020838d0cf6300a396c3c507523c5c4a6405d871a30246018bf907b20172288c103169d12a605780ad124d0e3621087fd23e1040e60d8511095200f4213838d181212a460d8511007a151c2138f110fda1e5c3f18efb17223c4c081829f05622f6c5e08ef312c20c548738bb889532f9c2458be7183613cc6048b9113be4b821d7c4f709ea0eba08fc7631f550176254844d0772202408f850f00b9144660a80299836064c28889450e5a23bc2a684f5168a0fbc1ec83f116a62d1c0148b1891df306c28889450e5a25d42a688ef0b520fc41ec8b8509ea30445fc8b3700522f3a477cc1b128a1cb42a68511078223bc601497589ee13c4230896388b62ada4a2c3e30a21249e5da92e317c51cb62888c1b09ea0fbc1ec83f117d62f7c597854100522f12371c5530ba644e491383e08a23306c0c9872d0a222d3c6018be70a9a1b8a288cc1b0326249c3968945254a10e42888b95170a12442d387288a230b1c41f879310b21e3478184390ab6263c2e991910d6e14443388491180e4b8c5de4945928a3e8459e49458872156c27b84f31e462de45b68b55170a027c2a7859908123d2c40249279f422dd460d84390ab63e6459b8b9125b213cc3c688151b06122c604472d8b5210c45c28c111836064c2e8843122e6156c5f3872d168e249c5a0472d807a1cb45fc492780861cb2371c4231f9a4b5a1bdc54d06f61b8c79047f187b212a4222472d87861cb220ccf17074d0e8e1e183a6816f10c420c844d016602dc1d184628d1710cc59c4549807a15248ba43a989ee13d402c83c50751108621084008cf701140ba45b18ba631142d84669a39629fa135c553086216a487b873b08d61144227871d128a26447a2859283d716ac1358a0d0026008c05a89a503d6054a0f4c1af069e07a2333c01f012202343454621803e1154034868a89f308544ba4189810a086441c883b0eda3b640c481fb1c41136e1a0862087d70abc7ad43a38a1e262a177c54b1f8e3b22156c67b02bd08fe11f82ac8567) (q (ReplayFast.packedGroup 6 0x20fc3c68815026a1c9c6c18e03013e135c8c48eae8003264c24a80a31b9a122c05580a31b8a0de41e9886b0a3e478429e804d0ed2125c2ff8dc91a462e3c62a877b08c60434019859d088608b46d48b73058a1afc77e8d851876170c434886f045e029c0e185ef0bda028439387890ece1364000856309e508b613983bb01aa035c0788cda81470f4c055886b0a3e16ac24a83d30916125c3b480ab109e0b7405185b90dc23acc6b58eb7195e39bc72c86bf030638042668a3a8147238c435853d073208b46b98cb71d7e39840868d1480a7014c051891c845b0de411585ff045a353c6478e6d1ce22f6408692d90b3a26243c687930f121af435c881510b215842b18479080220946da90e1240a46ca116c89910e21e5c7a8883f187902ae3c183d3092e1da4245849511c6118c2218379183e16e41cc80ab12e630a46868cc71a222d346698d0925b2262408682c70bfe08ac2ce878d0f2e1af435c90e10f0e20540bc85610ac611e42538829056102ae1bc85b90156373c6e48d2318aa37346e1810d0bfe167404f91791002206c23c849f048e35f4116903e815702ac65b8eb11d7e45e477a911e8157378c2ff83990f1a1e5478188150ece45e40558ca91ace1e044c4888508f63b443148f1f0c8248123c1c497091612546858d6b1d6e371441f88e308c61e3475584432039118e1e9894708c51e063bd82c711c6359a3bdc8e31b85101e30a8177080d1dde87a851f21f91da61e985570ae23e0c2cb80110976436a3b1caf10a151d0e5679007152d1d0616591c68e6708147be4113857a044a396cd730c2a348a2a3c54f0a8e372a36ec9dd05fd1ab66a786bf1ae11a1635687288b8b060c00090bc838b04341bc859f0a96027401d82411e9e3f2c2e288ab0f1a1e543c880e30e223bec09a87530196439c874869b038a070436288910ebe07fc02a81008baf0d848f186b320963f6a1f3c3e70bae10ec1d445d799de122c24a85d704a609647308685085e39646a280390bfe367c1638ddb1cba159c6058e548d0b175c7308d4507ce3e642908e591b3e17fc086883f17a21e340bb8f03102a469c23d8ef709ae1fd22ebc0931cbd101e20384788b57478401480d688e346f42eb41e9864a0aca01ec22103d100de01e8037008630821eec3dd0c0e30d21eecc4b1c4e30ba17dc3df149d08d68f08028820718f4081416f849a05ba0f5c15d0432021423840b5a05e0f7200dd081016a008c2d5826905f6006c354871f046a20ba00dc2fb210202d400d85ab04d2420c50685cf25664bdc2ac868504a609440fe893f03d62b6c4278c1308910bee84080b5003616ac1348a0d06a246841b585d325ee1a142bd82fa8d0b096c5708a30846b16ac11a836f04061b7432385590c7a497c3428d608df3181c69182bf1b991bd637f870919b91bce551888d15491bae7768c1c8c43440403386208da70f8c262846a8d9b1c2459a80cd08c502be05789f48d17281c4fa80af1405145e3c985170e65191601a9296896b469c022919d23a220cc467406d896a1154036462180ca336a303c2bb136917565768a72875301141d445b593e629f452b821d1ad230722a6c54d1e2116b691f8bb711cd150e056906c85af3cf43e790591569099e36b82d704cd14564d2818f00a1099e307920d003a008c00a82cd06a2387c2a185ad046e0da46528bfb04ce145417b8fc504c9145636b864501750b5e322860f0a86125422082370d9a1b4c2d6851505ae00ac23445ad859a0d4487542d78a861254220860f059a312436986cd08b616b4875829905ae0c940118da7083a0e0429484b9135916b624a854307e20fbc22085ad04b5150e1a885428b5b1b4c3668237118e0bdc2d68c888a87183c166902b0e0e0a6a28ac903081a2732288c0fd1db63ea227bcf851e62266c3334003800635e227ac003109113ce0018bba894b000c25244f180063472176c00305d912a60018f4088ef000c3a1447580063c1a211c003162d108600188868833000c8664403800641c2200c00310850f76001878287b7000c3c041ff800607fa1e1c0030e810ebe00187768747000c37c438d8006212a158c003108d09ae001878a84cb1b4c366870a84bf3cc418041db843e079c6b282090cce3e1a0d8c71b04bd05d6033905c823f17242b889908207266464340d39cc2367c1588e0c816f2704813897c815f1c5c4f3821b2166000c329830b02b61c5c10d876d0f8621e4468818720fe19f44f9812504f6187416d835b06b20d34504815f13ee28144f890630d3620f46bc40ab9d623aac8888d66812f1554305853a8053076c459400b955228240428a2c8007000c00583df005201762aa85712289002e0818bf88007040c05b8029012e000c1328bde800700a42468103012e2ff40018b87016e2fd400583a300ba2da204bc0ab012e000c01480af01a62f4c60686b109322de2069c0af07b202ac04b800300ee047c005c3c9006e13dc27984f501a6222c3d187e30fda1f9478188150e9a3bc423b8475001a002c28b8515011610247b8830d1795047e2da825a81a730041358174815f02ac04b800300522e545c683a309322d52055c00300ee255412d40978052047c04b848d17c9025e08f8beb00062e0c2a28bc5005a00a408f83c2805b0aec0c18b7a800702ac08180b7005213cc0168b2b178e) (ReplayFast.packedGroup 6 0x20d441d80bd02be1f3c76c8e2103f207ec07189b7024a0a9415b81e5215a296a26cc1892151133e0678050897f281c5688a8d14562a047c78ff685e72a241798ad0894f18f40d844a38e1e21dc36244858d363d54361446783424152231cbe91f4d101e5628a2b140e2a9c0f58aba83af3e2405681d7113e26821e9c967107d0eee6a7927105760a946c643a78b6a2a02198c46908d6103c22c42c5890a3b72161c2bd0cee47fa158c67706f5047e4f18dfe812f172c00f86d10dae10c431b890308b208141b74019823e006445c875d0e3e007c2ca8591130e011c4ca8096823f00647be820511721c7c00f85950b22011c08f85a51911047e76585a9012d00667be82050eba1c7c00f811f003231fa08fc553003e3544915811f0491036e06d82338aee168206dc0db0466147c29185cb08ca119c267875d0d9e12fa119c23305621d7423442b18466036c883871f0d9e0da44e7820908ca00ac124423381b640ac119871f05620d4436784b306d2231c4bf8d4709920b0c2e4853b0ba230b2161c2e7097219ba158c71f0eba22e426480470c16195423340db84aa093c06d85c90e8d036e2d08233119624fc15886cf01b622e42e5804708c90ac6119871f0e1627543a3426b82d2466a11bc23704d638ec15d8daa84d70adc1608da0846f35146a782b51a4908b6063815e84470bdc4bf41e18b1e27a2038c71f06a201c20edc113202d071e21c8016838b193434b861f0e1e09ac8c741c3885e005a020c0431e4d00fe020803f239902ae10d87170a1620e441292050eda19447ea83c72145028e05186910d1e125c1f28ee30aae16040558d65118a088412c825503b625a475384c5026a0f74159813107120c1c0428a848157028c34784970b0202ac3ae884f026902ae00f80a30d1e125c00b83e50b020d8412c86852352176422e813507ba1334055413594ae29f44f9870114fd028e347849705ba0d3405140ab82be04c4379888f010a0702051c2590d1e125c16c82dd0d221a2400b842f08720f947718395091602ac05187bb03720cc2051c7290d2a131425d84cd04aa1a3c16c8237053e1a44338841f0b022dac199890d09ce007442291a908b24b0c06e815f0146223c28d851902623db40e081351ae617fc6b541c193e2280c7958a04826b057c09a874315ad04d60af813514ce2b0467c8a8915a617843888ade826b2bfc3fd871903821bdc45041319452279c50a8701144d02ae24584971dc609642ab868f05b208dc14f8671002e10e420f923f2352240c2fe80a3983e1cb40518c551b9a37146cf81830a8e2c7a051c6151d82381475b8c19038a3442029c729120d005e00b84c507ca11aa00bc3e508d6155c77183e51e460e5c009846500a6131c00b85970ade2fa42488015070616043ae834d0e4a0cfc1ad88df0d2a12dc24a8f47121205540af80a301562abc5028a29152e031c079c1a109e102ae1b385e10156282450389ff0e22194423a40ab815603565548a2d109a2b62055c5e106ce1c448128c3108e9028e52f8a6b14d229b44f880c70e2a1b1a00bc3e50aae165c2b9856f245212441cb8017002a3c8c24a846b098e1d7439280291a8211246f482b2813f0d9c2f0847480a7165c29483a70896106c10482fc80670b1c3038e60805b228c6f1401187c60ea400840298e160ca44734011892e035c0088f31009a0004369898101aa088c10f86cd244100464358001092a125c06b902b0022148c879804d03c200a410683590cd200f466292131261004606b8011092e06fc435853d0916128c24a90f3000236fc65a8c43005a183474e83c71d7100b676183c71d51004624b81bf10d614f424584a3092a43cc008802d188232f43068c58805b43cc2518ebd21e6125c251848b0022125c435853d094612540198dd31ae600b47324033892e128c0198d270042397a019c1bf10d614f4251860d1ae100a60f089808023371c6b68eb919622cc472d400187a6125400084970ed2004402684a310d6147c29e91e1005200cc11689931d8232d46e58e73058617fc01a823f22ae1e343568815021a101c734403387a60044435851f096e09cc1de402987a60044251848b000200cc25b82471bca1da475c87771962371c24a8ebb092e35b441f878d1dc245f416f894710d6147c1de80f3098a478429188e308a614342878d49220200a43708e5711ba1e9a019c3d308d500461e980330ab60e5c008801700a628d47ba8575095e0b9c6464053813e0f4c019849701d61da42458001092a07b42ad83970026018c0298cd31b52348c0e4815e80a7014c6da82c1058635ca029cc1f0732014c6a78e751ce2043441f91570bfe153c3c6879321c2205442c8d8308f246cc34c92050cea3da4411405380a635cc75f8d11021a32aa029cc1f0732153c051810d00a62e743b28d0d0f26443a051c5ff1ade24946a240538bfe0de40868ed1224a31a40988b03038e2d340bc910f0f1a205430a8d8308f2135c90285931056342402983ae813f0f4c019855b072e03ac3b484970916125475b8dc51d66018c6b582c725b21e543b3809f1cde342c0e480050306396204fc03307a6118c22a8dad131e174c25786d5123100ce245800107a612546878dcb1d823ad42ff84971ae20434019849f136211e2019c10d06f2372c01d822b048e1ddc6f38cb500ae))) (q (q (ReplayFast.packedGroup 6 0x16c561821b02ba06ac0c2424595aa067c56b81d386b6040e95680190205067e56a830902be058c51481eb159e107c3899063106a20dc3e78f3710da04a426d83450d3642bc49c88db20063b4c300862d10aa3c3a094c05b1586418c41c88250e262a5c0948a7f069a07f45458a0506ca0914236805b1586058c514815d14d2038c9228ac909da0e7a094ca9700b62b0c0b18a2920c620dc79b88351e7a20e43b68723043605744ab8953025a171c1a3807d0fee41940c281d3159204a4552830703f2067c01886b3151623b42ca85d9241e281453482770c3a1ab42cf85e286134b0c53f81eb159e40ac56b830182c628a403e849e83d707ac2308aa483d7058c514805b1586117450281eb157106ae0428a0482c7131c0b184cd15a9058e0d58a7f1e0a2b5c11283430da22814567821d183a20d441d87cf1db20c241b786fd02c62a2c0b48c1303fa0c0403b8a9704f61af40804163835629fc5028acf1e0a2b5c02d8ac306121b441a18d4f183a20ec76c8839104a20d410e895712a60d940b18fe109962a941d08a6901c643b41e181010062026a184ca7f06b21b340af41ab959e016c56184cd15aa3e3c3688a05043a42a441c883b0f8621e476c81ab1516304c03b85e483570c246a281ab20990d0e19f8225068629fc1b786ff0df63c1456b8acf00b62b0c5c98f8f0da2281410e801f12ae254c2658aa5215220e441d88251db21b4c32d8a9703fa2a2c3748fe115720e642c88207041a309c19d46d3940a2b3c19f8b9315aa0d0c53f86d102be49d47c280bd00ee1baa1a1c33f044a1b447be8ad7068e0d0c0af803d152d1b460a1814902be29fc368833f068e22e456b46d1844a052453f814302be04945678a0500b61334265848f092e065424c8f8f154a214456490b1152e06842848f7b15ae2abc35391930e3e3df420588eb165223ec659467d9fde38fa02dc05b097a28a202dc4b9140a12dc567805b1f1e086c5528085215220ec76c85e58202038c534405b896e13245678aa500b640ac56b807d258629fa26cd02b15ad072695f8a7e80b712dc02d8ad7159e057c26c84bb15aa15ac41a87cf107221e43e1876d053e1c4c2f28a8b039241fc329830b024a09ec33e861d05b61b3450245e58da23be226ccacf02be016c56b8a7f1af601f456a849f89922a9202dc4bb0da62b5426c8a7f02be3e3c02d41c98616321202dc213093e179454581610eda475c41d8ed903fa158454b8ac9140a016c25c8aa51fe2021408081c91f65058641c81608bcb191c2f2830b0eda1f0c642907f024a09ec1ad82da8da712dc56744d98da612dc26c46d3861a12ec56a44d9940a2b3c25d8f8f09b212e455246d184f60a1c8578a968d9b255c4a98a7f200e0d3454b4691a09a426490f4591833201dc694810101ba083a28cc3470d210af61168aae8567164453a412380a2048a153c2b30a320af415346c78d8e19dc65c81831ae91b1e6b981831979126e24d8ab08d8719bc4f040b5834602d235ec1f921591ab6444903904ed1a46389889b20ed1a363478a4f19aa15bc2b682648d0b240439446758402081c7088f868cc70dfc3ce86828c9b0b344ed440190f21002322cc291bde32d2320c60f0c6118a62268440820b04148a9817721c1185655789fb1536297c4268ab088cf0d0423345c7868e171a2e1c43b0021059e0b38df48a7315045eb428d8a72170a0edc28d03b50bee1338bdc826715c417d40438086191207dc04d01f5026e04d81328c23184445b44fd8b9213f2031c04900c5082e104820a8c17005c75245fd8b963dfa2f9c2711305174614f8a3c8b87148c61645af8d0a2b9439441e983d2213a2d5c96505ee00a215fc36b06ba4afc46288e70536148c91942a7854e0afc68c42f985f2083a28ccd731c5e0a9415942378b0e08da089ccf702bd009601281130a3233622cec22d141228144f889f70b821c442f085f32191164e1168a068b2308b44f94577940e0c244fa45618d4e25222a8c93f1e8d0e5e1e38b308127156c1f1846b098e13141cb8015092a125c00080170126154416c82dd05ce48342e945518eba2a6c2e982e7241a484c5058a8115de28dc4268adc856b0aec15a8d4e8a870afc15e8d2683bb01142a18b5b03ba075a2a3c0e3004d147e12e8fa8804f1c047d48581106a3cf4013825a8a3717843ab875f1e7a219455a85f904861d5228cc2a71995144e2a885ae89e728245168aa915ae2a3c56c4037806e19946268031199d062e38d81f30e1505d60c5817487131324235427984b2483a0f2c71b03e623aa0edcc81199e00e468f40d383b6034a0e0c6870d1a2782057c3f108c9020e0e2878880fb1c4c10d850100fa1fdc26c815f015e070450285810b0e475450388370e461f1449f886d118a0cfc04140af80fa1c4c26c8177015e27d4503871300fa136439187f702be475441c87c3118a12ec4fb924d13fd01f6389829f02ee0c1c03e8389215220ec76c8e2101c6296203ec07d02be1c4c8ea883710da0c340f2821b0a02281c0e087230f8a1604462833f127e020e4fb861d0d361b1203ec71323aa20dc79b88351e7a0c340f2830704360d1c09685c7148222c42848ded0252020c03e81f9033e281c45488ad13e228044fb87230cc61cd4792879f0f52176413c82770496144c7b741e58e2602148548ff11162) (ReplayFast.packedGroup 6 0x11d206dc56f0ada12cc95940c3813a3f9c87740af9262161c24d409381262b840498db70fb60f6400d85a9083e2e1405785d301b6110c06188f481271f6c6db841f08ca006c221844d1e5202bc04980c399de393472e8df31b3e320c8c18659047902be20f80af0fb6113412c8e450186314c72640c39b6e107c72283f107362d5c66640938fb636dc20f8ce908ca11341bf839a80c710f48528d2d06be0a3a010c4a510c9004621c8001800200441f186090916018a000c0170002125c2458d9f1a4637346e280211b9100062458001018603ac04980171d7d03ae00b8eb28187005c72e40938bfe153c00084970c0e1c8452386b70f2621643168671012635bc305818321c1024e2ad83e909221732000c03501d6125c0498001002216042a2848b07220f8c30480fb06ca17fc0618607148e434c8aa40c39a8a33bc061860c872f15145ff88208723398475183971ae50d9607d83651a8a357c1e382c286cb08ac41f83650f1903ee07d8e5905863a6a1b2c379021a008439380591c990d5e16e82d9069a43e2138c75d00ba09c416e884f0b0204d200cc01918c50cae021824085ff103422c42718e460dbc101875d00ba09c42c083ef23520954235832b119a02047cd844f0b5e318409a42658b822032105c1ed0559064e353904a82970b3c5b7407590b63b9a02ec3ef00ea293c2b9801f0d1e124402e85550c3a1c94015845d08c6131c3ae92bf096e0bec1a68d41080e02ac0af84f312de052c0c985df10be49041858a8683272acc4648a6082e303940914133841a1ef473c84d480eb01d424681330d1e126400f8555245212442348459040a083473c92bb0c4d01d602e8469081e10cc2288a4f0d1e126424a801f04b2014403a88f3044a4aea091c5df1e6a3f3a01fc03f1a3d01761f781710d1a0d6434783ef092205c4346846b0a1a293c2b6805d0ade1cec105855504ca12dc263850f04b2064c246857305f60bfc168833f0a5e12542c080d70246083c22c89af19463c941ab86450b3a003c00585c11a1d0d5e1f7868f08d6131c0b0417187de05c21aac5e10e2a17e21a1cf190481072e07b81ca86830854802431f81c62b7a184c21d23aa29244db402d810a00b2180c1b706750af652e8aa3143a27e455480e304363dac784427580d215d2139cb850a6a1b8a077c34701dd09be44787c113dd09162ab83d522b508a60a1821f02ce250404883f283d72a6456c88db15a10796481824883b307646398c7883b30f141e48e2283a719cc2b19010839309cc20b41ad886611620d4c35b0eb9067e0808ed907b506262ef871920b500360068fb4830b193c8b690c71ab1058e62a8ba7192d058630a8a1e82971c444fc8a1d154e2a1452e8a91042a0d940ad86530bc2038c094c1a10d3612a2079d15320ba076432e40e987ae488202dc54b253d003e0a581bf0156016c5618163145205740078a05057a03a456a830d061629fc54581fd152e03cc53440e9829602ac50281631452084c55784c9154a021471f8ed9107613142828ace801f003c0a580ab155e058c514805b158628142618aa5010a29143b78ed91c7d003e0b18a290296084c0558aaf00b62b0c0ae895712a62b3c0c280e915ae418c38987ff107220d441b812b024e1db43e7886d1faa003c56a812906c61a6c49c90af200606841a288a11da643440508868801f084c83188390eda3f5441b8807106a20b443c88250ffe049c09587130ca20e4430f8623214e48149608059078e15940b0847b103e206c00787e90a3a030c1c583fb0851058678f920907f20eaa074c18514fe2b3c0a580ab155e016c56181631452084c0ae895712a61adc2b08ac90346062456a8f8f0ca20d5490f8c2b02c242d441a812b024e1db4412854110163f54902846f0c5e01641e387f310d20fdc26f80e906ad0626567814b02c628a41098a050a0a13240c48aa4830b2b3c0a5805b1586058c514815d025a30aa0a5c15f09b2057c0a58ad5258629fc2628301159d052e0af818502962b3c392816314520c340e4418582be052c567902b15ae016c56186510eba0cfc1ac834f14fe2a5c312869b0945052e26c871702c628a410d805b15860574408883910f236bc53f835902962a2c1858691185614dc1aa414b82c628a40558aaf1022016c5618717107221e46d78a7f104a48141cc8835105a086c0ae81fd257e2a5c37f836302962b241148fd903522ae41fa826f0785052e02d8ac302c628a438b8811107221e46d78a7f257e1bec41290a708da38c2055c0ab033e2b5c0f58acf030a1c5c02d8ac30ca2058c514815d003e0c341858a7f151607f454b8a6906c6052c0af856b034220d445087cf083209d4801414b89a64afc1ac814b035a274a0cfc18502c628a400f80ab061a0c2c53f8a8b06b6252494e89d51efa1a942e58203121102ae0c28163145207ac567805b1586067c0558aa4833f1c5c10d815d216e49f43dc81250c3a11b4281418595aa067c56b8185152e06ae1a88830830b067c56b8ad5030a074c53f418595aa0c240af81eb159e06ac3b68185093d06ae56a830902be0d040b18a29025a06ac372819f15ae07ac567801f0ef21f4c9448467063e2b24545827b0c7a079417f8255134506ae56a830902be058c51481eb159e091453f84c9154a06143b6883923a906160b18a29025a)) (q (ReplayFast.packedGroup 6 0xa61b58028823b174c631811d01561174032843908623de4054411d8156174c22e80650872318c08840b78dae063a055c0ab016e047436b8136823b02ac08e836b016e048408b846915c208cc2d54121823a00942188469016e42ac25c8872823b130c055811d0b162ca208ec0b701562634090846500560d84194811c82430afc08b8120823b02dc2328431015600ac63a8c4909d61b2428784390a1a06540cb811d04b5065e17b89ce832b1194015850d13c2495c385411d95ea1272055c75d016e02ac0c78c7508d2006c56d83ef133224fc08e40ab8eba009423485cb0b920fbc57080ab0a762b6a0c7c64b0ab248cc1c0927e826f46a493f41218a1e40ac63a81de82370f6c72340b7824202dc09b91a9023504de069849905421b5c8d487d6824311a405bcae1098602ac26484b90996034c02f40ab815613241af865513ad02ae26180248153294412d409180ca456412d4065815202448a980b704b200440128065015609e409084b501e60da41b5893f138a175c8f181e68243096405480ab133209e401284bb0e4609d41b78205049102ae05480b7038101960548643015202448a980b704b2019482e8c750aa101960548279004a01940348248815302448d3802509aa02a40c780ab05ba048409b40ab831e0244054825309aa121c8a980b70ab2126431c8c6b05a60a7495985f3016e0044129809109aa121c30e8025083e16e47d680ab09e6057c6ca888f0721063e05b819513ae063a0cac09109aa009496f8121891e04820c7c0910152094c26a848700ee213c65f40a98152094c04884d5090e02dc0088077004a107c2dc80ab0d163eb47d28d95069a0d4c1ff8c6682430194034839f23d502a65918091016e12d4959834d00220d6414f8c7508da096403b80250b7202ac15e815f032e3412048c0b704a604842ac92b318ea133425e809105f60dac7c886c2812302dc09084cd0ab2173c69f829f18ea4acc2368c6b0122023412c8011004a16e410f80a908d2063c0ca8d911a0a02ac0af81978b0e07aa0cac025083e3d320c7c1b3036e13b40c7413d881613da090c195027a0b640cb8335024213742b54197827a065416e834d05b202dc63a81970122023412980250c6215e4136839f8e12092219ac1950022127209ec0b718ea4acc0ca82530022009409e884f054e0dac624818f093a065c04881211de607bc2b584ed0652121c82585a10c2104f609e84cd150104f603b85b4816f094c12c8077004a172c2e4871f016e06540cb84d911723c1445286d71d4e14ec15383a6816f009423482530e3e17242e582590022150405b86cb1dd2025a05bc5410a76135405b857f08fe0e7a05bc49d23d64b7a012c46b07e2174c89c8335004a154c1f040258ba6009436b8733004a0cd46cb87e6804b11ac26485d3205613042358001027a0f042cb85d308d619b41ad84c1027a0cd4259825b06d2250c2ce8025150200041e080b68b3b1bf417b8ea6898316e40af831b001e085c40989f1018e297a259c5b1188a12cc33643358ba611ac37a85a50e12311489c84c10cda40ac951813d05ce0f0412d8e9312860da41ad83d908ae331419a45978126227219ac0d305662a0405b83348b27164c55845919596423c56c458f84920adc2ac920e8aeb3c54124437d8c661b2c1be80968ae7275c0e0c55903810b1665382c488031c3c32884011b5d0ebe6768d4485ff3a8c6dd8d5f110a3a6a15bc39f08520bfa021c36701c60eba020c0410086367c15b8da880870b0415d8e388083348c15a8d44807f0104021803e8adb29f45d88a5681a318848ce401f803e03420a3c01f028d07ce00f81f28267007c099456b803e33920f2c01f03c9156e00f86848317007c0c544a7803e129a2a4c01f0db90df600f837c8363007c0d84545803e384a27ec01f09f910d600f84348a83007c2f541b7803e06da09bc01f026d0f8600f83e08177007c05d453b803e325229bc01f0bf914d600f8c768a5f007c49e451d803e2722282c01f1a81140e00f8f5c89ef007c48844ed803e24d226fc01f1c79136e00f8b2489b3007c70c44c1803e270a254c01f15d5129600f89a68947007c4b5449f803e248224dc01f0c6911ee00f891288df007c355446d803e4b9a233c01f120910a600f8902884f007c479434386861aba0acc2c702b1105e1a78ecd11890efe6cd82c71c950ec67cb92cb07620efa1cdc363073503462f385e9194102a605480d087f70fd480c43b987721304234406185c201847bb43f986e63d8c2a441d983b2386c70b83c718e10fde3cc91d687e73dcc784414186b205021f5c05d04b50fa6264899c810716ec04143db8e6e36820ebc0a920d9012e02581d68603007c022879b06010f5e20c883487ab294c1504353829e0b7416c83530c990c9619285ac83bb077412d421f828613da0b9c48702e6050c10f92a6822304441e9ce9f079238aa01dd1670472193c01d8cfe87773a146498b311aa90eae6c290271bf50e864788f968557060c1f542a187760a846a282c10556362a1cfc01f0a7507ce0f98d8e82b3153c1e940338066351202dc54f00b5004624a801082af055c0ac8734873706840ff439195e6317a1b2c5530b1e1a24461435f8c6e31d2184cdcb19a6109c6d941e383c61d72147c085061108f62ab859681f71ae423a40eb8ad2) (ReplayFast.packedGroup 6 0x45e464941b38bce16da0cec2a303b1065e2638a1e832b146c710418d806201e4397416d8bc2038c1b3821d1ea624b4409870115fe20d4420807900fe3cf47ab88890b3e02740ab80a5814a05b41fe415788460f0c8be81570f3d05b6071816c8317015c065416d8342067435640cb8b3e0274018808b0e561d143a48efb0f12032c13f8fb482a3160c1fc4147903a3d4c37884e2828b161c38a814510ce22049649012828b1d843b98e2103f641a209fc0dd1259030e7d4883710da3cdc41a87cf10821c4c1b18faf215e06840e8869b1e0202fc36286010e62010c1e180e1018504de00984a6826b0974285412180e60ec208fc143031902de16680b6822705dc13740db9f26004a054c3c7101d028659382a681370a7c63040978072026a036c20d00d9024611780a0811f060c4cb40658286151200dc54b1e26145c7e5401989ba0cc2009c0130972004c25d801902be009400780130b7212f4032881314ba16e400c815f004a006a032c00f1546289c5688a03109a299a012c217042a280a00dc00f102648042c38a6a8033006401283591169006600980250156006c38f808f012e004c01280ab00361c7c04785cb012210a40b687050972172426f894300ca0062048c025002602ac00d871f011e12e429b87330491023e1d9845309f901962438ef916ba15f48e7899e80330a547724013804a004c00c801a808f0d341b583690c550066023808f00ca13242658adb067e004c00c819502bd023e1ac928480cb0194023808f0026024409f8151029213543918c631ba2009434984690cc213b42c74091808e004c00c8025168606ca023c013004a15643218499092a31ac023806509aa4a3c5a48d2d00e204dc234404787e2125424c803f002613fc2cc855925660f04635864300ba023c14f8025083e0fac023824d00d619bc21e891906d60db41699275012219040898315174e0e1c3f18efb07563dbc66940478996190c30e80a911b20cfc1ac80470b72036c3e0900f001d036e526801300320652023c013008e2adc2dc87c10bc62af2054c4950932009405484cf1a5a0142054c0132566156491983eb04a2267c1b682f505ee0b340fe82df092a126401f84cb0782017414f8025083e23fc22d88fd24ea024408982ad070e1fb43e6830f04de16e4007874f1a35024620f8c8f1ce236046a78b311b51023e0098c7480e30514028404788b60092009c025008e116c04786cf008e0094009807109aa115c0c54071808e004c03281468027036c012808f0dae250c81583690b9617642e4801900e2004c00a81bd041e055421c843d0a2a135429d85810b72003c0af81310bea223c55f886719f2065c5014071808e036c2f48121077a009404786d72056176405480650b7210e40388b290122090c08f8aa515461c647d881f5043a085c88989ec823f32cc1bf8cbb150219dc09a4071804a10f4218804701b6023c36b894306d201c42e580a90b9214ec2c082550a3a36e408f85348243009402380db011e1b5c4a1902b06d2172c38480a900ca006400e8d4717920a5412d85350b02047e24782a70269036e032808f0d9e1b5401285cb00a60702054c35b011f011c04780250e66172c2e4837d0a763a0c91585710b1a0922047c08f11721352047c02508b6011e02384cb08d1011e01285c90b9602ac04780a901b6011c23440db8c8e02aa054c63f03c214ea047c35b0155006e054811c8033006400d808f09961324023408f8032006c012808f256631d42ac846d091a128a047c08f0153116c055408f8c8e1a9c6438ada80370064012845b01560d6c00c802508b602ac1ac801907de006401284310bf62b841b492b30996006c47b819b03bd006e00c802508b602ac218836b087a10e404783f1006e2b842ac853d00360a7c1e084d7083e0b7c12680a91b32036c7f983870fc63c0c08f90fb1b85047e6c382b11b11036e012841f1b6609043c687931e061f2c1dd831121f6047a054c48f0372136a047d2b308b6168463a80ab08624ac429784a313c2412c0da84c9011e19bc12d824d133e136c24682d88033009405485530032036c2378b29173617242ad848306c9006600c80a980ca0094054907d0242158463a92b303ca1354947843508f605246098e0e83cb1c8c1b7820108f624fc4cc84351c1e123c2744121804a047445c81f309a902a6032802502421b5c2e485cb06b614ec05584d50816120c1628147015207920efc5b9001e057c633888f0bc23ec45698a951582280c54487110d360c7a090c025024216a42d384eb0412169403281c184b6091c1244121823a4acc1b48065004a467c12d8469024213540a48ed483670b640c74195911e16e4007819503660704500908f1411070686588130dde3e7453641b38e2a223c2dc8ac715822b4c5138a03034605748308893032f010c53341958b222b420c7c0ab1a2e0472004c0090e8200a460282f8826f08947c381991f86109a08ec573023a1314631811d0ba64acc055812180ca483c49f84bb04b6091c2ba411d823a02ac2e9845d154a1dd495985b914ba02442f082430bee444c897886503ea283c41e8762823b02ac2e9845d00ca10e463181110156174c22e92b3023a091c048411d98ea047405584530ba6117495984af012223c408b91ab00520ae4007891f13e6248c53e851f14ad)))) (q (q (q (ReplayFast.packedGroup 6 0xd341a88cd5069e012c11284cb08c6132c0eb8f66809701041a68003069e025c6a2804b02bd025e0208351069a34fc08a89d90c3a04ac1a6800306a20d3c19f80bd001e057c04b871101960c3427c8aca825701041a8834d0006025c1868ad8809b0fc425a404b825a025a020c041035e231437d833b022a1bf420b87c50256013405681fd17920a440018d3f009626140f4404d808206bc46286fb0676045429885210a52105c3e2812b044223dc02681dd0296471c7718352809b00f4020c0810e0e04dc020872306de0804101852d009a497c466824f02b648b4292838082b704dc805849a809b0c84020c13700ba013437d836f044a058c020825b07e2469a020c137009a1bec382836f044a0104102821102b5058e09b804d0df60dbc112820504221c1402e906d04b6056c020c0410005056e121875d01ae07f488381ad017a003c04b868b02b6038c3508ab482b729ac53081cf14b104de427813585ba000a026c75d01da04ac02e8301009a045409a825b1a7e1bf41118338809b03b418080d7083e02f419d8201040e06dc33a836f1c22013438686fd0082000c924815f012e1a2c7d681631b2a060c4f2413581da045412d85291a7e4924128412b8002004c32b412783fa000a065ca0114121dc45034097817a003c4f38043142a287c0658a27012e000438a8a2d03c6057c093833f069a000c31284f903e62892093ca1501961d7451340cb93ce140410e90ff00263b6432b883b1e1228b202ac3c90a21010e007804300aa107c0658389147d032e09380ca812f025c513405580aa049e02185c1144e000451640558e2a279c02a80430196284c5d68a328197279c02a822d083e035c00085d31a1d030e2698002814b0cfc3ae40558086289c02a8097898a28aa02ac043144e1d7402a805f86b2000a02ac043144e00045168625067e010c5138001145a1704388834f142a286c24284728087279c46988d70086087438c8a150bc23854516835d086e289439e81351435010e4f3815f243a2852001c0030986000c0dc84c7000500e601c81271bd900e67d488371e6e0874061812b10fd000e0078003142e29f401c8a8100be29bc185922502b627cc02a80791f52210410e891f1246295c2b680970085017e0078a7d13e6000c01c805f1f5220d479e84872086295a02ac00f14fa27cc1ff8a56807329f44f9800f043a247c491871900aa04dc01c833f162604d452b4039826e2a0c159866900aa057c3388003142e29f44f9800f1f5220dc79b88350f9e087448f8923014a29ec0658a71215e21fc08581d10072030a065c9f3001e29f47df85fb04e629da052c5c10b7616fc7d4883710da3cdc41a882d10164a245cc869925023c7c01c8127017e3d948d985ff10d23c0c40a87890e4e101423c83a5175101564f981bf014a295a001c4cd000629ec54082b302ee29f44f9800f1f5220ec43088350f9e3cf448f892314ae15b42f083ff1eae22241aa91bb017a159c02b85851f6e08b40654003950229f44f9800f1f5220ec430891f1246000c0af8a5723760152159ca7d13e6003c7d4883b10c21c648678a56845f17042dd82ad0e321e1c3c2874d100608bc83c907501be1012117cfa910763b6441a880b043a03148a58b9f175245347854003a0562a0c34c8a8114fa27cc0078fa9107a1c6425e8a790ca2000c52b40a5801e178453e821d1f522ec41ff8835107620747d888610a7e003c2f08f3d1112015c7ab859f045e1f3c01882b30e4629f438c815f12462a0c2398c17014a2e8c20c833f0dd90ace081835d02bd0ab62c185dd11190a6e1f88253090e1352139c3f5031107fe34d81a106c609cc17482e503fe48e2139c69b06c60e340e087d905c642ba052c88900ae027401880a4841b107c23541c1842a04a20dcc4c5089102d654f8a5d13f22a8450e815d06ce038c10c80b4833b24fc48640ab95ca1b6a015c19d0d050006261802b000202ac36b875c8157000402e863d098e1d741338161098e00048158647093212dc24a80d70c7a225c22280ab038206a606b84e10b0e003a055c0d71502164c0dc8aa6800340ac38e84c70056000428784c5098623ac23286d90d461aa435286e102c20d6c22480ab08a2106c6628a2f054d02ae22480d7041a225a000c1a90156131c015902b04e612dc262845f05ce250c000844904b6330457a829b054d0006000827301ae094c12382ad19660702156c0d70566272c53941e9854e0a7c0f4914680c334dc0308d5281132ad44448088853b15c411a80ed21b902a62ff80a883c7078c01e41cb8efa06840e5839a834711042058468831718a4235415783162ad202ac719231620ec4308ed9106a1f3c79e8841034608741b385e1243a038c0218ab51eae43fc1ff90cf103a01542b3809d018a14fc0ab80ca852b0174153427f87f61daa13cc6fd08cd09d611585650a7e447c43e85bd0f1909be35f8e7084db038c10c847684bb08b45044249801e2ab452f89fb126e05b450f423381f2411210bc0e301be3d62106c4970df236f2104c6070a86374a0fdc49903d907d67248da315ee409a059c0b301e907ce21985fa83d7391c6d08e630faa33c2097c29f02ee353c6d484951cce04bc2468e6e83cf39140f2cc83092e0f9a0f0c2c71a89077e2618012838305842ea8092837333ac3ce89c6836b) (ReplayFast.packedGroup 6 0x285448d891714b60d1401c40e192ee25e48038ae681bf0d340fe8a6b00ab03cc50a4007800e003c535821d068e0fcc377928d14ba1a5c84e85bf1af6297c48d8917045e062422d8a60800f003c38981a720ee001c07080df018e41e44f28519043a3c2441b8807107220942e0826521960e44216842b00aa1bbc2ed894d0fc61fb41bd87ef1e0620543a6861f10c61024045920523be2d42099d2c30005047e10e821b13cd04762638a148177024c6cc401787ca005a051c54f04821e543a9878d1df60d0c45790e7046643a200bc0170146124412284970aae09640e1846905fa122c099401780ba125c09b80a30196005c5f48c490002170c24b85570a1a112c5258906802f0004051823d0ade017424b81371652155c914849117d2032c2e182550386005c286890706521ad46bb811d072a02ea08ec0cb06660d5c27340a380ba071c0d880a281e70bac52c40e5901a09bc6e040d38026000408e402b80560dfa004c0f301ca002408f81430006125c24c84c70272068c0098f9b08d2103c22889a5037a034c19382b881e703940dd800881cb132c004c009092e020426484c3093205c400984ef07e20f04001809b01ca107c7cd845b07ea03cc513830d15a103ce0078167001e0c344af895b140e05b453540e5800637a416f8013001e02b4714830d0c8a13845038a6b15a21a7c7d485e11d9d026e26184c90972020424b81250126026c22d80ad15622aac85c8aac8137004c040800f024a026c5138a0315822ab455b815d04323e6c2ef80e504fe061a04dc081024a3e3c04d83f51f3602b41828aaa8137003c04d830502cd026e00789ff03122aca004c00902e212640018723127e1a4c32f809b0e82034a04dc00909321c8c0b8893f241e026c0014009801203cc61c81f918a225b409840f38012125c0098081031500263ae80f300021264113808102e2096c0048497031d0026965845508a60024528418f800632cc2ea90d70126081a0b8c497040602040c783ef098a017412c8581000608245768de91cd605c422e80ad02c20c343228085140d05c60078371080e0fd438a830d13ce05c451042098002320c049800b02c211741048cf51b4a399463e8e4a8413000c31284b7080d081e7298a388407000c1018271040e0fbc5f4420784e201742e882059cd6189a101c49701020fbc1b4805d0026000c234846b0882113c228800901a507e60078003187231446f484bf028a1a2a004c36b0c2600220ccc93b0491059e510818913cd05961ec818a80e3168c521889680a301440a48070816b003c56c8ad3141222f4536407180a20f043ae8469044a1ef40cc836f0dfe1d741e080b508b211ac00c842f086601c421340b5844a059c1e084bd1e350146112836f0dfe0f043ae88b903f2066495e81650e7201448f0852b19aa0a6405a40518f7a0f0422c846b003210bc2198051084d07e624c81f38572000a0d2c1a5026d00ce303803283df004c0c541a38026068a0d3c21d0cf9069695a80ce82f303dc1e18179020e149a0c6c1f9034a069c57f818d125900e60d087110a1200e20f4c2150426279a0f1c35b0005077624b80ca83af0d3400141d1933216dc25241cf8c86000a05ac2a9016906e624a8497026d06de16a8ec7000506ce0a780028317062c23441afa556000a0d6c95d000506761048da303c239920c7c001031d058e168875c82b70d34698414b892a032a095ce7b192e2544747411999ae341c6b191fe822b132c23540cf85a60a8400140cd819e033463640cb85b20a9c00140b585b6000a00ac3590029028600980010ba501965d38e4880471c8c907819c802b025c02e804d067e40ac1108003005202f4050827b088e43ac652811901ba00542628723099a132446682430f8e007c1c08695001e008c5138aa314ce280c54a8e2105ae1d5a011c00f15fe279c504807d13f100560508221012e01340148447194a0204283801d002a116c58440158442025c02680290142111c04085072056335465290eb0c3a02f411a8b5d002a1c9422e87c6802b037401180150902019403b80b5154627e43758aa6816b003c05a80cb15fe299c4648ac08197003c4ff88c913e102d65688a0715e241d2056c043143d02860018081014101ae03582508143028415282bb1b25028669d82a31a45025e00185c3010200a457182a6809b088404080290006406c1ea404b87e2075a014c041069e0d343838097246a00a4391800301da01340258207065e0c9c20a897f052a096a025c041069a0d3c383802906a2000c04b92350142013405680b50b2a012a05ac723127e26649078965067902b602e80410b860d3c1a68707012e48d40148003067e02f41f580ad0d660ca426484bb07d2198c05a815e815b010402e836907d60d3c1a8834d000600a43838097246a0284076833d07020a4c00f88188143239405680a1249e0e0204bc4cd005302040148041069a000c1a780ed01ae025c1538329064e116c570836906d625fc17a8818812f00a4025c041069a000c1538329069e0d4405085c3023a1c1c06b843303e612747a48619091212ac0f78469095a0c0c12781b308e209542af402980820d3c0768707069a012c19382fb24be155404b825b05ea0bdc1b480291032115c107409780820d3c1a6804b009a1c1c92f82250996075c95e404b8082)) (q (ReplayFast.packedGroup 6 0xfc4235804987e200640c8825900aa3e8414f803b0f261f2c3c68ee10092117420f8077029e46a45d3815f03ce2574033405580324174024850f119e11740ba91a722a6094c12c841f053e01dc0a791a91c8612dc5d381e712ba1d7400380b1037a0b2c02a800f080e25bc18580af1509012600c8191002601242178f9a80930064022c469002641740c8817504b2110420680131c8612642a084a9076900661f88019098e006402280e521ea148c29e80490aba01dc1c181e500020a7c8a9825312ba1c9495f8f47000e0b7c243800f02be08ec3c687931dc21f2c1888061015e038c4fc40e5803201142639153234e47b4072845d085e089c3ae8725119e12541a5877f24760a32072d1ed234e454c5e48703085e089c3ae88cf091613941a540af8bc2161c1e79012808b00642638045015a006400084c50eba0d6400380af018b0584007815f09e617842e0902513f227d42f88a06815f006412c8045098a094c00085d31a6a0a7c0e481db04821e4c3e587950fd61e343f78161234e072400085d3001e225c59c846508860b7c3ae835903b600042e98d35053e138404980af062206a41c59180811b086406240478e2a178494940458032131c00c875d04b2011400c845d053e107c023835912ba06140af878d0f263b843e58067800e322c20f80010e6e12dc203806105be0c2c4b74061801e1c542f08367061e018455489f9153e2a44328815d038101862f087df22761eb2023c07701d10116262801988d6006424a82590032011402484cd05ba0d3425e83590026016c003808d1e0a05dc03b81e5053e08ac007815f047600943c987cb061e0b7c1ab8469027a011c17f837500c22aa44fc803115450186189847d061e194c003800f0bc20d9c00980b50b0e039407d8ebc808b12548f691a722a60b74065836900c2233c033834a8033006402280f3043e012a079c359009503960078711004a0c4c187928d0ca6108454a4019808a0a7c12c80e5002634d40ed82410f2a1fac20f8959003208a40af8cf7025d006612982cd0031039602280e5019503a65d381e6808b454c8d380e9008a41b425a8029257e09e40d240e9822a03cc129825901d1045607982dd096a001c0098259053e076c11f87950fd6107c03b89590536079c082c68b1b2a0ffc00740f38c8609648a982dd019601861a6802280330a7c12c81850f1a3b840098d3508d201dc8fb8639174e10a40b281e7003215ac0828d5900c234aa074c469002646d42bf8165088247dc31c8451056d03960d184bd163503161b380e3033d019e8f6806701d213541c984130a8102fe39b81e6811719cc20c4043a41e074201cc647000500be01783c1000e132c4f38043001e132451388d311ae28ac2f090cb00722ec2018c08b068a00c2045c71901c60d9c831803107fe41d441a81a1018a02fc0bc8dec8063178407190cb07fe2ec47d485bb006220d479e8ab504ee015c7b791d3011502961128009257900e607185e11f5220741ff88350a7e160c79e87cf02ae3d5a017c02f09a2010a017c46109a2287a003c02f0986001a017c007023a00bc00384c514d500be003802f0072003c4f8814514b900e618681ac800f001c017835114da00e42668a15005e001c1a6800300720454533400781ca299c05280f3142a000c08a800681e70394079812514ce029400384c90e26297450a828f13e103ce53380a50642001a072ca67014a2e4c00340a5805e00e40d58a6c80730394533402f807228542668039142a029401784c714cd00be01780f2814b00040098a67094e039201cc03914da02940008a66814b039428080130072129c5364039814a00e453380072586000c08ac07d0992297201cc15f14b602940078a67068a246c48b803913e1029600784c514d602942e08a5f13e2118422e8a5d14c212dc1e68a62814b296c05284c314ba1c442c385f510ba21b486440f3800e2ba2072c02f14d501fe001812d061a0382017c00714da01fc017800280ff0a7c03f830d2056057c09680e18012351203fc07f01bf40ac0af407f853e2854460807f14b6299445384bd14c501fe38f81bf0a02004c475811503260024265848d092a1e840d1906d1f0d015628284110a9100be28080132555001e4f88a6b000e00bc0078055028600f452d8a5903ee01e60a0800280ab050c0b48c1300ee04fc333402f843a003c01780030c4a285418682f11786298c25c8a5c805f001c50a800f043a1c4c280801323ae20ec43080df1786051c1fb858500f201fc52e802f212a0f8c1ec8e49227a3942017c0df06b201540fe8a5b0d360d8c110836f0dfa2f2448b891b043a003c1fb807f028e160c2c291d7106a1f3c14f81bf0b8216ec01785ed0106297c0c686bf24fa1e34531823b1df209ec1448323019a098466640df801e475c41a83590e26037c07086bf00aa37040fe85ed0ce6106452d40e1a3ae20ec430883710da1c4c2fa85f70cee1bbc36040df801e475c41d8861106e21b4389802f0bea17dc33b92c4805f003c8eb88350f9e08841ac836f0dfa06fc2e0891b122e01540fe8a5b031a42b413d814f04bd001e0af80070006037c535800f12363ea41568835106e1f3c436802f14b60d34265800f14ba161c028825901c900be389869b068a00bc78088db215e1b1457d87aa81bf001c00180df01c2) (ReplayFast.packedGroup 6 0xa7c0c287950e9612340fd8649019a140c71885b7021e11ac22683c116ae006a020cd5901263262014c05d03e5008e020800900460954020804b0f4a0014138875d01462b840098007253a004c00a800f0d1613cc2a38d950b65008e002875d002a096c0af8025001e090c0258041024a001c051802900461a2c2a382f2804700143ae804100961e940098081022e008c4cc872306de0804264833b017219fa025c04b000a018a036cf7d0c0a49aa031c2710eba028c102404b8082012c16780088097128400a825b049e0b7c0208007000a002414f8fe304761e543c987eb0f961d740408013001e157c036804b00c501b638f890a80c70054738806306220e3c4d585870cee1f5473b4063991e39c44458e328083001409b805d00de1d740af800f053e06143c987dd00da0054003827b014600a402080630d6e18f41a4868b0342151c544826d15a1028e0078007002a05dc5c9802f00a202664fc854715450106002806f0eba0a7c0148063009601040078137002a190c345820b0a8e3652037c01500060ad46418d45058238cc73883c91afd01b61438005026e01743ae8015182604dc003829f0052018c323804a80c700546478e710f462fda025c00f002a46342a38d1a8053003c00a802793ce151c513401b9aae04ac7224005800a0b2c0044005800a006c5ab4005800a0b3400d802700960da41b58029088e1f1c22d9160809702f4166860f154a27e41b4836b0052111c66287c722c2037422e8aff1545009e002805d016e34d4166860f1892005401f802709963b241f5878d1df60da41b5806f0c2e0c9401782f5066e083c025845b08be1144566819880971f1c05980f5062a3a1c04c8262804f001405b801b154a0b341338aa90e2200543078c4907d6090c1b4836b00de27e4003861701c644bc17a80271262083c551845d0166110200dc00500ba0b343078c4900060f0400d804b0a66091c2be84b1095e01b41b4820e809700541f5401b802a0752002c00500c6006c5ab800516be005401f80a3000609043c68ee11e06012c12a83ef06d20dac014835921c6035c076870711f2107c054864d093a39ec16f828b090e122489d84d71baa43ec6ee404b96be005401f80a304821e543a58003000a006c05e827b04b6090c007804b06d600a41ac835b000e035c076815f0bc202242bd87b30f5e20f43af87d1012e00bc230845b0226322c3b180ff1405025e54890af1551006e00d8005012e0a7c1ac915d174d006e00d8255002a2d7c051832b0f1a3b8477d8005001e006c2c08003078209ec025834d06d20d641ad836b21c6035c076815f000e178447c80a90c9a0b7c609800b1dce39ec42d913b0f9e42bc6a540a9853a15c43f08bf31cd612bc0368ed68037006c1e08f9f0031006e00a825a800b006c002805587822d5a00dc00503be00141f78b5f002a00fc0518241000a0f04047801b07b201545af82410f1e3bc43ca874b0f1a1fbc7248e4b19d23904931842506ea09d40548f1c8037006c051c60703c2357200dc005002a00fc0478b5f1d921e3c778879310b21e341e0822b07b201547248e4b19d2390408d801b072e0dd44f585650c3e238202ac79310b21e543a580551ab2024e21f8e7c811f0f0400a8c83193a326416183d919210016002829f0c0e034c6a2819d058e02bc1df401f8c8a2e9a002c01f010e0014813801f0176021e009800118c5001600a803f16be09043ca87eb014602ec0028959137a1194226866a800b02ec0518015007e2d7c12087930f961e543f587670f1a3bec4ac80930c8a225c1e28183011e459423291af010e00140848107089a085406384031d42085c67040bb9aae012c74880a3002a00fc5af82410f261f2c3ca87670f1a3bec23580bb0126225c0c19165235e023c04380050212041c10a80c70806085c66f40bb9c8a060c0cb40a3802a00fc5af82410f2a1fac13d841f088245944ac841f002a00fc5af82410f261f2c3ca87530f1a3bec19f804b1d22028c67e8dfb068637dc4578f4f21ce43a410b871101f217847d6818303fe0c3a051c015007e35cc66180a31a5d01a68978006803f007c813801f002a00ec3ca874b094201a474b8c991c8e356485e8183087e015c4428e7d1bbe14cc7454069803e00ec05d879310b2012c02acb311ae60ebc1cb404b802a325a00fc019002a1274299825a8033044400ac3f10032000c03b801f032200540f28b770c0d005600f819104a60064069800300ee096400a82b5019e04dc6a281e70c1e0b04738867b1c6e13ec71a825700d215e41dc845504d6497c3338706802b007c03b83a90096107c00a80be803f0064004801f0032000c03b81e5092a181a00fc01901a6000c00f82b51a8a0b045df8054803f007c263820d00ee02fc00c800305761cdc6ab401f8032007c062825904a6469c8a980d3000603642ea82bb1bd2121c14d848d0002335469f90fd0f3a111c85880e502c2106c4de40e58882117420e40d980ee079c00c80d31b621cda062c01901a6000c03b8607033a35140f382c7015f31f467a401f899a1314106825904a6007c0cc405580ee02fa024c16b137d007e20f801901a6000c03b91a9098a1cdc00f818b0882079c06c840d0936181a00cc01902920fc402a80010092006482e84c50eba0b2c1ac816f015b001c06280ac80ab))) (q (q (ReplayFast.packedGroup 6 0x9043c687b7091e01847f98e1d1d1a47641414061800a005412d83c114a1014e70e82311d190086025801b006a008c14f80050042017412a8b5f04821e343ca8ee10fd6016c029911c80b7392470e8e7f0d3a3782029c03500460a7c5af82410f2a1fac3c68ee1000a006c00a8b8115ee3b040f882e12276153473f4021803600d4011829f002a08ac69a89a904823fcc3c687950f1e39245f68d011cfe3a543f7874b1de2016478e89eb225a460c8ff83ad01f203dc0e9817d0bbe008452a404f883e01bc000846a8037014c0278005003601740db825500460d6c570806e80af107c6eb873a80a70f040278005003601740db85810046001c1ac835b001e057c2f085c1111a002c2638ad2809f003400d804b009e008c002805d036e0d6c1a6836b000e020419f825500ae0fbc029404f80460a7c006804b0036160402e8007000a06dc1e0836b069a014c0278399001e17845d38005036e020419f803500460a7c94a87950ea633f41e5804300b63f043fc4053865a48fc134852100a5013e011801b00ba003400382550b02012c14f8ba7000a06dc040833f006a008c14f92950f1a3b8467e805b1baa37c46fc869d1bd5006e00d800d000a00b624c81b68037003c00d85c1001a020401182d1005a0d641ad825d00e9006e006808100460b4419f801504b6003c121804b006a0a7c94a87950e96001c1a6835906b634c40af802d00c23fcc00d80670f6617bc41e918b009e0f6403184c30635018e025824300c5013e0038243000a24c45288062805b003400a825b00460d3469880810096013c01640898b361aec177407580de012c01a8023053e4a543c78ef107b2409c6818ce919fe14e467d406f92562a92033c05b1bf9018e2208e7b07ea0e1442b406184aa008c14f8ff3006a4a543c78ef1000a227467f8d030a721d4467d405780460a7c7f98367006a4a543c987cb0f1a1edc7708005002a096c2c08cfd00b637fc6f58df11baa2b84300805705c22a94554828104960fb42f0869b01d5016e01a8023053e4a543ca875300860d9c3c888530f1a3b8477d854b21ce43a47878343115e1a6c0d085e11dce1c4407c885b08ea3cf43e78ab5215a0bb42b4906a805b001c1e0804b006a008c14f92950f22214c3ca87530a96001400a825b048629441bf88bf1396138404e80431e1e00b43d687c8809f0f0400280150b02096c52881108097125c0064049801e001c2f080e306b622243d68f3d00ea2b62019c35901ad0036011829f002a001406583eb00ba0034019804b204e0e0c00a83c123de0f2402489a8809700140658023053e0034019805d0f4635d2024c5330d623ae2019c005001a00cc70e8d5b05563922006c00d00460a7c0249026801b005400280cb006a008c14f83eb04721e543a58243019e0034025800f0b82001c00d835906b61ecc0af8a090ebe031c1a0404b801a107c1e0800f0b8211ac00084c7001500362a58015000a032c02e803500460a7c1f582390f2a1d2c3b38243019e00cc024800d001e0d340038d3106ce178400d87b10f6a17142a58023053e08e43c687b7000a391c7048df10bde042c1a18285071a158c3018b8909ea2d9a006c03300920014065805d006a008c14f8d451ab2074c00785ef0bda2d8c0028d370a9600d4011829f002a032c1f582390f2a1d2c3c687b71df6090c067834d000e34c400d8d2f0f620d0c1d1831d001a0a12024c03500460a7c00a800501960fac11c803300920f042a5805d0f261f2c30e800f000e29441bf81830f920c3c329804680930f0400a8005019601741f58a51137100ce002814a8057001400a8c7b195a469463740238006008c0048048804700542c0825b0046000c2c0802b000a0024025804f00b6018418688750ea200ca030c04b000a2d5c704405b809e012c002802f14222944019402380060014004802280930014153805d009100ae002801507822944015404f8096001400a8c83057630ca025c2a3055e3512019c0051a720aec7054023892a0a9a002c0230b860012011c023092a0012011c02303e6008c0018005002e00541b4836b04b6185c01980a5049a0bd4027811702a6227c24f8b1501e21f1a011c005004606e2021c0e301ce0322011c0050022001400b801504b60a7c16682cb00460d341ac835b1a62001c0028017002a057c6a285c3183e016c11d878d07c6398400281e5002e005412d827b091639641bc8159021a37cc04880608047001400b801504b60b34165829f00960da41b5834d06b20d6c69883e3000e001400b801504b6057c011805b04761e4c3e5878d1dc2010c26280ad08ba019a021c017002a003c235842f19e6010c6ca85470d15012e1658005053e0b34143835906b60f8c0028017002a096c02d823b0f261f2c16f830f02be0c443638c13127e0bd43c68ee1009501860078243156a1eb43d787d1012d012e16f8311000e003c1c1804b096e01840718c8b141211742e081608097005400780070bc20e0c61283990fbe0262011c7bd1daa14ac318401b8bc20222002c01b0046001400a8ba30f8a088481586fb009607cc1f591a30f4a34fc17a907b11b9012e09b805d00dd006e011814f0046088401e8005026e017400d813b0349006e011800517461bfc37d8221007a1d7400a813707d60a2417a80b1002a04dc1f5824d0026) (ReplayFast.packedGroup 6 0x2b4a015c0270226057c0358049001e004c0c1817d00ae00142f783d9005a016401585471e861704504402b801e17841b38a0315a62b446ca80e30ce6049c0948a948043009c011806b0092096c00785e10026320c015804b020a17bc0bd818107c60b7c093803f00aa0084815822100be033c64782f50162018401c8f530a8e20d450389f70116282201cca03152a0c64046402199060ac401d818102f6003c009802b0bde14fc2f0838b0fda1f34188867300ea151c4fb80210072282203aca0319f20232011c0650082060c011406b801e3a042c38547140d012604c800e808b003c03b829b07e20414345806501c624b47408aa2803b011412d801d0932012201bc037008201543228ce280931c8c009893f13a21a4c883806b0cbe1324024401d839e0072013c027001d0076391857b003a01d2022c3f1013a125c022409d87e2454c0e780758e4624fc349865f00e9025e042896c808b011423540959c2a05b2049c06700a634d40a88064809311ac2348cf3056d000e024800280530a7c014407f853e01fa048c29f01a5002614f8008811f0a7c0704045808a000a044c0ab0005013614f804c810f0a7c19240759e8e000a039cfa3000501c695f800280df3c140014005800a347a034c0051b39019e0028d9a80cb00146d04063800a367a030c005188d016e00282c880af00146934055800a3132029c0051b45012e0028c2e808700146c54041800a315a01dc00518b500d60028da480670014627402d800a3482015c00518b1008e0028d24803f00146e5401b800a0c2200cc00518ae19dc62d4015800a3152008c0051a4500366e48005800a004c00085d3000a10f40084005802200140068081019d003600680110066008a006c01b0032008c14f8015083e0f047f9800d192d006600a8005003e0fac5288015003e008c14f801b00ba34d411d87950fd61e3477d841f002200340028019019e323c219802b1f023e22015c005002a00ac016911d18e2393c18b8c64805b001400a81d9117e2df464f4019802a007c011829f0036017469a823b0f2a1fac3c68f031df6107c00880bd001a0b4400c800f06b610cc016911d13f22aa464d8c65192603f410b87110a3621ea016c377002a00fc0068023053e001411581d9117e26e464f810b174e445c0538735073a324200fc011000a0204065401b8876004600a8011002e1994011829f003e08e43ca87eb0f1a3b84009800104aa174c63183df083e0f0488e801a803f005400880170cca008c14f825500ba2d7c120878d1dc2007c01683df003500b602a801f800a004402e81b704aa008c00f8d4d005a11ac00084c706b21314056402d8022007c2b8802d08ba0eda016c01f0022005c0f7401f8022017400b8255002a1994011829f16be09043c68ee10036003400f401b802a0034641800518ba31c434e8c9080230044050801504b6004400980010b72090c22e800f000e322c26291130e221c5456c4011802a096c0068023053e0014008802d00761e343ca8f030fd6006c1e083a1002a110c2268681223a326c0da8c22805b00441e8801b80220054016825a8033005412d815b004500460068015003600d400c80410c8a0054011829f0cca00347f980111536058c0474041803200d400d8015001a008c1e0864508d605242628160803300d400a825b00460a7c00d803b0f2a1d4c3328243001a320c20f800f00323fcc64d8b2d1846324464c82c303a617b42f78007193a010c1688ab5191e1ec404483a28033006c00c40358036005400680350222010432284c31535010600a801b006a00343228011802a003c556801113f500d600a825b0036090c01a846108ba11041fa8111012900d600d841f000a033c00a825b00460a7c01d878f1de21e543a58d35001a320c01a83c108b63fcc0208c9b184632442c485ef000e322c1a68359005e34c428d83370226040445740358036107c00280cf002a008c14f803b0f2a1d2c332800d1906003c1ad81111fe62aa40208aa313f2326c2f681d3043a0d34548871100430f5c285401b892a00140ee40118a8e001a006c00d0022095457080868023005412d800d0026028400d800d00220f4c00a825b0486004c00080db154a2aa438885b900d227e200dc45d024100360258021001a006c01a808100ad00d600a825b00360f64016c00514a1006e030804b003600d4011829f000a00b412a805d16be09043c68ee116ae016a016c00d0042107c00280531a6600b2029c04b004213840108023053e003400d804b006a34d4120878d00c6014c03380610c3a01943c78ef10fde3a842898971224e0a5c8c1406780460a7c006801b0042012c01a8d3504821e34031805300c21874032878f1de21e543a587ef002a344c68381190a2625c489691830cf23cea029c035000a3a546808e7f00b23c74060849300a501960258d350036003409281eb029a3942031c03500460a7c0258d3504821e3c77880610036018c8138e951d3214e473f406380460a7c0258015003607d2030c00d00960084030808100ae012c00d80150c35018600a825b010201c2010c00d0102012c0108255006a008c14f805d16be09043c687b700360034002848f00c22e9c70e8e991bc21b9c746406180460a7c03240218042012c00d800d006a008c14f8005002a096c69a80730afa)) (q (ReplayFast.packedGroup 6 0x131c4f38007061a3e52004c0050986001c00284c70042038c00284c5001e000c0048a2b143a18943d68f951192090c6f4848714450026071800f0bc20d9c0018009000a002c047812d02be00f40068915152212dc34d8401153d00360018009011e04b40af803d04320244002875d098a2a9c04280191906079c0b080d11b61002e071800f0bc200142628003061a2bb46f48e210eae1d7c79e8865111211cc1218161090e11742034005800e002c501800f00060014503800d141240ac0af802500fe073401789f8801b002c0028a070006002400780070bc20d9c006802f00fe057c01e89f709721a6c20089fe801b000c0058005140e18940038a03001e27e403e81cd1f2a23244f380250aee27fc0b9815e800b002c0098005094e2822002c4c90006002c50189f900fa0012005c00d0016001c017800f0022000c0118ad115a601fc06f400d8992002e008800d002a002c45c8016802b002c1b4800d000e003c00880030012008c00a4017816a2aa200ac0e3001e17841b38ad115a62a8c809902b06a2219442d815f19f21d7c01283c30e7e05547f2400b801a001c0718011001e000c00e8fa9125a3e3c41d800b10c240ac00f815f154e01fc50e400d800e038c008800f001a040c5c98ad3001624b2006c0070022003c0118ad30c7a13340064011802200540178003001203bc0af804d03d900560018009000e0054008800f004600a456882371545005600380110f8a057c5c9800f0006002401180ef144d004600a86b7000e00bc10c83c10022003c388800307e2008c5688625061a00d402e84950059005600380e30022003c001802315a22a8c31287ad1192011c1218ac10ca630da008c4c9099a003c00385e100222a8c4978933143a047c04a4011801a1a1c30e800701c60dac19f800f0e22000c00a8077234e24b45138e2100221eec3ad8759069e1efc79b815f0b8e04b4563890f00b500465139153000600442238a89152a0c1c13e8042802b038c0078195004d00461299153088e46da006c0030012001c1b582a7010e11ac234800d0b0209640988049010a0f72006c013241e26643498cf317661502001c003098e000c3ae805f035a0034261805d002e16040af80070eba0cfc262800118c600845af8015005600440b080d7003500ae007871113ce28ac46b8a1d1436038c8dd807b0f5a1a6c0d0885b013e1f3c3764011802a0004631858102be001c0088081024a003c010871103d21d7419f84c5096e11747cd80631916101c1fa817d06aa048c43289fd03962a4a008c0630306004200ac2590029006600780210e22178426284b708ba101c6ec884d0eae2a4491b8a9e801b000c26180630032096c121800f0006001c01087110eba017c0af81ad098a00340158014801b003c262800c805707a400785e101c622243d98f3d10b6007c50e8a9102fa0e6a00fc00f012e3cb200cc063003e0284001875d00ee001c010805f035a006200fc003000e008400f80628043003c262800101aa282200fc0030eba01dc02f800f000e06b4262801902c2170400f4019801e131400c800d940e27e42c3800c8033057c25b800f0e2207a42f084c508ba00342038dd90b0e19cc3ab84191521001626689e68007004c001805d04aa00140f1871f00da25ec0444005800e003c2f0800304b216040028a03004200ac4f3802f13f21fec00c80508057003c50185e10b022afa010c00f0b0204cc0af80250ff50016003800f0bc2000c02e8013002e2d7c12c858101c620744a78ad30e2200ac5688005005e289c02480510f5a404c19f805f03ae216c0af8cf9152a1f3c20c802100f61bb2002c00f0006160400385e1103a2b4c015825502ee0fbc002402b801e1c440018581000e178440e894f01c60174009801716be09642ca82710266012419f81d702be17e428d8a9519f2009442d873f1e7a1f3c20c807b0dda2222011c0e3125a01dc2a3401d801e2a8c513884d15a1006602f802502bd001600785e109aa121c3458005144e2874515811f251900160078219000a2a8c49789331026013c0b640058432021400e40038032001c0028177005e01bc00785e10046096c024824300d602d40288ee700be000c432815f140620f40128f52804705dc0378077004201e40af4021801e00bc012801d154624bc4fc893300622aa200ec00f0bc20074501928d140d007600785e101c624b431d8ad080331334002c01d000e011400281b30032096c1218027001e1784089802300ca05f401580208047001400c802304b6090c04d815f004e003c2f0801302fa00ac501868b140e1c6409386730cee27dc49c8f611412280438f80728057009c089815f001e17842a380e3111236543d9812707362a52011c027001e178402481b300d6021408980218ff6280a00cc0050102004c641804100d601241f183d90066159401b8499003100160138013004601ac024802107c60f6469a803f005640ac038805f0e1a04d430e80051a8a01a40bf802d1406281c93e86de805b004c029800f0bc20d9c2a380e312962b4c568851b0b76071404980fe800b017c09a818302fa00140168059018607ec8a0819b017a13c2015c013035e00fc0098d350042009c011806b0092003c2f083670056014c03383d906e601a41c5856500b21f8c3f291411de2151c86f894b0106) (ReplayFast.packedGroup 0 0x142618003000a00040048a09098a281c312800f13f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27517 : (runProg 6 (evenMask 217) (s27517,get4 s27517 0) p27517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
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
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h46 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,Z6607,Z1892,Z1892⟩,⟨(R u49 Z2921 49),Z7458,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z154,Z3864,Z154,Z154⟩,⟨Z1257,(R (R Z5338 u22 22) u86 86),Z1257,Z1257⟩,⟨(R u106 Z2113 106),(R Z6820 u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3096 u44 44),Z7740,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4140,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5779,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2454,Z6999,Z2454,Z2454⟩,(R u127 Z3251 127)⟩,⟨⟨Z577,Z4372,Z577,Z577⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6188 u82 82) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z7190 u82 82) u92 92),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4944 u22 22) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1930,(R Z6714 u82 82),Z1930,Z1930⟩,⟨Z2972,(R (R Z7601 u46 46) u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1289,(R (R Z5377 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2203,Z6850,Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R (R Z7792 u46 46) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4258 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z5963 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z7044 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1774,Z6255,Z1774,Z1774⟩,⟨(R u49 Z2717 49),(R (R Z7235 u82 82) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z889 u22 22),(R Z5054 u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1975 u110 110),Z6746,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z3005 106),(R Z7643 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z251,(R Z4032 u72 72),Z251,Z251⟩,⟨Z1305,(R (R Z5404 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u108 Z2275 108),(R Z6889 u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3198 u46 46),(R (R Z7851 u46 46) u110 110),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z497,(R (R Z4284 u22 22) u86 86),Z497,Z497⟩,⟨Z1506,(R Z6035 u82 82),Z1506,Z1506⟩,⟨(R u49 Z2543 49),(R Z7107 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3342⟩,⟨⟨Z676,(R Z4640 u120 120),Z676,Z676⟩,⟨Z1818,(R (R Z6435 u46 46) u110 110),Z1818,Z1818⟩,⟨Z2767,(R Z7264 u82 82),Z2767,Z2767⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5319 u22 22) u86 86) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2067 104),Z6778,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z7684 u46 46) u92 92) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4084,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,(R Z5425 u87 87),Z1343,Z1343⟩,⟨Z2339,Z6937,Z2339,Z2339⟩,(R Z3228 u110 110)⟩,⟨⟨(R u15 Z530 15),(R (R Z4308 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1551 u86 86),(R Z6123 u92 92),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2595 49),Z7142,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3399⟩,⟨⟨Z711,(R Z4728 u120 120),Z711,Z711⟩,⟨(R u108 Z1853 108),Z6536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z2815 63),Z7360,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R (R Z6659 u46 46) u110 110),Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z7568 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3874,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1264,(R (R Z5348 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2135,(R Z6828 u92 92),Z2135,Z2135⟩,⟨(R u108 Z3105 108),(R (R Z7755 u46 46) u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1398,Z5824,Z1398,Z1398⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z7012 u46 46) u110 110),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z590 u44 44),Z4408,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1735,(R Z6200 u82 82),Z1735,Z1735⟩,⟨(R Z2670 u20 20),(R Z7201 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R (R Z4949 u22 22) u86 86) u120 120),Z811,Z811⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z6727 u46 46) u110 110),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2983,(R (R Z7608 u46 46) u110 110),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z3985 u22 22) u72 72) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,(R (R Z5381 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u108 Z2217 108),(R (R Z6859 u46 46) u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),Z7796,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z465,(R (R Z4264 u22 22) u86 86),Z465,Z465⟩,⟨Z1480,Z5979,Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R Z7052 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3318⟩,⟨⟨(R u15 Z634 15),Z4556,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1787,Z6272,Z1787,Z1787⟩,⟨(R u113 Z2732 113),(R (R (R Z7244 u46 46) u82 82) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R Z5078 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),(R Z6751 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3011 106),(R Z7650 u92 92),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4040 u72 72) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1313,(R (R (R Z5409 u22 22) u86 86) u120 120),Z1313,Z1313⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6899,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u106 Z501 106),(R (R Z4296 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6068,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2547 49),(R Z7116 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3353⟩,⟨⟨Z688,(R Z4684 u120 120),Z688,Z688⟩,⟨Z1834,(R Z6460 u92 92),Z1834,Z1834⟩,⟨Z2787,(R (R (R Z7287 u46 46) u82 82) u110 110),Z2787,Z2787⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6785,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3061 127),Z7694,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4104,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1351,(R Z5508 u87 87),Z1351,Z1351⟩,⟨(R Z2344 u110 110),(R Z6972 u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z544 79),(R Z4320 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6135,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2609 49),Z7150,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3420⟩,⟨⟨(R Z720 u110 110),(R Z4747 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u108 Z1858 108),(R (R Z6556 u46 46) u110 110),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2849 127),(R Z7411 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R Z4905 u22 22) u86 86),Z758,Z758⟩,⟨Z1905,(R (R Z6691 u46 46) u110 110),Z1905,Z1905⟩,⟨(R u113 Z2952 113),(R Z7576 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3878,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1273,(R (R Z5353 u22 22) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2170 106),Z6839,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3114 108),(R (R Z7764 u46 46) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4180 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5864,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2511 49),(R (R Z7033 u46 46) u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z602,Z4448,Z602,Z602⟩,⟨(R u106 Z1753 106),(R (R (R Z6219 u46 46) u82 82) u110 110),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2683 84),(R Z7218 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4953 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1953 104),Z6733,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2991 u42 42),Z7631,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,(R (R Z5388 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u108 Z2224 108),Z6872,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),(R (R Z7814 u46 46) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4274 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,Z5996,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z7081,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3323⟩,⟨⟨(R u79 Z648 79),(R Z4578 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,Z6288,Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R Z7249 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3540⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z969 u87 87),(R (R Z5086 u22 22) u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2007 104),(R Z6756 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R Z7658 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4052,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1333,(R (R Z5413 u22 22) u86 86),Z1333,Z1333⟩,⟨(R u108 Z2286 108),(R Z6908 u82 82),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3214⟩,⟨⟨(R u106 Z505 106),(R (R Z4300 u22 22) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1530 96),(R (R Z6088 u46 46) u110 110),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2551 49),Z7127,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3375⟩,⟨⟨(R Z695 u46 46),(R Z4700 u120 120),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u104 Z1845 104),(R (R (R Z6480 u46 46) u92 92) u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7291 u82 82),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R (R Z5328 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2096,Z6808,Z2096,Z2096⟩,⟨Z3071,(R (R Z7727 u46 46) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),Z4116,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5574 u120 120),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6979 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z556 79),(R Z4348 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1659,Z6147,Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R (R Z7168 u46 46) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3437⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6571,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z2880 u40 40),(R Z7424 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z4939 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,(R (R Z6697 u46 46) u110 110),Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R (R Z7593 u46 46) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1285,(R (R Z5361 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6845,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3127 63),Z7768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4254 u22 22) u86 86) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1455,Z5955,Z1455,Z1455⟩,⟨(R u49 Z2521 49),(R Z7040 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z612 u92 92),(R Z4460 u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1765,Z6236,Z1765,Z1765⟩,⟨Z2700,(R (R Z7227 u82 82) u92 92),Z2700,Z2700⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4976 u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z1962 104),Z6739,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u106 Z3001 106),(R (R (R Z7639 u46 46) u92 92) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4012 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1301,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6881,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3182,Z7840,Z3182,Z3182⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4278 u22 22) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1496 u95 95),(R (R Z6016 u46 46) u110 110),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2538 113),Z7098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3327⟩,⟨⟨(R u79 Z659 79),Z4600,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1813,(R (R Z6335 u46 46) u110 110),Z1813,Z1813⟩,⟨Z2753,(R Z7256 u82 82),Z2753,Z2753⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5314 u22 22) u86 86) u87 87),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2029,(R Z6762 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3035 63),(R (R (R Z7674 u46 46) u92 92) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4060 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5417 u22 22) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2312,(R Z6916 u82 82),Z2312,Z2312⟩,(R Z3224 u110 110)⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1538 96),Z6107,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2572 113),Z7134,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3393⟩,⟨⟨Z703,Z4716,Z703,Z703⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z6517 u46 46) u110 110),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2806,Z7321,Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,⟨(R Z1154 u24 24),(R (R Z5334 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z6815,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3089,Z7733,Z3089,Z3089⟩⟩,⟨⟨Z364,(R (R Z4127 u22 22) u86 86),Z364,Z364⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6991,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨Z567,(R (R Z4359 u87 87) u120 120),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7177 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3454⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,(R (R Z6587 u46 46) u110 110),Z1879,Z1879⟩,⟨(R (R Z2884 u24 24) u40 40),Z7444,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R (R Z6615 u46 46) u110 110),Z1893,Z1893⟩,⟨(R u49 Z2927 49),(R (R Z7484 u46 46) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z156,Z3866,Z156,Z156⟩,⟨Z1259,(R (R Z5339 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u106 Z2115 106),(R (R (R Z6825 u46 46) u92 92) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u44 44),(R (R Z7744 u46 46) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4144,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5788,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z7000,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u127 Z3253 127)⟩,⟨⟨Z579,Z4384,Z579,Z579⟩,⟨Z1712,(R Z6195 u82 82),Z1712,Z1712⟩,⟨Z2652,(R Z7192 u82 82),Z2652,Z2652⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R Z4946 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z6721,Z1931,Z1931⟩,⟨Z2976,Z7602,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3911 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1290,(R (R Z5378 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2204,(R (R Z6852 u46 46) u110 110),Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R (R Z7793 u46 46) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R (R Z4259 u22 22) u86 86),Z455,Z455⟩,⟨Z1473,(R Z5964 u82 82),Z1473,Z1473⟩,⟨(R u113 Z2527 113),(R (R (R Z7049 u46 46) u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z622 15),Z4496,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z6256,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z5073 u22 22) u86 86) u87 87),Z917,Z917⟩,⟨Z1977,Z6747,Z1977,Z1977⟩,⟨(R u106 Z3007 106),(R Z7644 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z256,(R Z4034 u72 72),Z256,Z256⟩,⟨Z1306,(R (R (R Z5405 u22 22) u86 86) u120 120),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6891,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3199,Z7852,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4290 u22 22) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1507,Z6040,Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z7108 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3345⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨Z1821,(R (R Z6436 u46 46) u110 110),Z1821,Z1821⟩,⟨(R Z2775 u22 22),(R (R (R Z7268 u46 46) u82 82) u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3575⟩⟩,⟨⟨⟨Z113,Z3830,Z113,Z113⟩,⟨(R Z1048 u22 22),(R (R (R Z5321 u22 22) u86 86) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z6781 u92 92),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u127 Z3051 127),(R Z7685 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4092,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,(R Z5427 u87 87),Z1344,Z1344⟩,⟨Z2341,(R Z6959 u92 92),Z2341,Z2341⟩,(R Z3229 u110 110)⟩,⟨⟨(R u15 Z531 15),(R (R Z4310 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6129,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z7143,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3412⟩,⟨⟨Z714,Z4732,Z714,Z714⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6539,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u63 Z2824 63),Z7368,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4817 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R (R Z6660 u46 46) u110 110),Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R Z7569 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3875,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1265,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6829,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3108,Z7756,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5828,Z1404,Z1404⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7023 u46 46) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z593,(R Z4412 u120 120),Z593,Z593⟩,⟨(R Z1736 u42 42),(R Z6203 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2671 u20 20),(R (R Z7215 u82 82) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4950 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6728,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2988 u42 42),(R (R Z7619 u46 46) u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1294,(R (R Z5384 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u108 Z2218 108),Z6860,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),(R (R Z7804 u46 46) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z470,(R (R Z4266 u22 22) u86 86),Z470,Z470⟩,⟨Z1481,(R Z5983 u92 92),Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z7058,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3319⟩,⟨⟨(R u79 Z645 79),Z4568,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1788,(R (R Z6279 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u113 Z2733 113),(R Z7245 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z5082 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z6752 u82 82) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3013,(R Z7651 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R Z272 u22 22),(R Z4042 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1320,(R (R Z5410 u22 22) u86 86),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6904 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3208⟩,⟨⟨Z502,(R (R Z4297 u22 22) u86 86),Z502,Z502⟩,⟨(R Z1523 u32 32),Z6079,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u49 Z2548 49),(R Z7117 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3357⟩,⟨⟨Z692,Z4688,Z692,Z692⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6463 u92 92),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2796,(R (R (R Z7288 u46 46) u82 82) u110 110),Z2796,Z2796⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z5325 u22 22) u86 86) u87 87),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z6789 u46 46) u110 110),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u127 Z3062 127),Z7696,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4108,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1355,(R Z5518 u120 120),Z1355,Z1355⟩,⟨(R Z2345 u110 110),(R Z6973 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z550 79),(R Z4324 u87 87),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6136,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2610 49),(R (R Z7159 u46 46) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3432⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u108 Z1859 108),Z6559,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7413,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4917,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,(R (R Z6692 u46 46) u110 110),Z1906,Z1906⟩,⟨(R u113 Z2953 113),(R Z7577 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3879,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1274,(R (R Z5355 u22 22) u86 86),Z1274,Z1274⟩,⟨(R u106 Z2172 106),Z6840,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3119 u92 92),(R (R Z7765 u46 46) u110 110),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5870 u120 120),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2514 49),Z7034,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u108 Z604 108),Z4452,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u106 Z1755 106),(R (R (R Z6220 u46 46) u82 82) u110 110),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u84 Z2688 84),(R (R (R Z7223 u46 46) u82 82) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4962 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1954 104),Z6735,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2992,(R Z7633 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R (R Z5391 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2235,(R (R Z6878 u46 46) u110 110),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R Z7837 u46 46) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4275 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1492,Z6007,Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z7095 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3324⟩,⟨⟨(R u79 Z656 79),(R Z4580 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,Z6292,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R (R Z7253 u46 46) u82 82) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2009 104),(R Z6758 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R Z7659 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4057 u22 22) u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5414 u22 22) u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 Z2287 108),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3216⟩,⟨⟨Z506,(R (R (R Z4301 u22 22) u86 86) u120 120),Z506,Z506⟩,⟨Z1532,Z6091,Z1532,Z1532⟩,⟨(R u113 Z2568 113),Z7128,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3378⟩,⟨⟨(R Z696 u46 46),Z4704,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u108 Z1846 108),(R Z6483 u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7292 u82 82),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z5330 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2099,Z6809,Z2099,Z2099⟩,⟨Z3080,(R (R Z7728 u46 46) u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z344 79),Z4120,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z5581 u120 120),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6980 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z557 79),(R Z4352 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7169 u46 46) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3439⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4785 u22 22) u72 72) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1863 104),Z6572,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2881 u24 24),(R (R (R Z7430 u46 46) u92 92) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R Z4940 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,(R (R Z6699 u46 46) u110 110),Z1922,Z1922⟩,⟨Z2961,Z7594,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z199 1),Z3883,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,(R (R Z5373 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u106 Z2182 106),Z6846,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3128 63),(R (R Z7783 u46 46) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4255 u22 22) u86 86) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z5957,Z1464,Z1464⟩,⟨(R u49 Z2522 49),(R (R Z7041 u82 82) u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨Z1770,Z6244,Z1770,Z1770⟩,⟨(R u49 Z2705 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4978,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z1963 104),Z6740,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3002,(R Z7640 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z244,(R Z4016 u72 72),Z244,Z244⟩,⟨Z1302,(R (R Z5395 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6882,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3186,Z7842,Z3186,Z3186⟩⟩,⟨⟨Z491,(R (R Z4279 u22 22) u86 86),Z491,Z491⟩,⟨(R Z1497 u95 95),Z6019,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7103 u46 46) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3328⟩,⟨⟨(R u79 Z660 79),Z4616,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1814,(R (R Z6336 u46 46) u110 110),Z1814,Z1814⟩,⟨Z2755,(R (R (R Z7261 u46 46) u82 82) u110 110),Z2755,Z2755⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R (R Z5315 u22 22) u86 86) u87 87),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2057 104),(R Z6763 u82 82),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3036 63),(R Z7676 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4064 u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R Z1339 u82 82),(R Z5418 u87 87),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2313,Z6921,Z2313,Z2313⟩,Z3225⟩,⟨⟨(R u15 Z518 15),(R (R Z4305 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1539 96),Z6108,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2573 113),Z7135,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3394⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨(R u104 Z1850 104),(R (R Z6519 u46 46) u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z7339 u46 46) u92 92) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3598⟩⟩,⟨⟨⟨Z148,Z3861,Z148,Z148⟩,⟨Z1235,(R (R Z5335 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z6816,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3092 u44 44),(R (R Z7737 u46 46) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4128 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1387,Z5683,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6992,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨Z568,(R (R Z4360 u87 87) u120 120),Z568,Z568⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7178 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3455⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4790 u22 22) u72 72) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1881,(R (R Z6588 u46 46) u110 110),Z1881,Z1881⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7449 u46 46) u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R (R Z6616 u46 46) u110 110),Z1894,Z1894⟩,⟨(R u49 Z2929 49),(R (R Z7485 u46 46) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z159,Z3868,Z159,Z159⟩,⟨Z1260,(R (R Z5342 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u106 Z2116 106),(R Z6826 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,Z7745,Z3099,Z3099⟩⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,⟨(R Z1393 u95 95),Z5803,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z7006,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z587 u44 44),Z4386,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1733 u42 42),(R Z6196 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2658,(R (R (R Z7198 u46 46) u82 82) u110 110),Z2658,Z2658⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4947 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1934,Z6722,Z1934,Z1934⟩,⟨Z2978,Z7603,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z211 1),Z3970,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1291,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1291,Z1291⟩,⟨(R Z2212 u44 44),Z6854,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),Z7794,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R (R Z4260 u22 22) u86 86),Z459,Z459⟩,⟨Z1478,Z5967,Z1478,Z1478⟩,⟨(R u113 Z2528 113),(R Z7050 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u15 Z630 15),Z4500,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1785,Z6260,Z1785,Z1785⟩,⟨(R u113 Z2727 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R Z5074 u22 22) u86 86),Z935,Z935⟩,⟨Z1989,(R Z6748 u82 82),Z1989,Z1989⟩,⟨(R u106 Z3008 106),(R (R (R Z7648 u46 46) u92 92) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z258,(R Z4036 u72 72),Z258,Z258⟩,⟨Z1307,(R (R Z5406 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6893,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R Z3200 u46 46)⟩,⟨⟨Z499,(R (R Z4292 u22 22) u86 86),Z499,Z499⟩,⟨Z1510,(R Z6055 u92 92),Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R (R (R Z7114 u46 46) u92 92) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3351⟩,⟨⟨Z682,Z4676,Z682,Z682⟩,⟨Z1822,(R Z6455 u92 92),Z1822,Z1822⟩,⟨(R Z2776 u22 22),(R (R (R Z7279 u46 46) u82 82) u110 110),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1049,(R (R (R Z5322 u22 22) u86 86) u87 87),Z1049,Z1049⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z6783,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),(R Z7687 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4098,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,(R Z5441 u87 87),Z1345,Z1345⟩,⟨(R Z2342 u110 110),Z6960,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z4312 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6131,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z7144,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3417⟩,⟨⟨Z718,(R Z4733 u72 72),Z718,Z718⟩,⟨(R u104 Z1856 104),Z6547,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2826 63),Z7386,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R Z4822 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z6663,Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R (R (R Z7574 u46 46) u92 92) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3876,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1267,(R (R Z5350 u22 22) u86 86),Z1267,Z1267⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6831,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3109 108),Z7757,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4174,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z5853,Z1410,Z1410⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z7031 u46 46) u110 110),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3264⟩,⟨⟨(R u108 Z595 108),Z4432,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1737 u42 42),(R Z6211 u82 82),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2681,(R Z7216 u82 82),Z2681,Z2681⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4951 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6729,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z2989 u42 42),(R (R Z7627 u46 46) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z3987 u22 22) u72 72) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1295,(R (R Z5386 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u108 Z2219 108),Z6861,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),(R (R Z7812 u46 46) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z471,(R (R Z4268 u22 22) u86 86),Z471,Z471⟩,⟨Z1482,Z5989,Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z7069,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3320⟩,⟨⟨(R u79 Z646 79),Z4572,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1789,(R (R Z6280 u46 46) u110 110),Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z7247 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R (R Z5084 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2004 104),(R Z6754 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3019 63),(R (R (R Z7656 u46 46) u92 92) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z282,(R Z4044 u72 72),Z282,Z282⟩,⟨Z1321,(R (R Z5411 u22 22) u86 86),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6905 u82 82) u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3210⟩,⟨⟨(R u106 Z503 106),(R (R Z4298 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u96 Z1527 96),(R (R Z6085 u46 46) u110 110),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 Z2549 49),Z7118,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3359⟩,⟨⟨(R Z693 u46 46),Z4692,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6471 u92 92),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2800 u120 120),(R (R (R Z7289 u46 46) u82 82) u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5326 u22 22) u86 86) u87 87),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,Z6790,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R (R Z7708 u46 46) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4110 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,Z5555,Z1356,Z1356⟩,⟨Z2347,(R Z6974 u92 92),Z2347,Z2347⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z551 79),(R Z4332 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z6139,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2621 113),Z7161,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3434⟩,⟨⟨(R Z722 u110 110),(R (R Z4753 u72 72) u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1860,Z6561,Z1860,Z1860⟩,⟨Z2860,(R (R Z7419 u46 46) u110 110),Z2860,Z2860⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4937 u22 22) u86 86) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R (R Z6695 u46 46) u110 110),Z1918,Z1918⟩,⟨(R u113 Z2955 113),Z7587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1282,(R (R Z5359 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6842,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3124,Z7766,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5872 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z7037 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u108 Z606 108),Z4456,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u106 Z1756 106),(R Z6223 u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u84 Z2693 84),(R Z7224 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4964 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1956,(R Z6736 u92 92),Z1956,Z1956⟩,⟨(R u106 Z2994 106),(R Z7634 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4000 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,(R (R Z5392 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2241,(R (R Z6879 u46 46) u110 110),Z2241,Z2241⟩,⟨Z3175,(R (R Z7838 u46 46) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4276 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1494 u95 95),(R (R Z6013 u46 46) u110 110),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2536 113),Z7096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3325⟩,⟨⟨(R u79 Z657 79),Z4584,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,Z6311,Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z7254 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5111,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2010 104),(R (R (R Z6760 u46 46) u82 82) u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3030 63),(R (R (R Z7663 u46 46) u92 92) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4058 u22 22) u86 86),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R (R Z5415 u22 22) u86 86) u120 120),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2293 108),(R Z6914 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3218⟩,⟨⟨Z512,(R (R (R Z4302 u22 22) u86 86) u120 120),Z512,Z512⟩,⟨Z1533,(R Z6103 u82 82),Z1533,Z1533⟩,⟨(R u113 Z2569 113),Z7129,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3380⟩,⟨⟨(R Z697 u46 46),Z4708,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1847,(R Z6487 u92 92),Z1847,Z1847⟩,⟨(R Z2804 u86 86),Z7297,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3594⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z1145,(R (R Z5331 u22 22) u86 86),Z1145,Z1145⟩,⟨(R Z2104 u42 42),Z6810,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3082,(R (R Z7729 u46 46) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4125 u22 22) u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1381,(R Z5650 u120 120),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6981 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3244 63)⟩,⟨⟨Z562,(R Z4356 u87 87),Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6155 u46 46) u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z7170,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6579,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7432 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R Z4942 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R Z6700 u46 46) u110 110),Z1923,Z1923⟩,⟨Z2965,Z7595,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R (R Z5374 u22 22) u86 86),Z1287,Z1287⟩,⟨(R (R u106 Z2187 106) u110 110),Z6847,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3136 63),Z7785,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4256 u22 22) u86 86) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5959,Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R Z7042 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z619 15),Z4476,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1772,(R Z6248 u92 92),Z1772,Z1772⟩,⟨(R u49 Z2706 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4988 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1966 104),(R (R Z6744 u46 46) u110 110),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u106 Z3003 106),(R Z7641 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z247,(R Z4020 u72 72),Z247,Z247⟩,⟨Z1303,(R (R Z5396 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6883,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3188,(R (R Z7849 u46 46) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4280 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1499 u95 95),Z6031,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2541,Z7104,Z2541,Z2541⟩,Z3335⟩,⟨⟨Z669,Z4628,Z669,Z669⟩,⟨Z1815,Z6339,Z1815,Z1815⟩,⟨Z2756,(R Z7262 u82 82),Z2756,Z2756⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R (R (R Z5317 u22 22) u86 86) u87 87),Z1023,Z1023⟩,⟨(R u104 Z2058 104),Z6769,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7682 u46 46) u92 92) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5422 u87 87),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2318 u46 46),(R Z6934 u92 92),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u15 Z519 15),(R (R Z4306 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1542 96),Z6112,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2575 113),Z7136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3395⟩,⟨⟨Z708,(R Z4724 u120 120),Z708,Z708⟩,⟨(R u104 Z1851 104),(R (R Z6520 u46 46) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2811 63),Z7354,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3602⟩⟩,⟨⟨⟨Z150,Z3862,Z150,Z150⟩,⟨Z1236,(R (R Z5336 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z6817,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3094 u44 44),Z7738,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4132 u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5762,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6997 u46 46) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨Z573,(R Z4364 u87 87),Z573,Z573⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R Z7184 u46 46) u82 82) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3456⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1885,Z6591,Z1885,Z1885⟩,⟨Z2912,Z7450,Z2912,Z2912⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,Z6619,Z1896,Z1896⟩,⟨(R u49 Z2930 49),(R Z7567 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3873,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1262,(R (R Z5346 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2125,(R Z6827 u92 92),Z2125,Z2125⟩,⟨(R u108 Z3100 108),Z7746,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1397,Z5807,Z1397,Z1397⟩,⟨(R (R Z2477 u44 44) u46 46),Z7007,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z588 u44 44),Z4404,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1734 u42 42),(R Z6199 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2664,(R Z7199 u82 82),Z2664,Z2664⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4948 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1943,Z6723,Z1943,Z1943⟩,⟨Z2980,Z7604,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z213 1),(R Z3980 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R (R Z5380 u22 22) u86 86),Z1292,Z1292⟩,⟨(R Z2214 u44 44),Z6855,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z7795,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z460,(R (R Z4262 u22 22) u86 86),Z460,Z460⟩,⟨Z1479,Z5968,Z1479,Z1479⟩,⟨(R u113 Z2529 113),(R Z7051 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3317⟩,⟨⟨(R u15 Z632 15),Z4512,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1786,Z6264,Z1786,Z1786⟩,⟨(R u113 Z2731 113),(R Z7238 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5075 u22 22) u86 86),Z936,Z936⟩,⟨Z1990,(R Z6749 u82 82),Z1990,Z1990⟩,⟨(R u106 Z3010 106),(R Z7649 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z262,(R (R Z4038 u72 72) u120 120),Z262,Z262⟩,⟨Z1308,(R (R Z5408 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6897 u46 46) u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R Z3201 u46 46)⟩,⟨⟨(R u106 Z500 106),(R (R Z4294 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1519,Z6067,Z1519,Z1519⟩,⟨(R u49 Z2546 49),(R Z7115 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨Z683,Z4680,Z683,Z683⟩,⟨Z1828,(R Z6459 u92 92),Z1828,Z1828⟩,⟨(R Z2778 u22 22),(R Z7281 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z5323 u22 22) u86 86) u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z6784,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3057 127),(R (R Z7693 u46 46) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4100,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1349,(R (R Z5451 u87 87) u120 120),Z1349,Z1349⟩,⟨(R Z2343 u110 110),(R Z6971 u92 92),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z543 79),(R Z4316 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6132,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7148 u46 46) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3418⟩,⟨⟨(R Z719 u110 110),(R (R (R Z4735 u22 22) u72 72) u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1857 104),(R (R Z6555 u46 46) u110 110),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2846 127),(R (R Z7393 u46 46) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4864 u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1901,Z6667,Z1901,Z1901⟩,⟨(R u113 Z2947 113),(R Z7575 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3877,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1268,(R (R Z5351 u22 22) u86 86),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6835 u46 46) u110 110),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3111 108),(R (R Z7763 u46 46) u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4176,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5863 u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z7032 u46 46) u110 110),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u108 Z600 108),Z4440,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u106 Z1749 106),(R (R (R Z6217 u46 46) u82 82) u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2682 84),(R Z7217 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4952 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1951 104),(R Z6731 u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2990 u42 42),(R (R Z7629 u46 46) u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R (R (R Z5387 u22 22) u86 86) u120 120),Z1296,Z1296⟩,⟨(R u108 Z2223 108),(R (R Z6870 u46 46) u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),(R (R Z7813 u46 46) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4273 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1483,Z5991,Z1483,Z1483⟩,⟨(R u113 Z2533 113),Z7072,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3321⟩,⟨⟨(R u79 Z647 79),Z4576,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,Z6283,Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z7248 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2006 104),(R Z6755 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3023 63),(R Z7657 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z291,(R Z4048 u72 72),Z291,Z291⟩,⟨Z1324,(R (R (R Z5412 u22 22) u86 86) u120 120),Z1324,Z1324⟩,⟨(R u108 Z2285 108),(R Z6907 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3212⟩,⟨⟨(R u106 Z504 106),(R (R Z4299 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1529 96),(R (R Z6087 u46 46) u110 110),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2550 49),(R (R Z7124 u46 46) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3372⟩,⟨⟨(R Z694 u46 46),Z4696,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z6479 u46 46) u92 92) u110 110),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7290 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),(R (R Z5327 u22 22) u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2095,Z6791,Z2095,Z2095⟩,⟨Z3068,(R (R Z7719 u46 46) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,(R Z5556 u120 120),Z1361,Z1361⟩,⟨Z2401,(R (R (R Z6978 u46 46) u92 92) u110 110),Z2401,Z2401⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z555 79),(R Z4340 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),Z6140,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2622 113),(R (R Z7167 u46 46) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3436⟩,⟨⟨(R Z723 u110 110),(R Z4764 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6563,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2870,Z7422,Z2870,Z2870⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z4938 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R (R Z6696 u46 46) u110 110),Z1919,Z1919⟩,⟨(R u113 Z2956 113),Z7588,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1283,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6844 u46 46) u110 110),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3125 63),Z7767,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4253 u22 22) u86 86) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R (R Z5938 u46 46) u110 110),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z7038 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u108 Z609 108),(R Z4458 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1761,(R Z6227 u82 82),Z1761,Z1761⟩,⟨(R Z2694 u120 120),(R Z7226 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4970,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1960,Z6738,Z1960,Z1960⟩,⟨(R u106 Z2997 106),(R Z7635 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4002 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1300,(R (R Z5393 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6880 u46 46) u110 110),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3177,(R (R Z7839 u46 46) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z488,(R (R Z4277 u22 22) u86 86),Z488,Z488⟩,⟨(R Z1495 u95 95),(R (R Z6015 u46 46) u110 110),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2537 113),Z7097,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3326⟩,⟨⟨(R u79 Z658 79),Z4588,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1812,Z6316,Z1812,Z1812⟩,⟨Z2750,(R Z7255 u82 82),Z2750,Z2750⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5313 u22 22) u86 86) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2013 104),(R Z6761 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3031 63),(R Z7665 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4059 u22 22) u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R Z1337 u92 92),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2295,(R Z6915 u82 82),Z2295,Z2295⟩,Z3221⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4303 u22 22) u86 86) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1536,(R Z6104 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2570 113),(R (R Z7133 u46 46) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3392⟩,⟨⟨Z702,(R Z4712 u120 120),Z702,Z702⟩,⟨Z1848,Z6500,Z1848,Z1848⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7320 u92 92),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R Z1153 u24 24),(R (R Z5332 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6814 u46 46) u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z7732,Z3086,Z3086⟩⟩,⟨⟨Z354,(R (R Z4126 u22 22) u86 86),Z354,Z354⟩,⟨Z1382,Z5663,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6989,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3245 63)⟩,⟨⟨Z565,(R (R Z4357 u87 87) u120 120),Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6156 u46 46) u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z7171,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,Z6580,Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7433 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R (R Z4943 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨Z2966,Z7596,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R (R Z5376 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R (R Z7791 u46 46) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4257 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5960,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z7043 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 Z620 15),Z4484,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1773,Z6252,Z1773,Z1773⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7234 u46 46) u82 82) u92 92) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u20 20),Z5052,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1969,Z6745,Z1969,Z1969⟩,⟨Z3004,(R Z7642 u92 92),Z3004,Z3004⟩⟩,⟨⟨Z249,(R Z4028 u72 72),Z249,Z249⟩,⟨Z1304,(R (R Z5403 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u108 Z2273 108),(R Z6884 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3195,(R (R Z7850 u46 46) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4282 u22 22) u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1500,Z6032,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7106,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3341⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨Z1817,Z6416,Z1817,Z1817⟩,⟨Z2764,(R Z7263 u82 82),Z2764,Z2764⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1038,(R (R (R Z5318 u22 22) u86 86) u87 87),Z1038,Z1038⟩,⟨(R u104 Z2061 104),Z6773,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3045 127),(R (R (R Z7683 u46 46) u92 92) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4076,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R Z5423 u87 87),Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z6936,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u15 Z524 15),(R (R Z4307 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1545,Z6120,Z1545,Z1545⟩,⟨(R Z2593 u82 82),(R (R Z7141 u46 46) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3397⟩,⟨⟨Z709,(R Z4726 u120 120),Z709,Z709⟩,⟨(R u108 Z1852 108),Z6535,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨Z1254,(R (R (R Z5337 u22 22) u86 86) u120 120),Z1254,Z1254⟩,⟨(R u106 Z2112 106),(R Z6819 u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3095 u44 44),Z7739,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4136,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5774,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3250 127)⟩,⟨⟨Z576,(R Z4368 u87 87),Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z7189 u82 82),Z2645,Z2645⟩,Z3458⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,Z6600,Z1886,Z1886⟩,⟨(R u49 Z2920 49),Z7452,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27517 ok27517)
