import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s32006 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 8117459186528457113620) (lf 90117)) (node (lf 1318945) (lf 837748699420622864) (lf 1318945) (lf 1318945)) (node (lf 1477237858288320580) (lf 8265069178910537269288) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16040911055) (lf 127550328922148) (lf 16040911055) (lf 16040911055))) (node (node (lf 92918464454789) (lf 783715955829489692) (lf 127554489745446) (lf 92918464454789)) (node (lf 101166412513416) (lf 8265123208911926280208) (lf 101166412513416) (lf 101166412513416)) (node (lf 63228026216531) (lf 7600896323561772761134) (lf 63228026216531) (lf 63228026216531)) (node (lf 909407) (lf 945863686705791044) (lf 909407) (lf 909407))) (node (node (lf 1224996691971784716) (lf 131952939393136) (lf 120960775323736) (lf 1224996691971784716)) (node (lf 1548437) (lf 1080969471201902616) (lf 1548437) (lf 1548437)) (node (lf 138003542139091) (lf 8855365002464456196160) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440927) (lf 666607514057605128) (lf 3440927) (lf 3440927))) (node (node (lf 3959644171) (lf 107215269298240) (lf 3959644171) (lf 3959644171)) (node (lf 106115557187741) (lf 7600923335263932383260) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 1004411577682149384) (lf 7315693637) (lf 7315693637)) (node (lf 3440975) (lf 8560262102494514708488) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597579) (lf 837759150552727568) (lf 11945787428) (lf 1597579)) (node (lf 15101075617) (lf 8264843985735028801552) (lf 15101075617) (lf 15101075617)) (node (lf 15772246155) (lf 927837192293302318) (lf 15772246155) (lf 15772246155)) (node (lf 1153054011731837160) (lf 13154902084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 103365502009386) (lf 11476787339)) (node (lf 102816082649227) (lf 85770228695064) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 963865983540953134) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105473) (lf 972886383981690950) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 963877534318641198) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 117656066375704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 981897974504915022) (lf 51133398294557) (lf 51133398294557)) (node (lf 3244331) (lf 1044909887320260616) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569877) (lf 107215269625920) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 8265105201110486532124) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 9396019212) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 101164465455116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 1080971122617221136) (lf 1044936275599491108) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 837764098355052560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1941645) (lf 102266125123642) (lf 1941645) (lf 1941645)) (node (lf 16577798361) (lf 15839518828) (lf 16577798361) (lf 16577798361))) (node (node (lf 11610988683) (lf 107213658685480) (lf 107764488110136) (lf 11610988683)) (node (lf 129754989961356) (lf 113261241024536) (lf 129754989961356) (lf 129754989961356)) (node (lf 103367511432038389123694614) (lf 927841584434233398) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3285391) (lf 1044957722653294666) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 927848737836482614) (lf 8117540277710028996676) (lf 10537312389)) (node (lf 12953526455) (lf 8264898035527627112476) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 1080983764853276756) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 108860778528776) (lf 3391803) (lf 3391803))) (node (node (lf 121508719730829) (lf 119859854393428) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 94569275293736) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 14966489108) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 7969939272735994298380) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 113260637044760) (lf 1044953867785797668) (lf 13355835527)) (node (lf 31338833174565) (lf 819734302656217104) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 11543740500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250171) (lf 972882535221231672) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723147) (lf 107214598930486) (lf 118760409858116) (lf 5301723147)) (node (lf 1466419) (lf 927841584031383576) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8855301948771138011194) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 1044957723592818776) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 102265520816186) (lf 8707908148962381332554) (lf 31337759301641)) (node (lf 138001394393243) (lf 7084333436405832597532) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 860264503768612872) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 7969840191345168711688) (lf 3342661) (lf 3342661))) (node (node (lf 778255) (lf 1008926176385433690) (lf 778255) (lf 778255)) (node (lf 127008023044231) (lf 819747499480105000) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726061) (lf 1062930883168428052) (lf 15906726061) (lf 15906726061)) (node (lf 3539313) (lf 107762072190996) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047581200) (lf 8707836061681529323540) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 963849490866044944) (lf 6509830173) (lf 6509830173)) (node (lf 1477237858288304136) (lf 1080956277062533160) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1974385) (lf 972868785353195558) (lf 1974385) (lf 1974385))) (node (node (lf 92368171745412) (lf 864780749122306076) (lf 8707691956389057855526) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 756690501989793816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020455122562727954) (lf 8855274920576303972398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105583) (lf 972885278027612228) (lf 2105583) (lf 2105583))) (node (node (lf 9731956873) (lf 819750800632234030) (lf 129757136912476) (lf 9731956873)) (node (lf 31339772796951) (lf 981897974504865816) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855771) (lf 1008911876090396736) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178789) (lf 7231790284410349322248) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 981890282822516800) (lf 10537361547) (lf 10537361547)) (node (lf 12953559213) (lf 8855301932278463594524) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 945830694914506760) (lf 7047274535) (lf 7047274535)) (node (lf 3162451) (lf 8707908112678497615880) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 864770297789153296) (lf 13288128548) (lf 1089541)) (node (lf 352291) (lf 6715371526736136437776) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 95669055356974) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 14966898758) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 94569275613224) (lf 118758665027626) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 837761893560287256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 95665833803822) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969249) (lf 1004423676470984774) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 1008901984982138926) (lf 8560262128882793775160) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1080987063388209176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 963883578277150798) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359023) (lf 6936723444023752441864) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 8855446047466539712540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161833) (lf 891817738975625228) (lf 7584161833) (lf 7584161833)) (node (lf 3539291) (lf 111060070252556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 107212852920344) (lf 891820483057057828) (lf 13221666949)) (node (lf 96218610196615) (lf 1080958478233501712) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611341) (lf 1008911881190768704) (lf 15906611341) (lf 15906611341)) (node (lf 1908953) (lf 909824987639660594) (lf 1908953) (lf 1908953))) (node (node (lf 10537279629) (lf 1008898681950502947) (lf 118759604551736) (lf 10537279629)) (node (lf 11142112669538808283150) (lf 131952938975256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441649815) (lf 963870381587464246) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 972892974609006674) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 981884785264377910) (lf 7748542346939895201862) (lf 5838675991)) (node (lf 1515689) (lf 819749700650844188) (lf 1515689) (lf 1515689)) (node (lf 1827023) (lf 131949717749844) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 120955406614536) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 131952334995540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 7600842277067709333544) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1004410478975811604) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 8707908114877520871436) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105048) (lf 93469628776486) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 7600923328666862616592) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079631) (lf 119858311168090) (lf 16175079631) (lf 16175079631)) (node (lf 68726792364093) (lf 1044957721445335096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956871) (lf 107215270019136) (lf 118760544075846) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 1080963973643681816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385241) (lf 927843786141843514) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1062970465587028060) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846089) (lf 981886984287633466) (lf 8707908156658962727000) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 8855220867485170778140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 74773166325768) (lf 942187) (lf 942187)) (node (lf 3375433) (lf 7748515291257270468616) (lf 3375433) (lf 3375433))) (node (node (lf 1319055) (lf 119859854671962) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 7896044225443127574568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211051) (lf 103360468844580) (lf 7584211051) (lf 7584211051)) (node (lf 3219847) (lf 120956211920916) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 878294295977984016) (lf 828753594659684388) (lf 1335429)) (node (lf 4362346513) (lf 79173158895632) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 8265123222106065813544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171752) (lf 1004410480452206634) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1006739467) (lf 89620667334684) (lf 8560136018197622521894) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 837755296490422296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 7896071250339426730030) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056431) (lf 1044942878508122180) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 837765192699297838) (lf 7969840217733447778360) (lf 720655664502898824)) (node (lf 65424633258023) (lf 117653516222488) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 8855401031261475225664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 8707529810309797806088) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 864795044787617948) (lf 8043708243428550230044) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638257863) (lf 990866691188293640) (lf 15638257863) (lf 15638257863)) (node (lf 3391829) (lf 7231790286609372577804) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 89619862028304) (lf 14764703780) (lf 4630585349)) (node (lf 1466531) (lf 756683907872915472) (lf 1466531) (lf 1466531)) (node (lf 15906611403) (lf 1008906383632629814) (lf 15906611403) (lf 15906611403)) (node (lf 2023639) (lf 14497079384) (lf 2023639) (lf 2023639))) (node (node (lf 1206973497100812292) (lf 837761900606865448) (lf 7305739408983605051434) (lf 1206973497100812292)) (node (lf 130304812884139) (lf 963862685005709336) (lf 130304812884139) (lf 130304812884139)) (node (lf 48934106587207) (lf 1080959576402952238) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105569) (lf 1062972120894373958) (lf 2105569) (lf 2105569))) (node (node (lf 15944596496403) (lf 1080971124630487086) (lf 7748524327043827548220) (lf 15944596496403)) (node (lf 31339772715033) (lf 6420223628153316507676) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 8855446074954330406990) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522863) (lf 8117315064743311228936) (lf 3522863) (lf 3522863))) (node (node (lf 121508719730843) (lf 1008919579315667022) (lf 121508719730843) (lf 121508719730843)) (node (lf 869299194305118368) (lf 819749701456150568) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145129) (lf 972882532268441612) (lf 16175145129) (lf 16175145129)) (node (lf 3342685) (lf 129751768203276) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4764803079) (lf 11544059928) (lf 1044942872669356068) (lf 4764803079)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 981897980007891022) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638143161) (lf 1044932977064927282) (lf 15638143161) (lf 15638143161))) (node (node (lf 11610988677) (lf 1080971124227833896) (lf 107764756545596) (lf 11610988677)) (node (lf 91277957943849737030778894) (lf 864786790262095896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 8265105215404137693238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 1044950575089516626) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 8560235114981610897478) (lf 12282159251)) (node (lf 32439015923739) (lf 94568469659676) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 1008923972597448790) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473729) (lf 7231952413996934955016) (lf 3473729) (lf 3473729))) (node (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 13222035588) (lf 783718702461075496) (lf 13222035588) (lf 13222035588)) (node (lf 9224444023324234301610) (lf 945860935041040404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244397) (lf 891794094777729044) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140924423) (lf 131954482479128) (lf 8707628905994274553894) (lf 1140924423)) (node (lf 57727112224777) (lf 8855301925681393827856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843345) (lf 6863008546213539004462) (lf 1843345) (lf 1843345)) (node (lf 114852675792889672121417788) (lf 909830485197799484) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892706443) (lf 11544059988) (lf 118760812511306) (lf 13892706443)) (node (lf 12685090995) (lf 1008908577555300376) (lf 12685090995) (lf 12685090995)) (node (lf 1794139) (lf 8265105217603160948794) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 630578717038575624) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252196339615170568) (lf 1080966176089964602) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 819740899725983772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 860288693024784392) (lf 1892515) (lf 1892515)) (node (lf 3539273) (lf 7748524298456525225992) (lf 3539273) (lf 3539273))) (node (node (lf 1269903) (lf 123158389555296) (lf 1269903) (lf 1269903)) (node (lf 4765294601) (lf 7600923341861002149928) (lf 4765294601) (lf 4765294601)) (node (lf 7449960527) (lf 108858027065380) (lf 7449960527) (lf 7449960527)) (node (lf 3441021) (lf 7748461254658811691028) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 783705504496336912) (lf 990883183660941348) (lf 1335431)) (node (lf 12953329821) (lf 6862891436130552741904) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 1080956277868068904) (lf 15772278987) (lf 15772278987)) (node (lf 132507192107241) (lf 12819300408) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 981891931620196380) (lf 8707773021182350671910) (lf 9597722763)) (node (lf 129204361732267) (lf 963856087935844376) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972369477) (lf 927837186387722286) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023615) (lf 909835982755938374) (lf 2023615) (lf 2023615))) (node (node (lf 5570207763) (lf 927837185984978990) (lf 8117450199120411656248) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 8322187288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 8855446067257749012544) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227943) (lf 846751500763168776) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1008892084881096732) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1062924286098661384) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 891789696731217932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 981891930814890000) (lf 882806686598234148) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 8855193839290336739344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1941701) (lf 927843789363068986) (lf 1941701) (lf 1941701)) (node (lf 16577650871) (lf 14967079004) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 864783491928686632) (lf 103366038880306) (lf 86321394720907)) (node (lf 129754989961386) (lf 95669054717976) (lf 129754989961386) (lf 129754989961386)) (node (lf 65426780905495) (lf 864791189650931766) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1004421477716131914) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 878304194132918326) (lf 7969885260326791331908) (lf 10182728842672787832836)) (node (lf 12953526455) (lf 7600815248872875294748) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 97865662087176) (lf 3424567) (lf 3424567))) (node (node (lf 121508719763613) (lf 113262784905294) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231119008) (lf 94569274966056) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 1044957718492545036) (lf 7315742763) (lf 7315742763)) (node (lf 3440993) (lf 7969876222341210996748) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 107214597963800) (lf 972888576092618788) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 8043564121643404345360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 117659287601236) (lf 13893198023) (lf 13893198023)) (node (lf 8389615707) (lf 882806688410271800) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973579) (lf 95669055676462) (lf 127555966140476) (lf 1140973579)) (node (lf 1071961176664260774) (lf 1008901980485435416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348821) (lf 1080963974449463350) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457297) (lf 1062972121699680338) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 8707854103567829532742) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 1080958479038808092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821469) (lf 1080983765658763354) (lf 17248821469) (lf 17248821469)) (node (lf 3178821) (lf 8560117987306438590472) (lf 3178821) (lf 3178821))) (node (node (lf 778267) (lf 1080981571400237142) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 819747496795750440) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639371844329750628) (lf 990873288258060308) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3441009) (lf 1044916484390027284) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2751602697) (lf 756690503801831452) (lf 107763280150566) (lf 2751602697)) (node (lf 101716168335497) (lf 1008885487811330064) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 8264961095818015064110) (lf 1728595) (lf 1728595)) (node (lf 1056863) (lf 891820484734795844) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 119858311487578) (lf 118761349382226) (lf 1187857)) (node (lf 1466517) (lf 105558753935384) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357961290) (lf 927847081992372288) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 7231754255613330292744) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 927847081589604387) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 7600896313666168111132) (lf 68723570860061) (lf 68723570860061)) (node (lf 128658297077922) (lf 882780300131205128) (lf 128658297077922) (lf 128658297077922)) (node (lf 3260747) (lf 7969939270536971042824) (lf 3260747) (lf 3260747))) (node (node (lf 1826967) (lf 756683904919994384) (lf 1826967) (lf 1826967)) (node (lf 7047159877) (lf 8265006128515753967656) (lf 7047159877) (lf 7047159877)) (node (lf 16175194319) (lf 118753631862820) (lf 16175194319) (lf 16175194319)) (node (lf 3359103) (lf 8117450179329202356244) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 7969939277134040809492) (lf 155653)) (node (lf 2214830105) (lf 864770297587499024) (lf 2214830105) (lf 2214830105)) (node (lf 1477229060987322376) (lf 927833890537193512) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040911023) (lf 129749620613156) (lf 16040911023) (lf 16040911023))) (node (node (lf 756683911430455428) (lf 819744752848519196) (lf 129753513033766) (lf 756683911430455428)) (node (lf 127555698237606) (lf 981863891926204432) (lf 127555698237606) (lf 127555698237606)) (node (lf 50033618214931) (lf 837765193840148526) (lf 50033618214931) (lf 50033618214931)) (node (lf 115457138689183988937637950) (lf 945863680263340100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971784712) (lf 131954482970736) (lf 127557845188696) (lf 1224996691971784712)) (node (lf 103366442500244) (lf 105561438289944) (lf 103366442500244) (lf 103366442500244)) (node (lf 138003542139035) (lf 927847084676726848) (lf 138003542139035) (lf 138003542139035)) (node (lf 3473695) (lf 81372987424776) (lf 3473695) (lf 3473695))) (node (node (lf 6107127819) (lf 963875884313002048) (lf 6107127819) (lf 6107127819)) (node (lf 12685107373) (lf 864776895999770652) (lf 12685107373) (lf 12685107373)) (node (lf 7315693605) (lf 909801897895477256) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 8707836055084459556872) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 878304191582781456) (lf 12348489764) (lf 1335443)) (node (lf 1008911880453062800) (lf 702640715028725776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314800843) (lf 95669055029294) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 13154115652) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476885643) (lf 1080971123422527516) (lf 107763548586026) (lf 11476885643)) (node (lf 129205167055019) (lf 94569274605592) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 981880382318870574) (lf 51133264076869) (lf 51133264076869)) (node (lf 8658067569) (lf 972886377539240006) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 981880387217866798) (lf 7969903268128231079992) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1008926169741606936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1008919572671791182) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260715) (lf 1062924286098178056) (lf 3260715) (lf 3260715))) (node (node (lf 51131384569869) (lf 113260637093966) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 8265123215508996046876) (lf 1564847) (lf 1564847)) (node (lf 7584161895) (lf 860285394758287372) (lf 7584161895) (lf 7584161895)) (node (lf 3391835) (lf 103363488743436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 89619862355984) (lf 1062950674377408548) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 864785696119324688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 927847087897952320) (lf 15906611397) (lf 15906611397)) (node (lf 2105577) (lf 860290894866645042) (lf 2105577) (lf 2105577))) (node (node (lf 86321394720901) (lf 963877533915988008) (lf 108863999754296) (lf 86321394720901)) (node (lf 1433647) (lf 11543412760) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 8265069186607118663734) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1062960569982378058) (lf 3293443) (lf 3293443))) (node (node (lf 85771907383428) (lf 100066497560630) (lf 8560262135479863541828) (lf 85771907383428)) (node (lf 12416639145) (lf 8855193845887406506012) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 119855089664084) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 111059801817096) (lf 3473723) (lf 3473723))) (node (node (lf 6936696433977169445004) (lf 123151745450019) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 6715398561528040243240) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 846758100181942292) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 8117540246923703418892) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 113262784528408) (lf 1062968266563715108) (lf 11208417415)) (node (lf 22542605918217) (lf 819734305340571664) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843407) (lf 1008923975818674262) (lf 1843407) (lf 1843407)) (node (lf 16846119099) (lf 990893079467360312) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301723143) (lf 102266125443130) (lf 120959433146436) (lf 5301723143)) (node (lf 11289668611578869858322) (lf 100061195714584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973401625) (lf 864793391358541882) (lf 5973401625) (lf 5973401625)) (node (lf 3293461) (lf 1062968266563772504) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 107214866645050) (lf 8707854110164899299410) (lf 31337759285257)) (node (lf 102816351084699) (lf 7600842270470639566876) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 860268901815189512) (lf 876645) (lf 876645)) (node (lf 3162439) (lf 8117414143935113560072) (lf 3162439) (lf 3162439))) (node (node (lf 86441664369572614215221262) (lf 1080983768276009050) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 7084387486198430908456) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177901) (lf 1564708) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 108861583835156) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 734172510832263184) (lf 8707854076080038838292) (lf 1106053)) (node (lf 2214797329) (lf 981863889643962384) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 92367298920488) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 1004421475300212774) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 92368641532038) (lf 878307490923020316) (lf 7231970444888118886438) (lf 92368641532038)) (node (lf 127555698237576) (lf 94568469200920) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438020456222074355730) (lf 837765196524503086) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105567) (lf 1004421477313478724) (lf 2105567) (lf 2105567))) (node (node (lf 9731940489) (lf 878301994572759086) (lf 129757942218856) (lf 9731940489)) (node (lf 65424767508531) (lf 1008919572671741976) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407790235) (lf 1080969471202066496) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195173) (lf 7748299118475156291592) (lf 3195173) (lf 3195173))) (node (node (lf 12550643867) (lf 981890277923381312) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 864776898684125212) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 972882532000006152) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 666609713080860684) (lf 3227987) (lf 3227987)))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 13556596772) (lf 872488965)) (node (lf 417827) (lf 6862945479326081286160) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 864791195556511798) (lf 1810635) (lf 1810635)) (node (lf 7986896951) (lf 13557555274) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155085) (lf 107213927809064) (lf 127554758180906) (lf 1155085)) (node (lf 8633913990596238000266) (lf 864783491727163416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544200349672429731860) (lf 963865986091106350) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8657969217) (lf 1044943972181205062) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 1008901980485607470) (lf 7305793462074738245692) (lf 14161240211)) (node (lf 1515577) (lf 123153624596504) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 8265123242996786741326) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440943) (lf 7231871349203642138632) (lf 3440943) (lf 3440943))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1008892086760243228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 1004411577950584844) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178845) (lf 118756651761676) (lf 3178845) (lf 3178845)))) (node (node (node (lf 882786900221427845) (lf 92361661374488) (lf 945863679390810148) (lf 882786900221427845)) (node (lf 127005338443943) (lf 94567664680976) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970471896088716) (lf 1080969475228827712) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1908921) (lf 1004413779524010034) (lf 1908921) (lf 1908921))) (node (node (lf 11611021453) (lf 1008898686447255592) (lf 120958627840056) (lf 11611021453)) (node (lf 11142328850567594852390) (lf 11543740440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118211661586583) (lf 1008906378532257846) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 1004421478253002834) (lf 3178765) (lf 3178765))) (node (node (lf 3691175955) (lf 981891933365026870) (lf 7969903275824812474438) (lf 3691175955)) (node (lf 12953526441) (lf 837764099160358940) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 127552476479496) (lf 3375425) (lf 3375425))) (node (node (lf 8117414155484147122316) (lf 131954482479188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 783718699776720936) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 891817739512496148) (lf 16846250187) (lf 16846250187)) (node (lf 3211625) (lf 9932406804) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 123156241842200) (lf 6936741474914936373286) (lf 1122313)) (node (lf 57727112241161) (lf 864770298930003984) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101190289) (lf 1080987067414872160) (lf 15101190289) (lf 15101190289)) (node (lf 14020102025499227553884) (lf 882808887433527356) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745239183) (lf 113261241720910) (lf 120959567364166) (lf 11745239183)) (node (lf 12550856883) (lf 100063880069144) (lf 12550856883) (lf 12550856883)) (node (lf 6510288921) (lf 1008908577555513402) (lf 6510288921) (lf 6510288921)) (node (lf 3473689) (lf 1062977062656868447) (lf 3473689) (lf 3473689))) (node (node (lf 84626873552489231146975240) (lf 981891933633462330) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 783712105391308828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1004393985495842824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408201) (lf 7969876220142187741192) (lf 3408201) (lf 3408201))) (node (node (lf 1564833) (lf 1080987066810892384) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8264979106917989695528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 107764957872164) (lf 7584211047) (lf 7584211047)) (node (lf 3375485) (lf 127553281785876) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 94568939913232) (lf 846767993437601828) (lf 1597573)) (node (lf 6509830161) (lf 6198808649475800924176) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 8855419032465845207080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723052) (lf 891806191083634730) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 107212853379100) (lf 8707709970787567370278) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 864776894657298456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117661905731730) (lf 8265006131814288850990) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056415) (lf 1044942872669577284) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 864786796906020910) (lf 7305793459875714990136) (lf 1204243)) (node (lf 65424633258007) (lf 119852807913496) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 8265123235300205346880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326245) (lf 747672307484622856) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 1008911876090257472) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 8265069172313467502620) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1044940126038065160) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 7969660049559096819724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 107212048072720) (lf 15570108452) (lf 1409392645)) (node (lf 1315073083908046852) (lf 7895963147455695224848) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14832722061) (lf 1080963977670688822) (lf 14832722061) (lf 14832722061)) (node (lf 2023607) (lf 14967046232) (lf 2023607) (lf 2023607))) (node (node (lf 1206980094371930122) (lf 878304193193394216) (lf 7969822195638356869162) (lf 1206980094371930122)) (node (lf 130303739125901) (lf 1008898681950502936) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426915254355) (lf 7084387493895012302902) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105537) (lf 945866978798223434) (lf 2105537) (lf 2105537))) (node (node (lf 46730922074131) (lf 95668451377198) (lf 7969885255928744820796) (lf 46730922074131)) (node (lf 35737953443865) (lf 6715371533333206204444) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 1008919574550937678) (lf 14832853149) (lf 14832853149)) (node (lf 3162419) (lf 8560036922513145774088) (lf 3162419) (lf 3162419))) (node (node (lf 88521223348365) (lf 1080977171206242382) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151800) (lf 837764099965665320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582760) (lf 1004421473555382284) (lf 131957033582760) (lf 131957033582760)) (node (lf 3318163) (lf 6936804511016068513804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 13087637528) (lf 1062957271447273508) (lf 2617434119)) (node (lf 127005875364007) (lf 7600842263873569800208) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339946054) (lf 1008919577772163150) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1153056760108089528) (lf 860290895269298232) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 11611119757) (lf 92369916493864) (lf 108864268189756) (lf 11611119757)) (node (lf 96218744414351) (lf 927837185984806936) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 8855401025763917086774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375377) (lf 1044950569250971730) (lf 3375377) (lf 3375377))) (node (node (lf 14429642899) (lf 1080963973643788342) (lf 8117540278809540624454) (lf 14429642899)) (node (lf 67623924949035) (lf 963864888726962204) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450695200) (lf 1080981566635507798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506497) (lf 7305739390291907379208) (lf 3506497) (lf 3506497))) (node (node (lf 778273) (lf 1008923975214694486) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 6863008542915004121128) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613)) (node (lf 3342701) (lf 945837291111481364) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1140924421) (lf 13087244312) (lf 97867675353126) (lf 1140924421)) (node (lf 57728185999369) (lf 864770301614358544) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974417) (lf 7084369475098456277038) (lf 1974417) (lf 1974417)) (node (lf 1056891) (lf 1004418178241675324) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 11543412803) (lf 120959835799626) (lf 11745222791)) (node (lf 12416606357) (lf 1080966172666970136) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278219) (lf 8855446063959214129210) (lf 51133398278219) (lf 51133398278219)) (node (lf 3391773) (lf 76974940848136) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107210760) (lf 1080971125435793466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 8264961085922410414108) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 828737104602660872) (lf 1925315) (lf 1925315)) (node (lf 3162443) (lf 7969885227341442498568) (lf 3162443) (lf 3162443))) (node (node (lf 1564827) (lf 131952335093872) (lf 1564827) (lf 1564827)) (node (lf 7047159879) (lf 864783493069537320) (lf 7047159879) (lf 7047159879)) (node (lf 7449731119) (lf 122608834625572) (lf 7449731119) (lf 7449731119)) (node (lf 3473789) (lf 7969822183543728963604) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597575) (lf 878297594512916496) (lf 1044926379994693668) (lf 1597575)) (node (lf 15100813469) (lf 7084252365015470014480) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 819750801236213806) (lf 13893197963) (lf 13893197963)) (node (lf 16175194349) (lf 12348809272) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 1008892084880695324) (lf 8560280133385698639910) (lf 10403029131)) (node (lf 102815948431499) (lf 981870486713761816) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933972369429) (lf 8265069182209072152622) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958111) (lf 1004413780866187334) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 8560172056890246201400) (lf 5570453523)) (node (lf 101717107859607) (lf 981902372551442456) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1008911877969543232) (lf 68725987057755) (lf 68725987057755)) (node (lf 3424553) (lf 882780298319003656) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 105561438289955) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1080949679992766492) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 860268902083624972) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 972854491231846412) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 1008895936393117712) (lf 891813885987192868) (lf 4630683653)) (node (lf 1315106069256880132) (lf 756683910557270032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613965) (lf 102266124795962) (lf 1613965) (lf 1613965)) (node (lf 2023657) (lf 15570821224) (lf 2023657) (lf 2023657))) (node (node (lf 95117487743115) (lf 927833887449874467) (lf 107764085456946) (lf 95117487743115)) (node (lf 129753983303820) (lf 100067101294616) (lf 129753983303820) (lf 129753983303820)) (node (lf 103366625961301253300994070) (lf 8265006136212335362102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3187075) (lf 990902975072010314) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 864791194952532022) (lf 8560181070686570725444) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 756690504942682140) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 1080981565829988436) (lf 794719) (lf 794719)) (node (lf 3506487) (lf 101164197019656) (lf 3506487) (lf 3506487))) (node (node (lf 103914386137229) (lf 117658683621460) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 963864889532268584) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 81370236092436) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 8560172032700990390284) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 972892974139195428) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 8264925050528321617936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 119858310889556) (lf 16040714443) (lf 16040714443)) (node (lf 8389615675) (lf 1004410481391730744) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 95669054890030) (lf 108864805060676) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1080959575597105176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401685) (lf 7600923351756606799930) (lf 5973401685) (lf 5973401685)) (node (lf 3490065) (lf 990910671653404760) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 878307492936286266) (lf 8707908146763358076998) (lf 963870385950048390)) (node (lf 103916399648939) (lf 94568469987356) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 1080987064193646688) (lf 15101304993) (lf 15101304993)) (node (lf 3227973) (lf 8707691939896383438856) (lf 3227973) (lf 3227973))) (node (node (lf 188431) (lf 117658683932758) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 7896026211044618059816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441399517284) (lf 1044940126843371540) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457393) (lf 91269397528596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2751668233) (lf 878294296783290396) (lf 111061815083046) (lf 2751668233)) (node (lf 128105521160359) (lf 1080943082922999824) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 8855256906177794457646) (lf 50033618231379) (lf 50033618231379)) (node (lf 1007727) (lf 1004411581708681284) (lf 1007727) (lf 1007727))) (node (node (lf 9346855575561) (lf 119859855065178) (lf 120960372670546) (lf 9346855575561)) (node (lf 12685090965) (lf 963875879145439256) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357961242) (lf 7896134310629814681664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 7969624018563054534664) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 927847087293972544) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 837755298235498524) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1004410478170505224) (lf 7315726437) (lf 7315726437)) (node (lf 3293515) (lf 8117513223126915891208) (lf 3293515) (lf 3293515))) (node (node (lf 1564815) (lf 94567663861776) (lf 1564815) (lf 1564815)) (node (lf 5973254153) (lf 8855301938875533361192) (lf 5973254153) (lf 5973254153)) (node (lf 16175194287) (lf 120952655151140) (lf 16175194287) (lf 16175194287)) (node (lf 3383707) (lf 8560172037099036901396) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 79167186206736) (lf 8117513229723985657876) (lf 155655)) (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857080344584) (lf 963862685006069800) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 16040714415) (lf 12819152934) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174032212100) (lf 878301993364799516) (lf 7453286337776762372134) (lf 79174032212100)) (node (lf 127554691580040) (lf 1008885489690476560) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 7896044228741662457902) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105595) (lf 1004418178778546244) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971768328) (lf 11544060028) (lf 129756868477016) (lf 1224996691971768328)) (node (lf 1499191) (lf 113255335444504) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 963875879145603136) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490079) (lf 6789068426640514777096) (lf 3490079) (lf 3490079))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 8043645193033766928412) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1004413776705437704) (lf 6778560549) (lf 6778560549)) (node (lf 3490127) (lf 8560280116893024223240) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597587) (lf 864770297587589136) (lf 12616957988) (lf 1597587)) (node (lf 303139) (lf 774711504548462608) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 1008901985586118702) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332403) (lf 14966882372) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 89620667662364) (lf 108863060230186) (lf 13624369291)) (node (lf 6862972516324592599178) (lf 783718697226534936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076821) (lf 1008901980485746734) (lf 51133264076821) (lf 51133264076821)) (node (lf 8658067553) (lf 1004421477447696454) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 981891932828155950) (lf 7969939296925250109496) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1080983764853276696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 1080977167783460942) (lf 68725987057749) (lf 68725987057749)) (node (lf 3309867) (lf 91268592222216) (lf 3309867) (lf 3309867))) (node (node (lf 85835946946058649289785356) (lf 113262784577614) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 8855419025868775440412) (lf 1581121) (lf 1581121)) (node (lf 7584161893) (lf 860288693293219852) (lf 7584161893) (lf 7584161893)) (node (lf 3473755) (lf 107761535320076) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 107212048400400) (lf 972880879511109668) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 94567664353296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832672909) (lf 105564659679296) (lf 14832672909) (lf 14832672909)) (node (lf 2105561) (lf 882803389875388466) (lf 2105561) (lf 2105561))) (node (node (lf 95117487743109) (lf 981877088682983464) (lf 111063023042616) (lf 95117487743109)) (node (lf 25841409253391) (lf 117659287601176) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415315) (lf 8855364996966898057270) (lf 135804250415315) (lf 135804250415315)) (node (lf 3318163) (lf 1062972121162809418) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 107214598209590) (lf 8707854102468317904964) (lf 1237015)) (node (lf 12953526441) (lf 756690507627036700) (lf 12953526441) (lf 12953526441)) (node (lf 1827035) (lf 1080987063388209236) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 115457848393736) (lf 3506491) (lf 3506491))) (node (node (lf 8117288054694580748428) (lf 123151745450051) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 6862972514117985091624) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059)) (node (lf 3228003) (lf 8560262104693537964044) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355901063) (lf 13086916632) (lf 1044956066809085988) (lf 13355901063)) (node (lf 57727112241189) (lf 7084387473004291375120) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974479) (lf 1080981569856733270) (lf 1974479) (lf 1974479)) (node (lf 138004414546106) (lf 1044940129259290680) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 5301985295) (lf 107214867365946) (lf 127556503011396) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 963870381587218456) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288981) (lf 7896134307331279798330) (lf 6510288981) (lf 6510288981)) (node (lf 3326229) (lf 1044956066809110620) (lf 3326229) (lf 3326229))) (node (node (lf 48929945329673) (lf 963872585778118714) (lf 8560280160873489334360) (lf 48929945329673)) (node (lf 138001260109995) (lf 783712102706954268) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 666607518017028104) (lf 942181) (lf 942181)) (node (lf 3211591) (lf 8560136001704948105224) (lf 3211591) (lf 3211591))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 7600896320263237877800) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957302050988) (lf 1826852) (lf 131957302050988) (lf 131957302050988)) (node (lf 3449251) (lf 115458653700116) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 8707908119275567382548) (lf 1138821)) (node (lf 4362346521) (lf 1008885487810838544) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 8265105207707556298792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 1044926379995160614) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 92368641532036) (lf 927831143905607708) (lf 7453331373773036159014) (lf 92368641532036)) (node (lf 1400875) (lf 783712100156669976) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 7600923345159537033262) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105535) (lf 990899676537126980) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 837765192095219747) (lf 7231970454783723536440) (lf 10805715085)) (node (lf 65424767508519) (lf 1080977167783411736) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675210) (lf 105561438453824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 8117233999950018412552) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 981891934036115520) (lf 14698127515) (lf 14698127515)) (node (lf 106115557073053) (lf 927827290783072284) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040927463) (lf 972852292678778888) (lf 16040927463) (lf 16040927463)) (node (lf 3277139) (lf 81373255860236) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409359877) (lf 927831143100301328) (lf 14093533220) (lf 1409359877)) (node (lf 1368227) (lf 7084306408210998558736) (lf 1368227) (lf 1368227)) (node (lf 1941707) (lf 927841590339813430) (lf 1941707) (lf 1941707)) (node (lf 7986667575) (lf 13556768842) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 819747502097350696) (lf 8117369126630537445418) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 927833887449874456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544200349672429617172) (lf 8855446057362144362542) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8657838145) (lf 1044957722384859206) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 7969876248729490063420) (lf 14161436819)) (node (lf 35737953558569) (lf 131949717749784) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406669852) (lf 8855419053356566134862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3457327) (lf 7305658325498614562824) (lf 3457327) (lf 3457327))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 1080949680798302236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145191) (lf 909832137485139980) (lf 16175145191) (lf 16175145191)) (node (lf 3277149) (lf 120955675049996) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 92363473354776) (lf 972885277557686308) (lf 1105927)) (node (lf 100616656707719) (lf 6715398548333900709904) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 105564660006976) (lf 1695823) (lf 1695823)) (node (lf 1777849) (lf 972875382422962226) (lf 1777849) (lf 1777849))) (node (node (lf 95118293049477) (lf 1008898681950724136) (lf 127555697705016) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 819750793317302296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571270) (lf 1080963973643927606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 990907373118521426) (lf 3244301) (lf 3244301))) (node (node (lf 5838659603) (lf 1008906383028650038) (lf 7969939304621831503942) (lf 5838659603)) (node (lf 1531963) (lf 864785696924631068) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 981902374833176662) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408193) (lf 129751499767816) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615890572) (lf 13087244372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6778691653) (lf 8264925063722461151272) (lf 6778691653) (lf 6778691653)) (node (lf 16846250155) (lf 891794096455729172) (lf 16846250155) (lf 16846250155)) (node (lf 3506539) (lf 828743699055018004) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13745036271623) (lf 123158389325848) (lf 7453250308979743342630) (lf 13745036271623)) (node (lf 31338833158153) (lf 8043645186436697161744) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174932113) (lf 123156846051424) (lf 16174932113) (lf 16174932113)) (node (lf 14020102025499227553852) (lf 1004410481660166204) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892722831) (lf 113262785298510) (lf 127556637229126) (lf 13892722831)) (node (lf 12282388627) (lf 864793387331960856) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 1080966172667183162) (lf 15101272279) (lf 15101272279)) (node (lf 3490073) (lf 1062977070374420584) (lf 3490073) (lf 3490073))) (node (node (lf 84628054144109948558278664) (lf 1008908582051905594) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029082) (lf 7084369465202851627036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 12818907144) (lf 1925351) (lf 1925351)) (node (lf 3424585) (lf 8117450172732132589576) (lf 3424585) (lf 3424585))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 5973270597) (lf 8855274917277769089064) (lf 5973270597) (lf 5973270597)) (node (lf 7584211023) (lf 107758515421220) (lf 7584211023) (lf 7584211023)) (node (lf 3391869) (lf 129752305074196) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 107213927612432) (lf 909818389160312868) (lf 1138823)) (node (lf 6510092321) (lf 774704907478597648) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 8855446054063609479208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 990885382885965866) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 963859940924637212) (lf 8707745999584586399782) (lf 5033271307)) (node (lf 102816082665643) (lf 927827290380009496) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860928987282) (lf 8855301942174068244526) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023663) (lf 1044957722250641476) (lf 2023663) (lf 2023663))) (node (node (lf 1543675923) (lf 878307492130979886) (lf 7748515317645549535288) (lf 1543675923)) (node (lf 65424633159703) (lf 123151745450008) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 8855419045659984740416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 9127100424) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 1008913531800387648) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 927827293467426844) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 9395535884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 963859940119330832) (lf 15838576676) (lf 2483134469)) (node (lf 1315106069458231330) (lf 8043537100045640073232) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15906463885) (lf 100067101868086) (lf 15906463885) (lf 15906463885)) (node (lf 16577781975) (lf 14765514844) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094170578948) (lf 864783491727163427) (lf 8117513241818613563434) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 1080956277062172696) (lf 130304812884109) (lf 130304812884109)) (node (lf 65426781003847) (lf 837769591886659638) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248952513) (lf 1004418179181199434) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 107214061666350) (lf 8117459208518689669180) (lf 46731190542357)) (node (lf 1405158271937331240) (lf 6862945485923151052828) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101304989) (lf 1080977168588996686) (lf 15101304989) (lf 15101304989)) (node (lf 3227955) (lf 8707610875103090622472) (lf 3227955) (lf 3227955))) (node (node (lf 103914654638229) (lf 1080977173353726030) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545760) (lf 864785697729937448) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 990896930777956364) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 7969822179145682452492) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 95668450738200) (lf 972886377069330468) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 783705505637187600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339945998) (lf 1080977171810222158) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056315) (lf 846777891391242296) (lf 2056315) (lf 2056315))) (node (node (lf 6346382602072256233604) (lf 107213659013160) (lf 118759872987196) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 95663149137944) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 8265123229802647207990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408145) (lf 1044957723190165586) (lf 3408145) (lf 3408145))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 8560262136579375169606) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 981879287236476956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450662432) (lf 8855446081551400173658) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522881) (lf 7748461248061741924360) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 1008923977362178134) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 7084369471799921393704) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930667) (lf 972882532805312532) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 972858889278357524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 756690501989851164) (lf 101166210285606) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 8043708236831480463376) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16175079569) (lf 7600878309163263246382) (lf 16175079569) (lf 16175079569)) (node (lf 1056887) (lf 972880879981101116) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 13087637588) (lf 127556905664586) (lf 13892706439)) (node (lf 1515699) (lf 102262903357464) (lf 1515699) (lf 1515699)) (node (lf 67626206978131) (lf 1008908579434659898) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440925) (lf 6789032397843495747592) (lf 3440925) (lf 3440925))) (node (node (lf 84628054252200188107194376) (lf 102265521143866) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 8855256896282189807644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 860290892048072712) (lf 1925283) (lf 1925283)) (node (lf 3195211) (lf 8560181037701221892104) (lf 3195211) (lf 3195211))) (node (node (lf 1826971) (lf 131954482577520) (lf 1826971) (lf 1826971)) (node (lf 5973270537) (lf 7896071247040891846696) (lf 5973270537) (lf 5973270537)) (node (lf 16175194347) (lf 111057050353700) (lf 16175194347) (lf 16175194347)) (node (lf 3506557) (lf 8117396136133673811988) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 819744752043212816) (lf 1062940778772611108) (lf 1204363)) (node (lf 12953329809) (lf 702640712344371216) (lf 12953329809) (lf 12953329809)) (node (lf 15772377291) (lf 837765199745728558) (lf 15772377291) (lf 15772377291)) (node (lf 16175194345) (lf 12819333180) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 1008895937198424092) (lf 8707854085975643488294) (lf 11476770955)) (node (lf 129205167038635) (lf 1008892084880637976) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995625029) (lf 8855364992568851546158) (lf 51132995625029) (lf 51132995625029)) (node (lf 1958079) (lf 945864779774967878) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 95668451049518) (lf 7748524324844804292664) (lf 10134659219)) (node (lf 100617327796375) (lf 1008923970718318616) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1080969472007602240) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162411) (lf 972852292208590856) (lf 3162411) (lf 3162411))) (node (node (lf 33537050976269) (lf 105564056027200) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 85770229153820) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 860280996711710732) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 1044912086343516172) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 972878680487821348) (lf 4630814725)) (node (lf 1368103) (lf 783720902826508304) (lf 1368103) (lf 1368103)) (node (lf 1941725) (lf 1008908582655885370) (lf 1941725) (lf 1941725)) (node (lf 2023641) (lf 15839256684) (lf 2023641) (lf 2023641))) (node (node (lf 95118293049483) (lf 927833887450095656) (lf 127555295051826) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 102266124582936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151126) (lf 8855301946572114755638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 1004423676739420234) (lf 3219847) (lf 3219847))) (node (node (lf 10182981046450943836164) (lf 878307492667850806) (lf 8117513256112264724548) (lf 10182981046450943836164)) (node (lf 1515703) (lf 7895963154052764991516) (lf 1515703) (lf 1515703)) (node (lf 778331) (lf 117656066375764) (lf 778331) (lf 778331)) (node (lf 3277113) (lf 103363220307976) (lf 3277113) (lf 3277113))) (node (node (lf 121506572181645) (lf 117653516222531) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1008900885806055464) (lf 581699) (lf 581699)) (node (lf 109412288176133265261412394) (lf 12819005460) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 7969885229540465754124) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 105564055535640) (lf 990907372917112868) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 123156845822036) (lf 16040714439) (lf 16040714439)) (node (lf 8255135803) (lf 891817741928415288) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 107214062059566) (lf 111063828348996) (lf 3154255887)) (node (lf 1071961176664227982) (lf 95665833492504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106603545) (lf 864793388674187322) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522833) (lf 1004423677678944344) (lf 3522833) (lf 3522833))) (node (node (lf 31337759301653) (lf 927843788759089210) (lf 8117540281008563880010) (lf 31337759301653)) (node (lf 103916399583387) (lf 6715398554930970476572) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272225) (lf 105012756471820) (lf 15101272225) (lf 15101272225)) (node (lf 3260741) (lf 7231970428395444469768) (lf 3260741) (lf 3260741))) (node (node (lf 516119) (lf 117660831416406) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 8264961092519480180776) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 1044916484390510612) (lf 16175177963) (lf 16175177963)) (node (lf 3482023) (lf 101165002326036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79790579942186610048679940) (lf 94568940011548) (lf 118758396592166) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 79173159387152) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834460741651) (lf 819750798014988334) (lf 47834460741651) (lf 47834460741651)) (node (lf 1007711) (lf 909834883244310596) (lf 1007711) (lf 1007711))) (node (node (lf 10035172900632860393480) (lf 123156846370912) (lf 127557442535506) (lf 10035172900632860393480)) (node (lf 1548473) (lf 981890277923356696) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357895706) (lf 8043708263219759530048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359007) (lf 8117197971152999383048) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 927847081589628992) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 8264979100320919928860) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 891817738707189768) (lf 7047258181) (lf 7047258181)) (node (lf 3342667) (lf 8560235080896750436360) (lf 3342667) (lf 3342667))) (node (node (lf 1826959) (lf 783705503086870544) (lf 1826959) (lf 1826959)) (node (lf 7046995977) (lf 864783495753891880) (lf 7046995977) (lf 7046995977)) (node (lf 16040943823) (lf 122610311200804) (lf 16040943823) (lf 16040943823)) (node (lf 3408255) (lf 8707745989688981749780) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155659) (lf 79169333690384) (lf 8117540251321749930004) (lf 155659)) (node (lf 4362346525) (lf 79170474541072) (lf 4362346525) (lf 4362346525)) (node (lf 1477237858288320520) (lf 1008898681950863400) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 8855513644349823500462) (lf 882796792805621798) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 756683911430455428) (lf 837759151358033948) (lf 8560118003799113007142) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 1080943083728535568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 8264979110216524578862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105591) (lf 972885284470063172) (lf 2105591) (lf 2105591))) (node (node (lf 9731956877) (lf 13087637628) (lf 127558113624156) (lf 9731956877)) (node (lf 31339772796967) (lf 963883575726948376) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 981890277923520576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522847) (lf 6936642379230459625480) (lf 3522847) (lf 3522847))) (node (node (lf 10537361555) (lf 981890277923356707) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 8265006121918684200988) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274567) (lf 945860934235734024) (lf 7047274567) (lf 7047274567)) (node (lf 3539279) (lf 8707854069482969071624) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 13153894436) (lf 7158066364012550996100)) (node (lf 319523) (lf 6420223621556246741008) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 1080959579624177710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 13289119814) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 107212853706780) (lf 111062083518506) (lf 13624500363)) (node (lf 8633913991695816810658) (lf 819747494782369816) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 1080959575597416494) (lf 48933972254741) (lf 48933972254741)) (node (lf 8658067521) (lf 990900776048754758) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 1008901980485435427) (lf 8117540271112959230008) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 119855089664024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 8265105228598277226574) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326251) (lf 6789149491433807593480) (lf 3326251) (lf 3326251))) (node (node (lf 85837127537679366701088780) (lf 963883580894396494) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 981870488995971100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454227497) (lf 1004410478438940684) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490139) (lf 108861046964236) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 89620666875928) (lf 1044938474622779428) (lf 13221601413)) (node (lf 100617059377319) (lf 1008900884195442704) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906414733) (lf 963875884916981824) (lf 15906414733) (lf 15906414733)) (node (lf 2105529) (lf 891810589130145842) (lf 2105529) (lf 2105529))) (node (node (lf 95118293082253) (lf 981891932425502760) (lf 115461069619256) (lf 95118293082253)) (node (lf 61026049810471) (lf 123156845821976) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 927841587118587958) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 972892981051457618) (lf 3227913) (lf 3227913))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 8707908145663846449220) (lf 3691192343)) (node (lf 1581241) (lf 783720903631814684) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 123153624596564) (lf 1827031) (lf 1827031)) (node (lf 3522875) (lf 118756383326216) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939732) (lf 123158389325908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 7084333443002902364200) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 8707836057283482812428) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 1062977062656868388) (lf 13356032135)) (node (lf 31338833174537) (lf 837748703850086416) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695889) (lf 1008926174841929818) (lf 1695889) (lf 1695889)) (node (lf 68727732019261) (lf 1044936275599810616) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956875) (lf 105564660326464) (lf 129755526299716) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1008906378532012056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332287332377) (lf 8265069188806141919290) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375385) (lf 1044957723861254236) (lf 3375385) (lf 3375385))) (node (node (lf 48932092846101) (lf 963877535123947578) (lf 8707854113463434182744) (lf 48932092846101)) (node (lf 138001260044443) (lf 8264925057125391384604) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 105012487553032) (lf 942183) (lf 942183)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975))) (node (node (lf 1319063) (lf 119857707188314) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 837761895305265192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 105015708942372) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 118757188632596) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 11140382756) (lf 1204357)) (node (lf 6509830169) (lf 1080943082922508304) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 963862687556223016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 12819185706) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1138699) (lf 927848736091652124) (lf 8117414160427787976742) (lf 1138699)) (node (lf 32438747488267) (lf 819740897712504856) (lf 32438747488267) (lf 32438747488267)) (node (lf 119861130453186) (lf 864786791604420654) (lf 119861130453186) (lf 119861130453186)) (node (lf 2056439) (lf 1004423676336767044) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 837765199141748782) (lf 7305757431078695960632) (lf 10805715081)) (node (lf 30239992635415) (lf 113258019799064) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 8265105220901695832128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260709) (lf 8559955857719852957704) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 1008911876090232867) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 7896134290838605381660) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 1004421473286946824) (lf 16577798375) (lf 16577798375)) (node (lf 3293523) (lf 6789068428839538032652) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483101701) (lf 927848735286345744) (lf 14496235556) (lf 2483101701)) (node (lf 1400995) (lf 7600815242275805528080) (lf 1400995) (lf 1400995)) (node (lf 1663117) (lf 100067101540406) (lf 1663117) (lf 1663117)) (node (lf 2023655) (lf 14966931530) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559941) (lf 878301994170105896) (lf 7231952432688632627242) (lf 15944059559941)) (node (lf 103915460059277) (lf 92364614205464) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 1008901982364893230) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 1062958370959122502) (lf 2105585) (lf 2105585))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 8560172059089269456956) (lf 1220629)) (node (lf 35737953558553) (lf 774711505353768988) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 981897976786665550) (lf 15101305051) (lf 15101305051)) (node (lf 3506479) (lf 7748380183268449107976) (lf 3506479) (lf 3506479))) (node (node (lf 121506572230805) (lf 1008919577168183374) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 783720904437121064) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257833) (lf 945860934504169484) (lf 15638257833) (lf 15638257833)) (node (lf 3293533) (lf 127552744914956) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2617319431) (lf 107213658325016) (lf 990899676335603748) (lf 2617319431)) (node (lf 127005875314855) (lf 6862972500923845558288) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 113261241073742) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248887001) (lf 1004423675128807474) (lf 17248887001) (lf 17248887001))) (node (node (lf 10537246853) (lf 1008913530189774888) (lf 129754720993336) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 837765192095219736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191327264458147414166) (lf 100063880314934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 1004423677276291154) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 8117513257211776352326) (lf 5838921751)) (node (lf 33539064487979) (lf 927836091707932700) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 8855446079352376918102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440961) (lf 6936804508817045258248) (lf 3440961) (lf 3440961))) (node (node (lf 270359) (lf 981902377450422358) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8855220874082240544808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 882786895388770324) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541129293831) (lf 131952334995480) (lf 8117333095634495160358) (lf 22541129293831)) (node (lf 57728185999397) (lf 8265006115321614434320) (lf 57728185999397) (lf 57728185999397)) (node (lf 1974497) (lf 131952939073648) (lf 1974497) (lf 1974497)) (node (lf 14020102025499227422780) (lf 891816086688284732) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745222795) (lf 11543412771) (lf 129755660517446) (lf 11745222795)) (node (lf 837769598262853778) (lf 963872580610506776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15034163414) (lf 102262903570490) (lf 15034163414) (lf 15034163414)) (node (lf 3522841) (lf 5460866824533992112136) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252200188107210772) (lf 1008913531397734458) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 7600878299267658596380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 9127583752) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 8560172030501967134728) (lf 3457353) (lf 3457353))) (node (node (lf 1269911) (lf 123156242071648) (lf 1269911) (lf 1269911)) (node (lf 7047012421) (lf 837761897989619752) (lf 7047012421) (lf 7047012421)) (node (lf 7584210991) (lf 122608700391460) (lf 7584210991) (lf 7584210991)) (node (lf 3416479) (lf 7231952420594004721684) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 972868784883023908) (lf 1204359)) (node (lf 10805813393) (lf 6420169578360718196752) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 1008898683830009896) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200706664) (lf 12819251250) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 981874339434151964) (lf 7748542329347709157414) (lf 5033517067)) (node (lf 96218878664843) (lf 85767544340504) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133264076883) (lf 864786794288775214) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023647) (lf 1062957271447494724) (lf 2023647) (lf 2023647))) (node (node (lf 3422724115) (lf 927837185984806947) (lf 7969876246530466807864) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 131948912214040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 981890280205271104) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 828737101985251336) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 981870486714220572) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1044957718224109576) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 882782497342259212) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 972875381952888868) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 8264898028930557345808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810629) (lf 864793394579767354) (lf 1810629) (lf 1810629)) (node (lf 16577781943) (lf 14764728412) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930116) (lf 864783498371137576) (lf 101167015591986) (lf 1206980094371930116)) (node (lf 103365704237196) (lf 92367298560024) (lf 103365704237196) (lf 103365704237196)) (node (lf 47834326425623) (lf 8855274924974350483510) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 972888576562495562) (lf 17248821441) (lf 17248821441))) (node (node (lf 46730922074117) (lf 837769597188259894) (lf 8560181066288524214332) (lf 46730922074117)) (node (lf 1405154423445192728) (lf 7084306414808068325404) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123160135155868) (lf 981902372551442516) (lf 123160135155868) (lf 123160135155868)) (node (lf 3277107) (lf 93467615510536) (lf 3277107) (lf 3277107))) (node (node (lf 121506840682645) (lf 113260637421646) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 927836092513239080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 1044940126306500620) (lf 7315742795) (lf 7315742795)) (node (lf 3408225) (lf 7305793435686459179020) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 107214061027352) (lf 1044943972181000228) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 7895990169053459496976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339913230) (lf 113261241401422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389615731) (lf 882810542673657912) (lf 8389615731) (lf 8389615731))) (node (node (lf 1171471) (lf 95669054717987) (lf 120958896275516) (lf 1171471)) (node (lf 855780147877691534) (lf 963865983540641816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 8855446061760190873654) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 1062964968028889170) (lf 3440913) (lf 3440913))) (node (node (lf 14429642887) (lf 107214598537270) (lf 8560280150977884684358) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 1008900885000749084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305049) (lf 1008926171620704346) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 8117396129536604045320) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 1080981569252753494) (lf 221199) (lf 221199)) (node (lf 5302181895) (lf 7600878305864728363048) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930661) (lf 972858889748545556) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375473) (lf 990873288056274964) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1677860873) (lf 756694358065217564) (lf 103365233573926) (lf 1677860873)) (node (lf 10920940896786378440712) (lf 981863889644453904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131956429406352) (lf 819750795330633774) (lf 131956429406352) (lf 131956429406352)) (node (lf 1056879) (lf 990895278490615868) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 117659288232022) (lf 129755928952906) (lf 13892968591)) (node (lf 1548467) (lf 927847081589604376) (lf 1548467) (lf 1548467)) (node (lf 50033349713947) (lf 1080966173472718906) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 6936606350433440595976) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 107214866972730) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 846751503112175624) (lf 1597603) (lf 1597603)) (node (lf 3244363) (lf 8117477194329896861704) (lf 3244363) (lf 3244363))) (node (node (lf 1237135) (lf 702640708586242064) (lf 1237135) (lf 1237135)) (node (lf 7047012361) (lf 8043645199630836695080) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 115455096930340) (lf 16175194343) (lf 16175194343)) (node (lf 3539325) (lf 7748515297854340235284) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335435) (lf 878301992559493136) (lf 11408850980) (lf 1335435)) (node (lf 15100813457) (lf 8043483056850111528976) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 864786797510000686) (lf 14698504331) (lf 14698504331)) (node (lf 16175177961) (lf 12617244732) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624254603) (lf 1008913529384468508) (lf 8707908129171172032550) (lf 13624254603)) (node (lf 129204227498123) (lf 1080949679992307736) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 927837189072076846) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445859000902036996286) (lf 1004418178912763974) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403094675) (lf 107214061338670) (lf 7969885253729721565240) (lf 10403094675)) (node (lf 135801968418983) (lf 1080981565829988376) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 963883575726997582) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195179) (lf 990866690986508296) (lf 3195179) (lf 3195179))) (node (node (lf 51129237020685) (lf 105561438314560) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 12818939916) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539287) (lf 93467883945996) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9463472261) (lf 1080953530431176720) (lf 990893079265738788) (lf 9463472261)) (node (lf 30239724216359) (lf 819749699845537808) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810573) (lf 1080966176693944378) (lf 1810573) (lf 1810573)) (node (lf 2023609) (lf 15838576735) (lf 2023609) (lf 2023609))) (node (node (lf 10537246859) (lf 927848736896958504) (lf 103366441533496) (lf 10537246859)) (node (lf 1062952877763674252) (lf 105564659515416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215052822) (lf 864791192335286326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227907) (lf 1044946171204460618) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 927841589735833654) (lf 8707809066472044118084) (lf 10537312403)) (node (lf 106115288719529) (lf 8043537106642709839900) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 1008926169741606996) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 107761266884616) (lf 3359035) (lf 3359035))) (node (node (lf 121508719730837) (lf 117660831105108) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 1080958479844114472) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 9932890132) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 8560181039900245147660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 107215269134360) (lf 990910671452045348) (lf 11208351879)) (node (lf 1384489) (lf 783705508321542160) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 131952938975316) (lf 13893165199) (lf 13893165199)) (node (lf 16846250203) (lf 891813887665029176) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 100067102187574) (lf 115461874925636) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 837769590141796376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288983) (lf 8265006138411358617658) (lf 6510288983) (lf 6510288983)) (node (lf 3178773) (lf 1044953867785855064) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 927848738104918074) (lf 8560262138778398425162) (lf 48929945346069)) (node (lf 138001394393259) (lf 6862972507520915324956) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005191840) (lf 127558314950719) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293509) (lf 7305757404690416893960) (lf 3293509) (lf 3293509))) (node (node (lf 778263) (lf 1008926174237950042) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 8855256902879259574312) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057873069) (lf 1044957719029415956) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506545) (lf 103364025614356) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454791) (lf 107213927710748) (lf 120957419880486) (lf 92918464454791)) (node (lf 128105521160329) (lf 963849493416689680) (lf 128105521160329) (lf 128105521160329)) (node (lf 63228026200147) (lf 7084387489496965791790) (lf 63228026200147) (lf 63228026200147)) (node (lf 974959) (lf 1004413780731969604) (lf 974959) (lf 974959))) (node (node (lf 1224988445433233416) (lf 123158389948512) (lf 129756465823826) (lf 1224988445433233416)) (node (lf 1515669) (lf 1008911876090232856) (lf 1515669) (lf 1515669)) (node (lf 121510733439179) (lf 8265069192104676802624) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408159) (lf 8707493781512778776584) (lf 3408159) (lf 3408159))) (node (node (lf 6107127827) (lf 927848738507571264) (lf 6107127827) (lf 6107127827)) (node (lf 106115557187757) (lf 8855274910680699322396) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 891787499385962504) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 8117540244724680163336) (lf 3359055) (lf 3359055))) (node (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047159817) (lf 927833887852838952) (lf 7047159817) (lf 7047159817)) (node (lf 16040943791) (lf 127556167467044) (lf 16040943791) (lf 16040943791)) (node (lf 3473791) (lf 7969885233938512265236) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p32006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd6227dc53d09f512f629f84bc898314fc26044bb8a7e12ea25fc53f097d114e2a0845288af150422b440f877e103a209c3bf082510361df840c89130f0424445518a7615422a6c53b0a99153e29d854ea00b129c8025223842a488a1e8c3c307a10ee611083b8a40b08b49025211845e4842905c3c9241548de10991dca3831ab48e0517f8b7645fa914c583235146fe1cb91be811b0e8c04642d987460b6216fc3a305bd11862a48460854b08bc15242a9845e0aa2153c22f054d14362a2850c884f0f1c213432387420c8a193c3a1064d0ca61d08328891f0f242474371873e0dc21b5c39f06d50da61cf836884b708b412d4257845a095a12ec22d04b90aae11782aa89230f242484255845a09521f4c3c507d113562a384d489a7151c26944d18a8e1342190c3a106410c961d08324a2fb0e7c8be42ef84620bba156c22f05590fae1e283ea87cf0f141f343e3878a0f8a1f2c3c507c912561e48494899b151c26644cf8a8e133a1d9c39d07650ed61ce83b487630e741d8455f8a86157a28ac5450a2914462a285108a1f151428745138a8a144a907c3c52451480e1e49202a3df08bc8f745778aee483a8d0c547234146ae1d091aa84f708b413d523582de48ce3dc86e98fca1ba216dc25504b6165c16d46ff8dfe078a38dc7e50e351e763df879c8e731f9439c52318bf61882917c29506d148b603a8f3aa45708641db522980ce16741f5522781e603bc01352258ade006c12c52238a761ab42a852219fd2435c0ce8faca4371ab42738527026a3c1c8e8921a951f0ccc1968a8e89270f24249521f8a4e412a90ec3a301d6023290dc20706ea48660bd81a8a42f065407381fea4270824827c7c103521bee3ab86faa09708549094fd3830a197423d84fa9ec73f4c8258fcf093e413a2aac53b0aa90f4602183d08bef17dc2fa85789e0f14ec10485270aa13bde77b8f070342068c7774f079e1a067477e4ef79e0e3bdc0cf8f62a42b062405e81c2892704b424952138a761ab42a891c3075948461e385cf0af1483e2b7801b04b50db61cf836ca41b16e4049856b05221f24393c7490e4d482e0918494a413004c00d8082a40f481c24e84972099481e82d84a32095481602d825aa40715142a3848ea403166c2cb869ea3ff0a541b542e784560b9a82ec49b09423daa7ebc3c90246124a7e9d05d1fa612747eb505d8952128482e51fd8792124a364c7b30d9147ee45f8863066625fa8fcc041011147de1938155011147d61e2859107cd1e36116859304ad1ca63c68728a3e70374167436f873e0dba8f8c18b039147be2e780a705550b761d182dca2ab0e7410c83b0a2870b6489cc6030bfe15e27dac22901260a4a7c9cf9322860fdc89c4f9387fa0fc48aa4f8f9f2605a40b28f8e9f273ed40b18f9287731adc1dc51ed8e3a1b2a8f5cfdd1e76059486451e98d1e1a1432951e78d4619ba8c9c3bf0b76464c8bf51e5806e1d7a8bfc229012e0a4a3afc581079d1c863d9875e8dc71ecc37146e58e921b9238cc56d0cc91b662ce917e8c570e7435b82210769052e10986a90a7617bc1cd80dd069a1ed43dd87fb0fba1bf439487f90db21f6c8f082cf0202040c3098615051a16240278093005616e42bd82930e4a1c843d987e30d861f1438c80090ad6090c0a5862b03c61a0c0bb865506dd478e35b8221076d47862f7839b01ba0b328efc6a70755477629d86a90aa5476e10e83b6a3b3160c2dc8229012646a4148871d0e11475e04b82908e671f9c39951c1872a47028eac547230a009c0c381fea3a71fec39451d18f6e1bce3f786f2a39f1e343bf4259845a09628bfc22d22fd47361ce86b306820ee28e5c39d077147262f78614a38f17bc11f82cea38b14ec10a91c10aa6470e3a987bd8f7e1ef28e0c215075d46fe32e818506ad46f61cf86610bea1a7a0e6c545073e198c34f41cb839607940e642398afe08e28ddc7d10e1946e63ca87fb0dcd08d61128234a35308948d451b78b6e17628dac5b90bb146ce06a81ad036607fa8d8c3ef222d46be3ad87d18fc61f428d6c43f1f6946ae31c8159064908ee112823a8ee71dcc3f38758a35300d411d51a7802a003404251a5802a00348d1c10b0109468631c815909a1467e10481e30aa21bf43fd87b48dab040c3f687ef0da91b8638787d50dc146763b987e70d95466e31d86430d3d46660f481e705ba1a54193408d8bf60b72045c08d0016022a18dc6410c9e1a7a13dc59304f60c6c031825aa32f16dc2ed411d823e04740ff519587460b6a3e5c5490c0a11823c6c7fb0fad1d8e3f387728d771aec3b1471d8fce1c72360c6c10f191af635e87ca8e6f1b0439b47658d7a1d923c5c7770fc61e2a8c9c41123231b1439247e98bb61dee3b987e70f9d1c7e351861485af0e8c16b46c58d8a1dea38bc7170fd21c7a38ac7e70e29463e1e183d08e6b1cd48c6c7e30e41462e08291898f76461e3ee86d8a30b054c0ab8026a30705540a88026876f0e741db518181ba040a8bfc06704b545f61c08219076d0eb61ca83aca2f701fc0408026a2f3079c0f781c8a2ef08b400d856f04b945d60f481f103913dce1f783fd07f23dca11bc225046d45ce346868503160db28b8c05f00c607fa802c499094640128b7d16d22de00ac0178f8aa2df45b478080351ddd45b6016803300723bc28b5c2150755) (ReplayFast.packedGroup 6 0x4d6e32c8670a67f4cfc0d45359808202129abc15106414d563c187baa6a7034c1c391f0a6a3034c0e1534d8a4a083c9a6534f82b2134a9a6c4e725434a842a852838d4a4a0a9a5c3c9078e143a9a4c0f705b94d1e20f81950a254c2e2f686d30db61dfc3ef930aa58f4b1c3c047878e021e1a9a2c06b020549069208102a6870cfc8e586870d124cca9a0d29103554cfe37c8744a67b4a44337533b808a035299cc07523e54cde14b9194a66b0e5c39f86c306ae051417083248d8b115c22a85870d8a104a999c24705ba07dc19353318b3a019c1f452d586fe4b52997c295247b03dc91e532d8da21d82392c0090e494cae035823d2653168414453278cc20a741b75325808246cc0135323a3fe1542980c6e90e9e0eba783c20909ce04d49808f06a643063429881c8a63f085492d41a7826a069a98ec7a30f6d4c6e03a8102a6330eb40d593178df21d4a96dc53523e14b5696d8295076e07940f492d4a52b1a4494a4189830e06248bd51d581864752987c17b261d4c562f791c70e52184a989c1870312009a988c5d305814c3e1bc92d0a61b051c0b9530b88ae0fcc30a5309831a0722983c5a900f248ba982d2b902054c0e2aa9301a46605d297fc5f308a94bf610c870b8d6a0eda166c5f305991af635e870aa5f71d4c3de8554a5af062c96b46c58d8a1c1297cc03701694bde06982bca5eb017404252f38b9a0ab2978c66106dd4bbe14692ed8ba60af2975c37b0d4e0eb2974c7b925cf1db420352e5840a4b7c951c37925454b8e06e8100a5c3181494a52df8a524b763528552a5b70a54342868906de07c494a52d98f761f6c8c387b523a603742f791c90fc609ac08152d7852a4b5694a92d38d220dba968c65b06b14b3e2e282a6a59b1a9c965c3ad0ce24b263ea874c8edf1dbc3dd52c78f3212fa962c077020549ce0c69272a587493c30952c18ba6112a95fc21300ee13ac95ec555246605ca906c6a9241a48da949c6ab25254aee16b82dd0bfe0aaa95cc6e90dad4ade3898760a56b01dc2758105256746242aa52b1a3a61b4a957c3ab255b1bb40b952aba3060c9a954c0e508ad031633185148177031405d8026a54f0f5431692a5829e12fa951c65b0a521a94950c7b70faa19ba94fc0df08ae0fdc30a529d81ba4a6e1d6926502014a662f79292a52f03ac94ac29523294a4e93487e10c254a4637d87f6a51f061432e8358a51b0ab415d528b851a0aea944c05b04b14a1e20b850ea50b0aa41b85283a41a154a940c59304b149fe0c68512a4fb17b422a527b80f2040a93cc17d0a4649de32c84fca4eb037c2f6810304e21852939c4170a2549c62c1922924df46ec2ed525fa4be1152936c1970cc6144a33bc1350351185e0b686ef0f51184630b86770c2149ae1048552a4d3081c933c6ab0759499636d8752a4c703ac8ca52618d5a0eb292fc40b089549768e881aaa4b71ab41d69259a386154a92bc5ed249e185292ac7db0c29494e2f683d508ad1f863aa87e0a4a31ae43ac524fa4861552376c6ed0ea549361ea8406a49705f432c924988f613ea923c5ed0c2949162a992438f7a1f7a920c77f0da548fe2fd9194a47b18148ca523b8be60b3a91cc5d3057548be08191990c291b06360875ca42f196427d520d8ce247fe3ea87b6a3ef48dc8f9d18902051c9e135903287730e741dc47078e4e1c1a8efc14902dd475e36187b4a38b08648e551b380ae01640ff518ba31648da8cfc1e30f8d466636e87e0a327037c081516b8d4a14a42a851438bf60b627e9c7470f81052e1cf814a900701148d94801845248323ffc53b233d0b6e11682da8ffb0e848fb47fb8746450a3fcc39523891fbe1cf922e8fdb151490b47e78a7a3f4a3f2c09723251f8e1cd91f28fbb0e8c8ff47bf872a477a3afc3bb0ebd1ece2dd91d68f4f07ac8cc4239844a08e2171c22b05c508ce1128232875f0e541d742cd87360b32149c22905250a461148290882b0efc20a4757842246022a9c53b0aa50c661cc83188487089c1214241844e0902122c22704890b3e1cd82ce85930e6c1644411877e104218bc399062d0d561cb835485a30e6c16842cb87360b2a174c22b05d10b9611582e487b70e548b543ab872a0eaa1d4c39507510e9e1ca83a6879f0eec1e743bd877a0f6a242c3c10909122e1e0848a890f0f0424344fd8a7a13f222ac54108a913e629e84f88e031d5c38047558eae1d523a3c7570e8d1cc63ab87308ddf1d5c37746dd8eae1b720f1c7bf03c51be63df86f88f0b1efc3c247498f7e1e9a36dc7bf0db51bb63df86ec8e271d2438946d18e921b42004c7b300111ebe3d987ae8d9f1ecc367478f8f661e3a3edc7dd0fb51e0e3ee87828edf1f743b7472d8fba1cb23c9c7e50f251e663f287988edb1f943b647d58fde1fb23d1c7ef0f451e463f787908e831fbc3a047c58ff61f12361c7fb0d851e863fd87a08f2b1fec3ca477f8ff61dfa39fc7fb0e7d1eb63ea87ac8e7b1f5439e47778fc61dda366c7e30d991f0e3f387c28d731f9c35c47898fce1e22341c7ff0d051f3640186828f931ff434147c790021a0a3e2c7f90d0516f63e685bc8ad71f142b547c38f8615aa383c7c90ad51c163e3856a83c71c140f147038e06078a380c70703c51bf638081e28d871bf40f140098d86002235fc6bf00111ae635c800886af0e5c1ab4359872e)) (q (ReplayFast.packedGroup 6 0x7046d18d9b022e00246ce82fd1b4a0c1c13082370e121c5439982e70ace189c1218daf009a01546d480531b62129c0b38ae280a70e7c1d184c307d247f42b6801d0559002608b8d5d0b0a00f41dd8241056a35f4113839f07260e841d1839d060e098465a8c771972395c11b8351058a0a3c1c7871100122dc46678053040e105697586c30e95090608b8585007a128425484a71b5e36d46d88241056b0bf46d242419afa0c1c13082370e121c54399876305ce0b8c2b485670482090c147804d00aa36a426183e5091e113427884ff082a36b20e0ce1727ee39840e08dbd094e38ec3248e30838336f408b84a9056a070471a42b59afa09942c2803d046e1c24399839f073a0ad41c84bd5840e4c6215ac5a106e61a7434682b50c422f5417e8e1897ab35f411e83a1073a0cac183828305c62f545998bdf06a2081c35593189cc3383c15793d49caf0e846174489823612226f5c585007a08ea244c6270911376e6f1813b1bb6388219bc307066d376e18193f71b7a129c3268e309bab00f49fa4dc5807e4f92620c37b188136de2e982b89b2706ec6b0c12302851b8e2dc85da827704ec6f146df86f23372364c6b90dbd04ee9f08d7d0d9237ac2c28e8105ea0be472b8dc504c200e4a0793bd0e221b8c09d849b1d0d04ee09d81671d0d1b26710940d1ac21b246de8db727c23b442508119007a35f41cf83a105ea0bbc732800f002e098411b87110dc604ec0b180851b2536de01e93e11baa0f3c3b0871305ea00f46db82369bab129c25086491d8d374601e93e69b6f505c6be4d87879e46bc2ec46c99c4250346b08e610d92376c9f08dd11afa098401e82370e221c841e784990c923752364cd7d1cc2098407c8e21007a35849f082370e221b24a0c8db727fa12840858d86a7fb35f401e93fca81f044ca074db79afa00f413082370e221b8c9f08db71b5e0464250813b02ce19246d84e619c42358473082f51b49398608582f51cca35c41fd86491cc15066027816300f9505e1308e18a7fb09849f3d3e7046d372e6be823d0501358617c8d609ac7042c0454d619c4235846cd8dcb07fa358a6e5c03f07de4f946e54d619c4235f42d0823d073e0e849fe83fd05de3584007801705ea0a0c04453fd807a35f4132823927c24ff4a07800f002e0bd4a0b83fd1b0d505e2d08d7d047a042c1418086a7fb1c4439093f989420f3a9f3d3e70e2146ee04a84f30825389e11a8e05a37617626bece2708764fe46be8de31c0a097c13893fca7f335f4a0b8de30afe08dc38487110e1a1d8c36787d12832389ca0b8de31afa15fc6cf8429086e38ac71a91970b6e4fe2a0cce3d0872389e7138e20a7fb4f2c6b64e279afa38149fe83ef1c4d505e6f18035007a367c21d8e20a34700fc8d154158e6a08daa09c095082135f66be8e3aa8230d3c0014ea180b64d626bec3a11c0a0e8c2c9825d0016463c6be4a3f865e28fa6c5c39f07463a426bece211b1635f47024d8b9c0a4ff41f883fb0c923a826bec3a107461e3413e93fd1afa0fb46c54e878c923a1aa07c39f07420bba6c5c6491b153a4616082b70b8a0ab26f5ce910afe15f46f54e919d2216146ff540d873e0e8409082eea817042c9ac46bd84ba016c14545ab846a1af42d55409812602c2a03c56d04b950162e780a70559500e0178238a80316ec20853ff8a8203940f153fd87420e8c9fdc59d00ce09729fcc09526fa02d29fbc03d0b0a4fd61e787610e2608ea9f9c09527c54fc61a48282a7df130c9f6c05d07d14fae04b85bb08254fa604a80b499df0dd41bd8ceea7cf1c841e753e580ba468a9f1c7110d9e02d29f0c39f07424f7e09682eea7bb02ac94547cd84661cd69eb80b08007000400182930e6a0ba2398c5ef05961cc43e653db86920a029eac39f07464f529ecc09301693ed62dc8fb4a7af1b3438653d5813a0a929e9c03902761b8411b53d189863f5a9e7c59107d14f36024918ea7970e841d193c980b609529e3c5ef0c254f161cb865b0f894d460f481f126a14a6e355821125354f0e117822d05b14f0635785b10c414efe32d8670a66f009c9139336a77b00e411953bba32a0b7414c824b0af14bfe07292fea7731a1c34a8620a76f032410b81c8a76b065c3318510a5431a949505303841e01dc98153b381ce03a401353b18d624ea2932d265075d4ebe0bd93ad8cb60d5a9d5c6a50a36154a9d4c21b0abd4e9e35693a2a74b0e341db53a3842615529d0c62d029e0c6295dc21d236145f616e92bb0d1245f29cfc7410f914e7610e9394a73743b41f890e4a73314a4605539784da40ca9cac34722514e4e79d90cd04e2408a9c8d183004e0bb4192538f8fb61bda9c6c5230a42351a92ed25d0aa146c61a291298d66472a88fd1292362447a9c5c15909a94af610792bca713146c55053878cb24a0a9c2c20f02e5049e095812703fd4e0e2d48406a70301040a1537f801a0054044537d8a46104a9bdc18b070a070a9bcc6590a3e479a9bbc39f031607fa9bac18b06dd4dce03b930ca6e31494273904aa6df091c16f41b5836a04729b6c35926d71d043a65261842a49829b4c21123c21aac8e9874b075d4d9e079825105b9057e109853b02061b4c8c386c30f76057c2aa5365807e03529b1c53b09c205248eb8554a69318149a4536185ae07dc194535f80ee05ca9aec5cd0555) (ReplayFast.packedGroup 6 0x495610892e2a497084c92d52438a42492a8e3c39b238d48d635a91ca9d2b055474a41c1807a0702906c379275d479610392eaa35f086c99051a984124b7a8cbc53324e5462e1dd91e48f6708a43d943db8d5a0f6a776c34507213b9e7738eed12ea0dd44524eed86ee0dec4434ee792b226741bc88889bab16142548dd49dc3024c2dc82909dbb18e49a7458f8b1a163c34f433784c20cda76cc52924193b5610c93a49d9f0a5465a4ecb8aa64d5422b4ec580860212760c07b06624e1275ec06507c93ae60f781e703893ad62df85789d5b14cc24a4ea98b2a0f9a74dc06103fd3a5612683269d1f09cc9cb4e8189ca13ac5034e699cd2351c2748b2a9cd313942758b189ccb085c07481fe9cc30bcc17881c69c9f35f413282611cc9392e6be82631ad921a6106816e90cf219c43485789c83081c108820d13ed38be2f680df0ea61d4436d87850fb64a7c0814e298bfa15e23fcc6ad0ff1389606f85ed08ad1ade11086b70abd176617185b7089a12042ec4e0b977201d45224dfd8bda36d26d9c49b094e480c7424d6b841206a25cfc2090355038e06f80e30d9602c2112c22503da07d42d084b31bfa480c7058d6b1b663b2c026812f086e07142d0804d1dba067c2a385450a9210a45cf8eb89c1710ec6fec4b31b7208926f2c05b0109361e6c38b989ad70fcc112cde51ad6150c2a383ff09de08926f2cb1b1c51377e0dd933a9ad7151c2a48d81241e35aa6e0c271280536e61f983ef1d153616109918a89e73b142798ed88be317c45d64d59834602d2026c04d03fa35647738e289ab310a41f78e248be3356428e8d5a809b01346f2843d006a38bc7209229012a17c25cbc3cf0ebf4cb405a45f18a86151438886cf016a066c29b45bd837e150c2a2853689eb17141554489842a1ab41d791c324451206304847687b3037c10992b3020508962a385491c16483c752404d83fa480c6e093cd09023b3c747804d09321222026c1fd1b824f341ec84811d1e00dc2be8095079e1d6411292031d9e0efc026811b05f2393a026c1fd0d7201341f78ea8891312cc76e404d809a151c2a483e4844b08946fe44818902122424e849709663a2a244d2030a86151c74284a309de3b2a240c3d9012a480c24084f31d0a15f401b83cf0ec21b4405a819b0a4614e2241c5c50bc912062a280ab03da07d46dc8e4b172d0f669018eb51d7a39fc2be8037093a0f3c3ac87891bbe0f64244875e87b33af49018eb5093a00dc2be83cf0eb20f042a185470a9213d47308d391a46270c240848301c6361474d858707b21f0c35c85f1012611543c285bc9b0b151c2a483e500ba0ff46c24e619d7a02ac0f681f50a3614745ce8e4b860207226efc0ab258136e62a185451b72350e69f85291a8536e62a185451aaf149c2958d569b2f2e8c2928ba69a9b15fc8d449bd89e612223afc2f91c951d6e9ec932d0ebd07f63ad8e95137a1d6c74a81fd1a9a3b840b283d11b2d35363ad8e9503fa0f446cb864d02c639a23adc5430a8e1d6c6a64b9f89e62e441ea8b9e8d7f1afc3bb82e29abf052410784e10d4a48d42a84b278ee61d7a58dc5470a92366a3adcb270eb526f69e68dde8eb70fb475645398a8615145ce8d430a3a351a25bc5450a92114605385cf084d113e25b84b508a2113c8cf41fd83fa3b84259c5430a8e13ba0fece610eb626f46dc86590a86151458d85370a2e357c34d81fd0a8e07b40fa85390a9212c42598ead241e11ec58a8b050d4a3a0476081c306e619bc3f587c50be60b7456a4ec1887e2c6a740c69709ae1a2c17f86529b73150c2a28b2309b22c4a593c5470a920fec1f2805d1b2d1d6e58d8b271bbe46bc776842b087e10dc7608db91d2a00cc2c08e81079e1d6c3e8919681c7038407186b8964f26f42a28da31daa2c9c23d8b18a35f10f458d4ef9a59219b2773c5470a8a15241f183e50ada00542134ec7864e3a1e12785788e471c8c7438b230a522c9a743c51d0a462caa58dcee70a86151458d8b23164e14945894b1b8a862c6c595851f16292c6e28d851916310b3607282cc937b26f47438ee70a86151c2a28b1b0a322c72743c9bd0a86151c21b8e951d02377c6d18ed5093235362778ee0937b35344de8e95086e35362a385431a723b9c7438d4c937b26f42158ec0937b145c2a385431a72152468f89bd1d8e34ec2f6843d087e3bb46dc91e5006e1d843688db507253b466d885529d8f1a6c345843d0c413a1e2a385450a36149469b4d4d8a8e151469e85191a993a062508e61a4063b5272bc6ab0bda08446edcdad075d36d635492371b63490c30a4daf8d9a1afa6d6d2550ea136a6964866e9b4b016c0444da38a8e15146cec1230921366e02e83e49b0f2e746aec51b172d32d6331819706dd2dc61bd837915d92a6e353865925951fa62c08d868e6f08b4141472395364e2454e46c18d5e194a2b3c12723f91596389922888230aec160838305590e4e04a80b085cb18c427742e3812a16dc20842b58c724e2a149c0950b6e1fa420841c1806a00bc77c405382360ba4029823a8007000c2b282350e121c7439981c080070b9400187370e1e08ca147c039069e045c14987230e3a1cdc38482e90aca08ea120c6c1079d070617282e30ad2001c149413b807a16141e7400980123882029c7330e1100266ed8de3027635f41d0803d0b0a))) (q (q (ReplayFast.packedGroup 6 0x4d569aa92feaa3305ec5ea54bfa9a652faa8bc215041a21aaa8ac2d50501544e65b832f15e5544688190e907de4382a87cfab220640bc854857f039d543635583aeaa171aac30952fb99ae0cbc59451c1a5f64702961c6a92585069e10181a6aa130854a83c6ad0aaa470c930460f8d56183aa82c6ab0c1e540e3f092669d8f0ceca148ec69d0f0ceca148e8728855406a69820d040e2a725bed50106ee0dec5be550199ea0dd45d554ff852a062c1c3836ea523196c0bd92910ce153f614a838305713f4e8d48fd3261d53ee50c8a72a9f313544c254f7845e0adaa7ac05504854b6e99a87b494cb086c96d46778a5619da50cca1914360de4532527f8a6249fa50cc37706f62862a79c20d0406286aa78c38306dd53be28d8b84a9db08542aa42d1851a0b42a75c7d50cd53796141803f1bc953a60968494a9cf0e24a5754e58d221a541c194b985d652e41b6544580aa5112a71c03f01093b2e3528ecaa9ab0ae41db809d03ca5352a70d1cb03ce0c9aa6fc38f027e070aa6ec0e505a151660bd9458a90300d4a4053238a524c8aa6dc38f058150960c9942487571aac1d5476f8ede101aa6ccb8719be0de468d4ce986ea33a218bc147062d535e1a787e4a9ab1a44157836d2999534e10a8209041e2a4aa68ce952721533e8a08f7f07e2454aa66c5c90559532e10b80c7022153262ca83e2a98f087c2af53f583ce4fd2034c0e902aa01a2a62cd1d17120de467054c39716147468b54c1a2a645941fb8f7ea8ef1e9ca3b54bf95fe080c5c354bb845e0aea34ec36d05591a6e34e86910d361a24a5d409b813602640ff54bd8b920aa2a5dd20104b952e60f78324a96f00740a154b5845e08c44c4941b12b152ce0a28328a96305f40f154af868a0ecaa56c51d02fa1ffaa55c2f105154d86117822d04624d82a53c20b00ee529aa54c06b02d9529e1ea814909d24aa43c086e90eda1e640b68403094212eaa06c595281952961ea94a50aa935ae2c685b28a9f149c09a84e7041601dc2a7948b0f6e07546b554a5a6aa4aa2a51c22d050152861c591e282df04d4106837b0a561efc3a787530dd21be40b7549f9d521352a4ec3d50975526e192832302aa0962a37c52b28dd521e1ea94871ffd52662768edca92f16fc2f252df8cb64b7aa4ac18b070a524e175836ca85308b4118832282df50a40b754918fd619ba3e4c53f248619643d187c8a91f48341bc817b267d3fd67f985571fe938a63008e28a91b2d641bd8c6ea917149c09a854f246748cc0b654899586136c5624c35865e30d2a43c557200152160228142a6871344266815707cd1e9e1e483c509990cfe19f9343048e1e9aa41c85110a615e247fc8fd11fe15e2a40c583046d51fe274947d89d63172a3dc0df258d51e6117822d274951de8c284d2a8eb0df45d9547386fa0ecaa2cd4590a9d413e27282090a4e413a3cdc4d30f361332760c1471d8135ae3798d6aa8e30394963c14f258d51be3379291a52206a23a0c7410dfd51b611e828286ab196c1aa5323a6464efa963c3d50c5a4b1aa35c14728d313ac95ec6a52579519e1bd8b56a8cb0ceca304daf9b5e02d2a31c32b0515413e827854ea8c30bac8d5545f82b20ca297ec38b25f951760a784bca427484c2a9545b848e0a0aa2cd1d1173d515e1a383b8a8ab1a942928550a58f4b1c22b5453828e505a8dcd1b902e54f9e294837b27cd1e7e10794488f37054c24a44bf828e0f5431684bf0f361e7c3c186ef24a607440b95451848e0cec141525983de0ca21edc6ad24b20f6aa27c6a90aa93e4e0a3816e9ed73e4c7b5544d868a4f82a25c11d02b5512635493970aa9505e3569416a88f1aa4a0b54458b160ef20c7c197031e1252a21c159064d51062768652a87f00f411b543d802e0212a1dc349051550e627593a2a86f0d2c1455435868a0ee2a19c14f0ed1497e3de87850a9a155428b81d124bd50c6103837b0f7d50be3d1874ca85b10a421b8512a8570cbc9f241cf806a073ca0453d7806a00040e7d3d7046d05d60be934126b505c60ba81cf02e150a60ea81a8a4570e2c9155427877211da9b9d41900ce4dcaa12c18f22f5508e031825aa8432ad45fd832f17bd507e58f83d516194abe10692aea83b2ad460484e71829506e0cb8370a833019c12c4f7388e230527b5cf811ee63daa9f2c20d09d64f92a0bc4eb2579503e10a93e4a81b117403383e6a807289403d89faa5cf4b9c3c0476987aa493425f87950ed147b601991eca7fb4ff45db51ed9dc247b4a0453ffa49a1dbe3b78554805b00b478d53fd87aa2eea9fcc3d5097d4fd60fb8110a7cf488c8e183daa7cb1ab497d83daa7c308748e553bb8aae11da05bc247064d02ce3678392800302dc00080b2a75f01748fa53a581d60b5a9cbc7bb0fb618329c6c2d50c0d4e2e5da8bc106ee2eca364c6c902794e260f281f102214e1e10b81c2a70b01741f353738c0a3aa29b1c45d1d514d3e2ab8536a69b085c088533797822cbc1bd8bb49c4f160c71340538c4e014a2b3d2030acd4cb69e19336a64344e49dd5319841e4d8a95ac20b25693b062758ec09ab3024c6ac530380764fe2975c51b270d4b8e2759302a5bf1a949a652d784164dca94cc6ab25314a76108929c9d6b163475a52cb806a08da960c039046d4ace01b83cea53f0e6c9ff52738a3a4e3292dc38725ad) (ReplayFast.packedGroup 6 0x424634a9091064d57fe2f692c6a89716bc2bc5125a89607fa88bc5850afe446a7f9d117224a12847f9557f845e55faafecedd089e5062afdc5b10d5e0d0c32955f98c660c92afbc2ed064118862fb8620816702cc38855f598660cbc56455f3983e0ddc61455f188b24ebaaf7c20d04222832a38c5f328e1555e196823f20e93e36aab8f8d03423e8a114c22901261ae2735c5470a9239aaaf6c44f01ee56aa950c52904124a823f3c51f0fcd57ae03b816cabd3079c8e555e78c621332af2c6750ce611ec25e84fb0f2f1e8c3cb55e38746180c34f55e1842e031c0e4525d84124972aefc2f7235539ae2c883e2832306540c84dc39cee39ac2548dc28b8757342e18512a6834d04337421d843a0ec2964d2c90759108eae685790846144aaeec3390c55576e0cb866306d9576676b84a11d2d575e3319196abab0dec99e55d38b224fb2ae8d2fb1a314cf6295933d0ced573e74b83d11b31170e1e385c28323064401340c5832e0312ae6c65f0af1572e0088023028552de00694b6ab93010497a55c7ab7a067c3bc87ad0a59170e2e18578ab8b130c74c55c385864feaae0c017028556f62a0853d2b7910362a0853d0b6e1032adfc26f258156f604a840eab77067c29655b98a7a14fc08c8486ab6f103c3b187aaab6b048c01342e78c4e0b9a209c5b7082556ce294837b24955576072955c8e0f08a438343db842a0f6aad8c3a10c661a7aad7c5df0af156b63559500ab57019cad551718b5a15e27e2d17104b93ee67dc8fbd07de3f12ad5c59d07cd56a631a84d2a6bb0d7c9ae533fab520b628a2c3ed1e8144fe0bd933f261d3ff67fe9145093e44faad4c0ef0555569e2c9825aab4b09e404555a38cb2147c33555a1842249ea91dc0e52475567e2f9823f0fc5567635591c1842a4702acdc62f0af14666355875723324722accc3af03b61d3c374935eab2f0844197930125ad5656359922aab2717b4309526584224992917c21101be1aac2f6922eab230e4c8ce82e2a4cb4994081558f8d664f82927d24f23914d7e105935e8ddb1bb4a86558d80f6511aac5c6a9274510962128460ab13132c03283e8ab0f18c42695375870a4dd2a80c5ef01ba4c1a023c047231d033e0a080cf039542068408f4722060ff48705081aa020ffc1fc8f3e84cb0994840826f04d2403aac2c3e32992560e2cc869eab034cc416e86052991489e9e18027244e016c16e557f845a0b7aabec0110032021aabdc2112a6955e61e383c3089555de10883acaaeb08443558e2f075955762f992ff2aba0b3aab9c47b07aa453aab8c5e508951b869328100827300e411b86e1027155be25490deaadb0bbc181556b8ada1792132d0cd04ca408aab4d0e307fa3d22ab3d0fd21ca12847f55565a1c643ec2508fe8a9bf07a40f880c7270e537c0a093b2aac717042f25561868e0ecaaafc0ab057955763c2872e844b08940fe555b8b0a128408c93d2aab316442d94ed18d5208247684b3586ee2cd2aabc19f03463f7aaaac38923c5551e1e29546aaa70ccc1968ae6aaa32e0466d83791a05536659b8bfd06f22f8a5d6c37717592df65be94d8aa9f0b54848554d8d521a9468e554b9aaa356c2918ba8aa5f16a430850438b92410aa79c5852a5d3ca60de8f28a887082ca7952a98be64aa2a0cc6392885113e2ce941881c7150422740918122038a398c39b0e614c561cd9314aa934334aa490c0aa37546ca275081a102098481953738b2e4dca30cc6191ad555261f790c284cb099483a55478b2a15e2919c20f2465551600780170111550e00d8088a8fb51f4561554182160b0213bc2770e361d3a4f2c9d913ca11ec4e5553f8022006404450eb82e61bb41d3509180b6424284dd10721d60fbc871501b81d60442135d01b04d609c4131909aaa7b083c42f51c781ca471aa9dc59704ad54e614a94f08c1f183ca86553799760cc457f550b997a0cc458047078b761c1c3d952458d5249143095489aa1654329cbd2c316854e3626e8c0ca1131aa49cb8552a087165c9c64c59a912138c2748c589eb710dc9cd4f359e6a410ca9b8f229e6b3d6ca9b82611e693d6e7ad8263211154de13682672039419e7a6827120694046808909f20ce098c7c45011a0223c8c1328f34a02309c4808460f8fc2183aa9ad50b24cd54ce86690c107fa3ceaa98c07b02e5542e3f0950aa803025ca00501b9e623c7c1328f8484d741941359018a023407413590669e4309b47924f13a0223c9c7908f1304d23c5a793cf2704de09847994f279e4e3d62808d01104e6099c136901aa023421c808826b2081421e1388263210d54be2c0857d20cd451e2bf85830b0a451a848c59704b13c9e1328f269e5301146b047278e4e3d2c7948f148e4f4244393900ea12309c41319080a08f3d2c1378f149e5309c41328f249e33411c7b28f1904ca3ca2823d091208e09ac809509184c609c4848552d9e4a3c541308f3aaa573d1c83e8263205d43a68748f4707ee440a9cdd39b1e963d041f78f3ea7374e6c1fb83fd21b551fea3f9488aa330dd4a8c55298d523b42a93cf4721c20fc4874552585aa52f2a91cfd502c640f23e6c0930f99548601c8f08aa3f430486183f11e755446a88951daa3a43b41f690e4aa3b0fcc1fc90daaa033d2c1fd90e4a97f5404a5f551b8d5236c2a2cc20928b136b63558dad24d1)) (q (ReplayFast.packedGroup 6 0xf241e385590d22458c286898d0bf6266441588e91e1625fc2f3869501be0f0c06994ff0896256c4d085d3072e19740c286a31e1a265410984b49e1b0f0c8b185590bf60f1c47480d30896174c78644b58a820f141e493ab0a363b2c97587b506e61e843e2917909f612d4a7c5665852a0af28b1c82b0ab217ec34a9675133223a4b328535111626844c09163015611249a09670a2c714bc4c689a10a6a222c0be89812cca12f48059243130a155c3d3500b8f521becb374f698c621e9a2acc55910560f0c1e3846f132a084cb3c967f089602ac47480d3111626847b485290f6e1bccb394ffd9ffa402c2509162acff178c4744f69a3524eac7b4567da3ae2632b3cc43d2cf210fcb3dd4db11d159e62ac88e9111611bc4ca843f13424a2c7e99670a6b713ac42f4559acea15642e9843d08823c364d0898113321a8c785897f1e1a222c23e898d0cb2147c9cf866a9e1b26643518f0b12fe0f1c1e484bd0a564e7c338935b1e194e7e2f6882b00360f0c00987f50fe61e143ed8e250c1a0fbc1fb80851ed91566b3a8543133223a4785897f0bda15041d1857307860f1cb3c844b0a5e14d42ac898d111626840be8659097a1a8ca7e82bb12b6199414683970d3e0d64314939eacf3268441588e901a602acb329677ace2222c4cc898126830de40bd865b0d4614ac9a056759e1611dab39c1ab2ce353f44ad566f8cee217a786c6551e1912f6474837306f2256c14a82b688fb14c48eb414d829a11f425e566d8c6213b43d3566986f24efab32c20b10bd533e29991d69e171814785516592b61964062898c9ed326348eb888a9e1b14344c64f0b878a0f1c07b84609e13006c009808492c711bc4b18f091e163da4786801b0786004c1e284ef22a64504a6783ef011216c48b24f69878a0f2431887a709aa07bc3248f692cc30f141e1939a9ef70f141e385f908c13da600d8013276e0212786c4e509d221b2785d1d71e16278428f89f09e17475c292851913d13c264b180250026050c239884900360f0c009880d010a01dc7858f091eda12847864f09893e12747844f0b87860f247858f7b09523da28ebc18d2695258e44991d7138e11bc8eb89c712c621941058d5f88e220ca4b1d1d7138e357c0bb818b12c60e5c0c689c10a7a59940e5812f03e2272cb379660acc71a442305661939655e42e989cd0d46118c4328471134a598c41980df00ee078c38186fd0fbe1e0c374860d1c4a0fcc0b651d79abe06344e0853d0316258c1cb81f103ca05dcb36883304265984b348981139a146c38588651396598c8eb9236acdf0f141e385e70bda11844d256699abe59940c689c10316258c4e6821506ee59a2b36d6651abe06344e0818b12c60f0c1e3844b0ba62734b36939d130159b610a837725d559861e283c701ba037cb305663878a0f240a381492cc51f2e07b87ca9abf357cb32c0d311e9357e9a589c122f2072c0e4812f0432086c4328981138e59944b189cd0a36357c195832f128a59ae17595f89abf0f141e48d5f137e133c26b8488acd30f0c1e39668accb072410d89c704024d2c4e083c3078e59944e696698896599e2e992eaaccb072410c898106ee2732b31c945056a26fab30c9a50f96247ab2fc341076559761a08633064a079c8e6565b8b5a1882434c1490dd21e64434849f097559661c483392c2557b6af69194acaf0cf4a30565580ba592c7545653801e00340d881989d534d2475482dcaca31a7c2828494ac9f0bacb26c33d2bf1592e23395aaac93070c0c58e90a5cf4b9c954564785d63a42b22c377277d590e294820925055906ab58467270958fe2cc863127d958f62e6835f055958ee5e392a917e158e62df85c10d3d58ce2f08578a98b44e42bc85c523294f9e1c781caa54b2e6c6858d4527ce352267bc5bf0b8a498a5d6d4c516ff2eb45bf837b19ed2eb61ba8baca37318b40a491b9254953ce09691a0a28f054cb1950538d2a1a24329457ba28e53cc829857b20a158de1c69154ac1b1accb065635883217421f5c5990c620faab19c63109a1585e0f482dca8030e2c8aa5191817a52da822c2c1013a0ae27ecd04506023f5257cd61715f11ecea0091910f653e767ce819f1fb158c62e282b30bc9483e22786d9247a46ac907562f81d60b72071c39b01c64aa2974d2e9289d4e0ea2787b90eda4e0a927c5a90d5213ac9275403a80601e403b8aa2a8bf18e4a2f562d8cc20dc2b15c2990ff5564e22c95aaa963096c3c6805f2329395e22c83e689ff13fc24a40ad81be081c1ca85412a1a395c3a994b10ea21f6c3a987850db61aac10895930bda037c2bd8455020216dc05685db0ef6104ab14c37524d106ae0bd8379035505d62918174a51b003401f928ca61b0cbc986562781a60722b12c71d0e1237aab11c4710109588619c825aab6b034ca6d4ecf86fa52ba0e8c3831d9d041602095b481ff03fc0e88104ac3f0e640a387008f2307bc1b644ad8aa212b43c887b697ab1a9c0be852317a95876108924181be4904712561b8aa64c7427e536d86ea49a40bd936cac330d1cb095617958658561c495618d665582b09c6b50765584619c83b0ac1f09841318f3a9e433c8483a560d8682582e3198652ac1313ac2aa56078bde58163548db12b154c06a7482b482e305c41069300ac070e3caf042e782360b9ab00c57f0469) (q (ReplayFast.packedGroup 6 0xd6e4c0833f132a14a4104819b004a0f0c00983c50792263429b835b130a0ad4318893d0f4e217c0a1814709ae04d48008ff907e2522a1adc52904121a9426c9243263a154219fc46f133259b44c289810a560d6c4c6833f0aef11c4415435b83362604b368985004a004c1e284630a5e25fc42f8143026a0f54800433f82fa14f4102808d122a03742f786a307360f141e383c9248611ec3e487a50f46402c37f872d0f060de425c91e11c4a1f948a4408d811a0d6c9ce89a10e8e256c32d888b0aee0cfc23880cb132a3f4cb21828d24711d1e046939d11d202341ad939d0aee268444583c9078e03144c68295070611c40658995057a0824b334577811a0d6c9ce89a111160dcc1bc895b11d2156614a84b581960ada1d8c5590aee229a1adc08d273a0cfc075925b12b6268432d835b13321a8ca67898d0762174c23889950a364d6c2a683b7a9d61eda1d8c08d067e031ca6d435b88e6023219fc08d273a23a2046c4b5011a0edc19f83b10a2e0d6c23792fd114e227c10986a50aa61ee4374870110f63b0442447018d6a17ec0108573068a539c767874724690d6e1d88f0b06b6565444788a711461a8c38088e510f51c0635994e710fd1a86105931a86b75654424433f876e12d404683b106b61c0419f8339106e1a84aca88a28d433c2c3509595111d1a8635088e5280221ea472c20b11091a8635086a3238a229a442c0df0bda4c1a41bc339004215cc2fd96132cb248d41be874783d2458a380d59511090d6e42c83b710920d6c25a43b7896a02341d88517106e1c041db92d51e160f141e495550e8e26e44bb895713e2037c1cb817b056a59644ee89f50d524c623a3c3891e161d1c1bc88e512820cfc90488bf00ea3cf2472c74702f60e5caaa8389040a150406f88e5129e1c2c19f86c3119e1b4c98d48e586f2196c102964323523f4c2e987b7051a1bcc15e885b815606aa3a3d55525aa0814785895f127225bc06f833f11664ce48d443b78e0220dc96a83b1040a145c785801b0ade0f1c1e483050732051c1c495550e8e216c4af896f0a82037c8d487b50d8605dc0be896b0a2a1a1434894e7076e096cb0b485b840a145c785885b13621a9447292a30aa1239627389a490b705ec0a38399040a150406f86c303c61bc43a281ab261e02ac14682b68e8f0e2410289b912ee27c42a080df02f6587c3e092372c3227d2380c3b11e161c0406f88628e033c2c3a3883725aa0ec410285170e0221cc42c885b0cb60de40bd83892aaa596419c83b310da21c434392db246d1c06785874725aa1c040bd885a8e8f150443147018e021f044399555235221b2380c399060a4b54102801b0ae615bc1e283c90e8e1c040a2814f11ca096c439885b10ce4c3c26a828d0d2a0b62472c5730ade0f141e4886709aa1a1ca7348378762081478585730ade23b4483854101be20dc19f88e1286a23fc8d487c111ca587c42948e5878e0f240be817b11f60314472483787623c2c47680df120e08142b9856f115620dc4558f0b11da037c10291a90f76461c93d483791fe11bc48185ed0d464c1a385c3c50792051c0a4894f056a27521d8c8150762555441e43b1ab2a20341d88841102a211496a88231fa60a3491f838903d21c2a1d8d595101a0824785882f0a2e17b435485530f7a20543598f0b105e15041e283c925aa208c1cb83b10f8e18a41c4965f076e207c0f3862d09aa20da44cc81f056a20da1d8c65b10890e060f283b486b708641d8408d896a0e041a3889906b611bc41e85fb003615bc91a961303d208641b9808d101a096c9e08f190ba6590c422435b8d6a17ec1d18573068218cc8e6965f03ca079c0f481ed269657e491f869f06b6199278cc3c70792195428688390cb22112730c3c3078a0f248ab913b093a454244cc8411e1620bc2b783c508ee088435b84ed236220dc9048809102216cc1ea807b0b523dd225ec80d23ae20e21c0c4b5070212f2135d01104d619a478c4381a1ae086400d856f0702096c1d8c38b2c210e0644c8219004215cc73091cb07621a241c0939e9cc32264010917d03e208642b9922b071639843449173273f0aac16c50d784320d141c583b0913308641c683b1068a034c76a868904320e341d8801b0ade45d444c44bd896a008400984bd2c2a035244cd62105b915de9cf89f0897b2264abc90d7114e21fc785888f0ba6178c45185ed0d46184c3ef87bd0aee227c10984bd0aa515de2f1887b003615bc00983b90682021c2d985770e4d435eabc88990036004c86b861f010e598286bd5790ba63c2c2b985e525aa0e2410291e32ae259bca7c89f112de15641bc90d6a9f353e44af89b9135a0de4975566f93ea25cc97289ecaae30f1c1e4934b0a1a0794a7fc685076d53e62f692450a524e7e28e89e8a2c70aac8ca4f0d8bda4b0a44cc3c3078e112c44c80210ae63c3435a8ecf068a0aac91a81e9247d3c362b985e4913322641c483c3078e112c8f192d50bc627b4451897313ea271e95191a8913318242b983c3078e55c4449c6b329cd15662ac85230a5227822acc89f0a36226225ec4bd0a5614a44e344bd9126149444f44b59e160f0c1e383c912fe156434885fb1332458c286898d096a222c786844b0ba6268435186590a4612f49cf86709e1b11042ac84b5111620ac2fd88e9134202ac1029676896b) (ReplayFast.packedGroup 6 0xf241e380c501ca26b44d4966b05d607bc3a389a5047a147c23d92170f4a1ea4396875505960eb4146837306d124d60108935108a0394b3582eb137207bc82c8746867f208c1958021067e4134498966b05d603940f78747136a41664ad904b8d225394a928370867f18cc06b893d078a0f1c40d833f209603941b9882f2cc652e2826c82303ae0f241e380c5065624f4826904f924a248428d92230f6a1e8490b847b123d413607285ef07920f1c062893d2cd60bac0f78747047a119c4d6851b2446412c3da837323a60da414682ca9047242c06e80e5103e119c4a04783927a21143c18822a06f18cc19350118d4a15424b3c32b01c60df433548ed847a13ea411c3c7079220e4062882291670f1c1e488ec906f489445982eb106d24e61e283c912ce0ad449c500386560ee248ad003122a246a3cbd0110f2e1f9a80bc4711089404623d945ca01717b42f7882f1e16206a801c5ed0be624c2800c7530db61d5a7ffc077103d256e1e283c712b53fde10b80c720353f062f785ed10ae3c2c4314f9b87de3f827b4c21323e53cbe1c182eb06053c662f994a493eb16a48e446b58d6a47124e8c463105d26fe29f853d13a126f61bc921893530f141e48941056a26a244cc3c507922262490c3c50792242c15a892093430f141e488c3056a22ba4ccc0d327cd265649e80b2931b1ac42af4985893644f24c0c5ed2a6925fe24b8ff692ef1ab435389f092b703b4230493d92b6135c2b9856f1ed224f44df496f8d4e49924b5c3d52551258e355861492bf17b42f789b11e1624b24adc4e309b6219249ec4e910cd24562f789b491f7098c79c48ed92ce03144e848e9840e05f40d448e58cb21a9c33748a7a6d64832445c1f50d3d090601e8585048226f242fd02f04c241f241bc32b0e8d20ae2c2943e8e8f18cc19146ff90be41322b1c5e30b6511563b982e28727062c1b440b38ac60e4c0598455235a12f41e183c504fe10fc7dc4455897a004caa140b3872620dc25e801b0ade004c1e280b3207a217c13f888a816720dc01b8393097a006c00983c7010a022445380f904be09fc22a80b322450e4e41b8563097a006c00983c5010a022407c825f11ca1bfc82a8585007a115438886cf0e421d1c1c98fbc8e8f0f241e2914d004a0f3c250882b1ffd1bfe3a386ff11cb0f1c8784747897a006c009808502163eaa37fc4bd0026006c04488a704fa097c04280f9106e158c1e48037012a02c436586d10d9e1c543b0871108aa416c80b86ff26060d6c7ea83070e8d229e25e80130036022412f808501f220dc1e183c5078e217c2c2803d046e1c4436788e507de229c8af48e5906e0f1442f803d01f212f41e183c72296229e08583931f71222e04384730b65217e82a83ef20c1122e29f853d091520ae0de94848ac7004c00d84bd0ac602123d1c5851ba1158e3d184bd07860f1c1e480f91056413482c905b240e042c7cd8037012a02c436586d10ec61d842b192b290571e8c415883787864382415c4bd0026006c044825f01f200941e48585007a08dc3888721079e127425490030286066c08593d71f811e8e25e83c3078e417c8a0915d007a1e8c07c810b1f86025405886cf0e2237aa3d1cf0909791e4635991da8f071a94a56414ba5b2052a2b1c56323761bfc82f474785f240da37fc581087a418a335c6b3076515de46183d5117d13ee175832306421a3c3c844f78c6657ea25ec3c3078a549a22ac585046d0d6e2c594f4867f145c294851b0979038e4d080e30aee265419f888b0a2e146cb3e40e381c6174c19f888b0f460cfc44587830aee2654352835b1056084c2a987b90dd21f043da89810cd61dfc2bb89951056084c046891501ba1a9429d833f11161d1c1cd801b0ade004c1e283c90dfe14cc3e2898d08ca18a44bf84fb08aa52944c282b504ba24f442f808525ae587c03b830d09ee3cba335c577132a1a943a3835b1056084c2a987b70faa19bc1b987b523a6023448a80e30ba626648f088e9051a0afa1adc98101c6174c2bb89950d4a14ec19f888b0e8e023448a839b07860f141e4866b08e626642f7835b0a662634233897f26b6153492f87b90f6a1fd43e387930efe479c314925324fa0dcc4c284d510be05140f7820f0d864e1c27b87a7825e12aa335c33f0192222a071c9810aee265419f888b0f4e475c4c6851b0dfe1a9429d8747011a24541cd80e30f8a1fac33540e38aee265419f888b0f4e475c4c6851b01c6266435287470c5213ec2a687b70faa19c41b989628f4f15dc4ca86a50e8e145c33589810a2e1bfc2bb89950d4a14ec3a3808d122a0e6c3fa87eb0f7a1f142a6862909f7135c26c87a71309038e2bb899501c6145c41b833f1116032421e967a81c715dc4ca953d0aee265419f888b23ae263428d8837011a24542f786a50a761d1c1cd83c50792477494187b506e61dfc3d087c511d218a406395e122f205dc26a961b09f6119c4c280e312fd20de04689150bde20ac10992448aef023448a857706b611bc42f89990d4620dc2e9847110564f1c3ef86db258920de19f888b0a6a1e8eabc878381a623a22bbc85f041615da3a3c3c70792196c8b246ff811a24542f785f3133211944bf435b811a245406e80e51056119c4bf433f867e26541e383c913020d6c062895b06f20f241e380c512b605ec42f8135209d))))) (q (q (q (ReplayFast.packedGroup 6 0x24f40598865109e004c00d8089078615bc1e485b310e216a42ab8f6f1efa12747c2482f804224f405988650ae615bc1e283c90f4a213c1968859056a219c1398079101211ac43183d508ea16cc2ab8e609047118423b47a98ae615bca4147a581c61ea495d87a5011a0084195801b0ae60f0c2b78013078a215c43880850bde520c8d8963704424e6c439884910da1684406c5291da11ea63d287a780360f0c2b78013078a16cc044939a8f4b038c359802106564f84404808d01c61e94912801306561acc9f0801b010e008442b884f00f21acc010832b23963c940f3823f206e21623d2c32b0d664f8400d83c300260f142d8808527351e1e01088528f07192414547818b620a2a19fc52f0cc9008619f8471127a02cc19f832b2b1e038c1978021078a0f2427784af056a24e44a78957128a0ddc96f46fd927a192405943b38bde1e9a1d8d60f1e410cfe00d856f0026021419f83b1244a0ecc45583330662038c37e85b30e4d1bf619586af2396079c81b88e087670cfc37e83b301c60ccc396c07710210ece49e801b0026021425e872d0c9e0cac1d9472d8036004c04296608dfb0cfc00d8013010a0f0c2b783c50dfa16cc9cd47178d660eca37ec32b0d5e1bf407183b387120eca37ec33f0762489400d8013010a0cac1e283c9065e0ccc4578f41056a40dc2bb81f71ef50ec619f801b002602141e28f0b011a0e94197833323f6268440883d500ee3d021adc24705010cfe00d8013010a0cfc49e864909790cfe00d8013010a518a168c75725621f8a010c967065e0ccc19f8021115e0b4440f835b12160ec44a786ad1ffe50e427bd1890ead0ec64b3832f004259b44a382d11ffe0f241e380c51296006c0098085128a11ec7a2435b9e1625041ad89550d5e16c491885e311c10d6e40f820d127a1aac1ad894f27461eec8c38fff02050d6e40f966d128e3ffc1ea961c85a30f241e380c512ce0cbc010894b0a7a0ccc19f820d072a0e7c1a680250036119c4a082d101d611cc4aa835b129e150cb36821f02b6251c0ff814924a605dc3c3435b92ce0cbc01083c9078e03144a58333069a0cfc39682d192160b44239895485a3119c4a0820d127a0b444a7966d128e05241ea92530f021e6441184ba85a3513c3da91d30efe48ec16692a925fe0d6c38b917e804313dc19f896706660e541e483c7018a0cac1e2966b05d605140f781f70e8e20dc12382d1076225dc0108461105e22fc37e4021acd607bc17580210ae61ea237ec93d135a26c4a56888e876311c44e842d18656259c199833f09ee20dc1e483c7018a0b441d8847110710ec627b832b12ce0ccc19f883705a2357c1d8851f202d0ec627b832b2cd6259c199833f106e0b441e283c9056a0ec46af832f08e20cac1758747048e226440d880d08f60e143d243b1828a0f241e380c5137e08341ca83b102fa1b0c37e86f10f321e0c1bd84710cee20ca3c1c93d13ba273423d949c87630094009819b02860f241e380c5069a24f41e289e9116627042958135290d0b461758747048e0f141e482b5041a0f1c062834d127a25dc168892513c23c6445942d185d61d1c123823d2cd607bc0a28395069a24f41d88845103620f428d85f30f06488c40687b5070a474c1688368876325dc1758747048e59ac0f7814507920f1c06283c5056a26fc106839510f627c432c88bf113e0ec40be837b0d86524245fc0210ae60e141b482a9018e580c21e94da90f725dcb358145072a24f4a5694ed05d61d1c123966b03de0514106893d0f721ba443d80b31e5e192409794a9051521ee010857305520da41c2887e906f0cac175966b03de05141e48395078e03141a6893d106e231c40888d50d4e11c443d88ce89ef0f141e482b512ce0ccc1e380c5065603e427b844d117e0bac3a38247118e230c90488c10aee01dc23d8f7090f752b443d88ab070a1fba45fc96706660d34195883701f224f400d801301661924042828a8f4f08f416744f7867e259c199832b09ee00841e283c72cd60bac0f781f70e8e1e9c82584608f4f0bac3a3823d2cd607bc0a283c9078e03141e282b5137e083449e80210ae6246c4d689b9082a223c1c28369051a0aa4164872b1e5e1ba409795ea882b0e540be84148f4b0bac3a3823d2cd607bc49e80210ae60da414682a905921cac79787930f4d13de78587a4867f259c199820d065e0cac19f8f0b09ee037c4a087a5917e091c175874689ef13dc4b3832f103e1e94238894e904711ec4a247a589ee259c197820d06660cfc396881e8ab30e0c2ac472d92ce0cbc39683c9078e03144b3832f1296251428c80250786004c3d281432ac91e961c28217019247c2396c43d29fa238227bc967065e0834199833f06560bac3a3824710220f141e482b505d61d1c123893d0026369425e847109dd0cfe1958823067e035c0108573078a0f1c06e80df123659ac1758914867f208c1e283c9056a075c06b83c7018a0cac49a833f1ef61cb43d2854b123e039445f84ef09ed247e49e904e8f4b1e9423a892c8f4b035c7bd80e508ea26c2396c81b01ca20ba19fc82301ae0cac0108573078a0f1c19f87a510362104805966b05d61cb448ac1ef08c21ea634894e525091e9641183c9078e031449e83c508ce2454396891b125a2494490891f07aa147c23d914d0aae453a396c6a703ae) (ReplayFast.packedGroup 6 0x1e5c4e444b9840a260425c9555133912e60bd8397040a150432d86a32cd21fd43f5878503c61f1425c8e24902f52ec47c890511be23c43cbc62d0f2d20264ed8965112a0de41028809297623da404c9d70aea174c2f289812aaa260a3d2c695293d1e5621f80230ae210f429794bb092a4d0c46f88f111d623dc26d92c68df7236411787a50df620da0bac22f05720adc2e980ab02e91bee49987a50bc60dcc40488810706243c0bd8795125214a4a5d80ab0df62e7a3cac46f0f491bee37d8794902b174ca5d4809871e034ca7b480381a646ba3d2c7a5122624cc401837b06ee2204404890e900724bc49987a512261aac1178815110220241c7890f1006196c33687f70eaa207c3df8211102e031c15b481f8f4a244c118822d0656215419787471211205649987a512262054491880d10371fdc3aa91e4902b1e944898207125e24cc35583c3121e05ec32d88150cde1fd437c81a910aa04d448e48158a562472406c52311c92026118822f070e0e4a3d3c0ab29751e9649987a50f4d200e11785d325ed1e9646c83890f4a243c32d88d9100608bc25a82b923c6205c2e989291db2178c49748038f4a243c49983790f4d12d611784b48f53082c03a816a8f4f565444047a5846208bc1be836903ca53fc1b54795841214a43e092dc8787065c1e1472d89ca5672385c203241a14a43a2948f0f7a059c80843818d1e1a1c1be838106d91c061ea877f0f2a115c33f93f889ef13dc9d346fd8b2609f4902467189864cc22d5c5ed010d161e31e86450d3d15dea05810b234a016402b88028ae716142be90328adf18bc2cf44bd8d4e36a41d4447d802619848b844758a42355a236cf8d24410f161048207040a29ba1e1c231045e198c1b8435b840e081441340e38a5219c2046c16302ce3d1a043c6ab1bb500860108f5d07ee44ba010c3f107de3d92009c833010e004c355808d004224f41e183c512be21b4106870b2a1a1d3c3a886e90fb605cc30a807b07ee0ff4467834922250096717950c803701dc932401388ea11b40718021004a006c00987a9102a0d1caca807710fe021447a8143026a3c12046c087097a0d6c04688dd0bde11f407192bb2b2a22ac43f89070b5220321adc4bd06b6023623e808c897b11f423ad61501c511b69ce80e28793135427743c786921e0a1adc08708fa038c3548021127a0f0c1e288dd102a17bc06e96072b16084c98385a10f7622ac8c3834b02062124059c3f72225021e04386fd069202cc1ad828322ee0f1c3579230878f0f242f1835b810e0f2444980e306b611f44f6435b878e1bf41ad80870692212401089950036004c2ab80851eae272c24e87a4878f02cc4aa8021010e0d2437e835b10924aec14580e310e2051ca0b83c72cda27b21e4c9030042021c1a486fd06b6212405985730ade11cc1e480e308de214c470945311fd0f2637e8087069202cc00d856f00261c0412e808505110d6e01083c50786021c1a491130dfa446c2c3825f2072445c2d540878f4e20242bb835b003602cc49e83c300260f1439683c9010e20f425e43c9803615bc12d846d243a11d41e4847d129d0f2640d823f0791206e23e892c879311f44968021127a0f141e489b124761cac37487392742275431884d510da051410681728e5b038c046801b0ade096c49e83c300260f14420881f010e206c25e872d047e19447968f3307de3caa420c6af127a006c1e18013078a4f840448811097920f6408872c901324f4009801b01f2021c25e83c3078a2024408c651273520261ad8013003603e4043872d927a12f401083c3078a3d447a983ef0c923d622bbc35b0166234445788091022008449e884f028e082c39688cf2cda11a4461857723711cb6010872c901311d442781470042233c396d46911a911f6010893d05690d6e1ad847310e201ec46840b3867a02ca1adc47d06b6213a23ec07b0e590ad635691c0816702cc15a88d110e2008400d83c30ade004c1e280890b6601ec42b8f50856b02cc23982b486b701e440442b5a41200841e183c52a3d02ce41e83c507920ad40598871120621041e3847d06b626d223ec47d13da20f43198021127a03b44ad94cb0d22228ca07837506e652e44b9435b816621c441e83c507920ad44ec8841078e11f44f686ad041a24f478c835b126111f61e283c9056a2764010893d004a0f0c009846b139626d43d283d513ca216488943c793b205241068021127a0f141e383c900d605cc373879510c627b423589b507aa4fe488e867513ca4abc062847d16fd218e0109416908302cc00d8013108202140598871078a0f2415a89d9029220f4010886313da1ab495f486390e20f141e482b5004224f401283c30026272c3d2807713ca3d4442cc47d094212740a18ff48167006c00980b30f01215e7a983ef1eb1212601083c5108b0fc41fe9120907b038c41e92bb0e2e240c2d88f09051520f607186b3011a4894af4903690734d7c03b9304906f178c15c482f84fa16ca3d2c02107860f141e4911d222a0fc47aa47878c3e4e6a010c01b0786004c1e2882f004216c49cd80b388e60212010c7870f4a008449e801b002621c47e080b3010a042c419886d042a541c9618373262120ce00d80132c4602ce49e80b30c925982417c0210f4a213c1968859127a02cc1e283c9056a13bc237882f0042)) (q (ReplayFast.packedGroup 6 0x226612f953e84d335f46ff82691bcd222e0f9888a902b082440a480f89ce203a219c25f08651976353865c901b0dec4064241893a090244bc6a72c8922562f789629123083cb04488f86f62f52446c20f249d220e10895ac9103037cad045bb8b763c9a43fc6ad29d921ee359965e90e7392c6f148718afe56fa433c2152bdd2196108950c90c70544afb484f8d5a553241ec3792521205e1049212902b1a94991480f8406522a25fc4e3097d1f3601a87cc8cef080c33b47e589be3c62333c4eb0f3d183e2f6879e8b7709b484343b18762403c81182671e2912f617e8022896b146c93b44498716239a219c019045a00440418726875317bc043436b92b205ec4444351911214a44c8431186a214a41884351912e146c44e43118a46277a163c6550cb2196ca5a428f8e96474c3a9839b01ba08443f1831503c5014e353957723ca202a011c0530692008a029c28f00a624143538023003e0e6c118822d0e6e1684428820d0e8e16c446f8901065e17bca8690bf0c1e41d470d90b70e96199c18887c4858b08c411683430e8d0a3e41e88e700a708bc0294023907a0064117801100460a3c45b88e712b253dc1628ee7018e0b1c1a8834f203e098c0418f3686a308c400c80112042020c47d42c7846208b41179069069e41ca162d4f7107a22dc0658814851f0b1c25a828f004620f42ba822d0ae2241447184330d4e41dc70f902504c20ea43a9874b058a0834a4142c7851e008c41e82c7120a238c40984330d4e0844abb8e1f06d50b1e41e94f7102a034c773428f8046007c1cd8231045a08bc46988a911620a3c35384b5101e41dc70f90a121720374108865d058e0d443a9874b03c64f140a283130c520ca44564435aa2e2644107885c8867205c473436b8ea61d2c162c01f073608c4116822f20ee428485c823f058e0b141a888df278a078c31494b2851f234c1bb88b082eb063429995e0804708bc011890500a753dc22082b8804708c411783690316218c41e801f045a05d41b584bd047e10cc44484490046555c807906920e616ec04b828f05fe3f6a011c01f047e08b421a842f07860d341188023045a08bc84c901520da42142c185b900a6125484b4435886a41ea224c231045e0da40c58433056e21f2222c03727b110ce00f883d046208bc1b4818b02ea0dac43184bd047e0f0c1bd88e71312148c3f282b7045a10cc224907e88670d34116822f203a41c484e8433213245fc38e8709088a37ac84a47e5907a0dec473822f1b6d014e313941100a512f649d837b11050dae45b837b10ed05d641e801f06d612f411f817511510dae118822f06d2062c1b5865510c60f0c49d88df1292220c1038523109d12f6118822f06d2062c1b58655078620f425e87e502eb08c4117836903160f0c45b88c510ee1a9c1038174909f2f5442792cc8fcb20f41a683c3046208bc1b4818b045a41ac0bb801f10ca222444b86a7065a0ea43a9874b0e92474c91d88670fca49da433c51f112121961169013045e41ac1a688652126219c847843108864234845886dac4a45fa433c22d202614ac9fb84392115219641e83c3046208bc1b5865506d2062c6db84bd91ce22a447c887d065a148c25e4863846208b4117836b06d21a3c92c485983ce0ed242ac34b0cd5214e10c9308909f174caaf484980f222a2420c7852551205600c822d0022409483b808304c63cf237dc0ab1029007e37d822d045e4e9400f483dab2a08c41a395cb060520de1168726906b168430a87df10a21b6c35044b98fb6461c11685ed232618540359328803f1bec25c801f106a11da1a9c38f10150c2632d8215073214ec0bd91a90a521ed41ed873f0d860c241ab430f86a60c3c188919e906b08b411791429067037c932481f8a524c7a40bc37711c520262d487c9841a0ccc043402584221aac01247a5902623ac48088e710fa241435582111c5e47923cac211130119761bb9576897303dc302957e803f1bec116822f27864d2416b869526c2007c25c853500321a4493f81f701ae1a242f380232752135c24a87a50cba034c1c791748cbb1f2447b44b9a7861a549b0822f045a0b5c0f481f128f200640088535085a10bc21481c522ea4d8c04294bb05f60e2c42888df2a3e0cbc473401f8df64f0c117822d05ae07a40f886910d124d24011801f0aea12e4213852f0a22157c27691fc89731beca3c93c3045a4d24117914305ae035c0f4869526c207dc0f886910d12008c00c87950abe144c26b84950f4a12e4416883f103a57fc41a44b98df64f0c344822f045a0b5c0f4879500324d2434881f126c6157c26b851301ae1a549b0823106e2179c25c853f1012081440b893f134625744d583990c5a053c0bd85210cba57948cf481780461254963894912861484ab94809911a4b1c44147c991d64b1c46f44b98df64f0c1169349045e450c16b80d703d21a549b086890f2a1a440f8801903ee157c0118513092a1e9426b823106e2179c4d389bb112a273c29084b9112a081437d822d045e450c4eb823105ae07c49e1869106e22594055934113b51e5637d93c3045a4d2411782d701ae1a549b085e70aae1e523cbc205268112e640484b91106221c44b88910f2e229225cc4b912d224dc4b0897112ea0e6431686a30f9112e62ba822f102e174c2f282b706e612e44a889e313e6) (ReplayFast.packedGroup 6 0x14c3a986db00f203f2071c02306e6210c40988af07060e3c35380531042202c3a9874d040e1be43ea80e30ba652ec0558315035511260418f1486d7007c06e86db04c6040a187c30f06d6210a219c211040a22221b5c36b061e24121b5c30f051e008c1c7835b114a0c4c24089f28627008c1b9926900460dcc23189ef062654221adc023071226721a9c023071e11240114315851e14a418a40e38cb60a3c011837301c60c56231883a861f12e4147802306e61194231830f10760c5498f852906a6204a187c30f04260844102835b08650c3e18789eb1202008c1b9838f0712228440f8996861f007c06e86a30a3a0c3c3de86db02060dac8d4855500460dcc1c7838911120c4c029436b80ee21aa187c02306e61d4c933893f00460dcc3a99267003e03742f7872f059e47843a286a30a76007c06e839b00460e3c1c48383111225641b582c5241a0c3c49d451d8d46007c2f780dd00460dcc1cd85750ae223fc29d82c511be147439787450ea64784167926711ce0e2c1be887d11c605ec187920c8a3b1ef4a1c8850897322a4011838f10ee234c1c488b723ca1d4c3de828f2352118c465448188ca0a3a219c20b10b90f0e11693da871b401c8028ff886270c4c00f43118d521852147c311051e152c2404315915e204a189c7530ea21b6c3ed875707fe2252188c315003e0c4c06e828f062217bc0118373071a2224abd929b0ba602aca5d887c871b008c1c7831506260a3c0118373078623aa18ac311062a0d6e011889d071a23f218ac311062a008c1c68221051e18242b891b10b6610cc454431580460e2443e43138622251c4054311803e0a3c2f78311062620b4410881310861a8c430817b003e03942a0802306e608c4116835b104e0eb43a9874b253e474c9e28145059e18a418a832910390c4e14783110a3a007c06e85ef11d624143518313115255f441a883686272414351854111c6196c0bd8205003e03740cd85ef0736008c118822d1dda12e43a187030d0648340a283130642237a28ec0230712081400f80dd051e0c440cd85ef0a3a26744bd836b0d461bec98388b68df71a8c102885d0a82007c06e839b0df624ec0a38703069212e237dc541003e03741cd8231045a517c19d898309720524381451d80460a3c1b9801f01ba17bcabd86fb25350f0eaba88e686230a3c3d3819b0c12008c1be87a4851f008c41f87e5051e20c4188838312d90c46011831107860e24011838312b10f0e0118373263e14a428e89750786279a188c02306e6221c1e1837f114a2224188931e90630a3c3f2883f106223f443e88f900460dcc28e931f11cd20c6147883091f3238c1e188f89063008c1be88e28f4f0e0c011428f8fca20fc011837310620a3c405883b10c2209c98f852910850a3e418802307120a3c41887e5127a250c2f187a692872224972899c8f4f007c01183730d5a1e9c94e428f907e27bc41f8831135e1f9444e8943132205ec00f85f30a82008c1b9805312921a9c3a5828f2789250e1c48022927f0e244c84861874a22ba418c7e5107e204c48288fd25ca21f23f2c023071624f441f802306e61f9441d8827263e210c29288308fcb1f944ce89ef136e007c011837312891f9600f8231045a250c4a482130d4a21844bd893b28be1f944c148618d4a066c0118373003e08c4116950924c24c7c94e87530e96146c36d878523a61d5c4a5893f28be218427089a6929700ac00f92ff059a025c9f5877d0da202d24a4c02306e6007c118822d132226bc4a686a728be55dc4e987530f0a25aa4a1c02306e6007c4a18991135e1a9cabb87530e961b6c8e987572b3e01ac465822d0b620a124a1c01f00460dcc4a4950924c21d4c36d87850eae250c27588609293008c1c788e6928f008c1c78812927b20fc49e88a10046251c1c58996928f27ac4f9802306e64c7c29289c8927b20fc4f5893d13e52516a8492610ea61b6c3c2875712870fd4954493d80460dcc294931f128520fe49e846f136627cc4508023128a278c1e189710cb605ec41f89439286265a41fc83f1142081400f85f30a82008c1b9839b046208b435380530ea61d2c94f87c5028a18a4147832912a1251641f88a1040a008c1b986590a4625144cb888f259a02ac2e994bb120125160118943871224024a0c3ed1f7d24f6011838f08de2402032c0651d3524e6354926a926b065c33183832925173e48581c4814f029c2e782a8926703d4013493181924e1a497c21323ed24b62f994dc9253196428d87c50f6a4042492c593045a466c2e68578905f164c41749238b2a560a009c013298924860099632923f004cb2d491d802658aa082c0130209246e009944a8b87004c2e144238026108a48ac0132b99188600986208323004c0c849138026489a487c01323a9242e00993129213004ca6f49078026566a481c013255523ee009917091ef004cad748f580263b1a478c0131d0d238600994248313004c0c448dd8026534246cc0131c5123560098eb491a3004c99648cf80264eca463c0132641231600993909187004c89c48c180264c9205dc013017517de00985f68ff7004c3fd48bf8026460a459c013230922c6009917a804f004c0134579802615e244cc22d11321c9a457c0230712209a456c5750ae2520a455c231045a0cf43a348a387aa4b9a44fc20d21d5))) (q (q (ReplayFast.packedGroup 6 0x24f6330857891bf237c78881671f0524ee7c78eef02ce3bea49bcf8f1de924966858b17065e333231bc6370af1248e48a81910a25244e2e5836c920b48cc44849018586007c151857891ff18fc323836c91fb40e482083ef207523e62e2857891d73d3c88683f1221d239e7a7910d07f64442456c8b1119e02a2010c021115a44aa471d389270d237e0b481632011237611e8d7d063e234e2de857891970cbc66c48c184b6242c45f81fe916f005c48948af80ba56ac75448ada26e0ff47af44c989920f92452c4a91ba1228602e94e2913b241c36041218242009a44cc5ed1b5921de43b86d6911322cc26a4887922a143243bc76d0811218614f891a824b04940ad4859a7c608ca424c38904390d7615d835d058108a6a0482290d95211e1bb8b4a907f324c67f91c71975142e285883e9087138c6a8483f8b96109a284c509111520ee13b83ae906f2454289447d873e11f41b6483595fe2b9c559955715b120c62718b52905b31b42758aca904f3eb40f6c09503d9208620f850e903b3d841f8913290274d548d4480b89d60ad23f2c0f101ce11da3d3ccb529d10a8603a820b06664ab443240fd85d60df407e41938542064c96991948f4b0db402693628e87018c02f81fe8e074dccaf6844e8df706b40ff469f814607fa34bc65b06f24a82349c33b11b91a2e16a94cc846b08d4345816902ca3f32345cf1702ce3c0211ad5231e3901962c18234809b01340324683809a2492334c04d124515de02685768b0f01342c345bd809a58e22c7c04d2ca115d602691248ac70134af1409b809a026a2a4c04d2b09151e0268fc48a8b0134ad84543809a399229cc04d0b1d06d602681b489b301349bb4127809a049a25cc04d118112ce02691b2896301349004449809a466a1e7c04d23790c6e026831a823b013408e436d809a1a7a0ffc04d03fd089e747904683fb2bfc26c8afa838f071c0fe8c0709c230120fec4e72719071e5578ab109b22aca026c4b31c6601341f681c703fa0fe402641c7809a12e40e38e390a924ebc1b685751b5610f4758822723150db602684990cd1089e25c8549275e1d8438992291be5089611f955c83f30dec1ed41f58e6a35320f6d229006a1cd2026c5630a86151c02684ef1d1501362b1804d1b4e071c71c85430a8e151429b80d328fd01362b18225044e372402685631d16071c71c92031d0a152425c93af1cf612c42de8e6d0c96396c34581ed038e38e42de864b076a1a4c2a381f503f213a457d82f906da2c841bb8aee83f31a2c0f681c71c7216f41da81f90a8e1a5c6828b1105f20cbc1928cc8844f158c1128e8b24063a1425c85470a9236cc11393af1cf612c43258e5b02ce2c42113c5631d1611240fe42258ac6089c324804d00660892113c09501260f3a112d2030ac63a1408c84b9163639ec324822500aa193472d81fd044e0f0435c870910e237ba25cc53909ae150c2a384ef097119a69018e9e8a7314e425ccd8f038e38e425c81fd07fa10dc7454539838e38e43348539086e35ea29cc3cb07da14e2334c1c71c720fd421b85388aeb071c21f8e388973158c73584b90a723a922b1c1c7086e38e229cc44903fa39ac6c083fb1cf511261fc84488a3b15f498142e7860e0b9a279c5b1097b11cc04544b98972363c1f88e8a89730fd41f68d7a896f0d24240c5930b6511266dc85470a923a2c73d83ff1b3635ea219c5c5056217921e7ce7f096e38421d3c3d516790e06389882a86d715f401d83ce86b7002cae041c7838e0dac1ad853886d7150c2a2847506d6146428f8baa86d715142a184751b2d0d6e0e385430a8a0d6c6ae8b9886b7150c2a285290a4634fa0e3c1c70a860d6c1b583810a3e0e3c636438186d6071c2a18545071e319a1b5c35b038e15141c7831486b7071c2a2835b071e316a1adc1c706b60e3c630435b838e150c28d8353871e31720e3c51703da07d42a281c901a6071c18a835198c2146c62d43158a4a146463441c783ea145c0f681c901a6071c2a185470a8a318c633847b18b9071e28b81ed03ea071c6d181c901a6150c7398315085e1104279866918d90c562a1854518cd0c4e29a93b084d3393c134430f8d4a4afa163cb7115220ddc549428f85fa577a07ec339070252e4192868510b1038e35988592bf1020e2ee857880a70a0c0454019861e007c011822d0032014c1c4838312b222ac49b84bd2aad014e00c802306e6241447188f9070a0df443e88e700a61d343ea880c80330c3c071825f01fa212400f830f0022097c00c822d010608fc1634083861e0a3c07e80110336008c1a6839104be006411688df0672020ca96428f81fa0a3c1a9887c851f0c3c07180fd051e01d4456428f861e097c00c822d00220a3c163c0831e490a3e187825f00320044224830f01c60844011837304c20e9c1b5875281fb0c3c00f80e301ba008c1b98389071e10cc14788a51112014c3a986db058e03f405594bb0ba6178c45085ef2a0a168444c42c780ea211a147c0e300460e241c78433061e007c06e828f06260d6c16380ab062a06ac37b918701fa01d442e431588c60d42163c3132976174c011838906b60b1c071828f06e6178c4cb8ed908c62642189c30f04be15c418994bb0ac62262189c0e300460e241c78433051e0c54189846513e50c56055830f003e038c06e802306e6) (ReplayFast.packedGroup 6 0x4b0c73042db86c2022c1b387fd05620bdc1e882db2bf25444238896c86c3022c07c83670ffa0ac43e682f707060e3c1e887172a8a4dfc25e805d2c7e5564907808904ca0c8c087810926c618fc2ca84d70c8a161c23384c906e60664284836108e2559447085272a122cda2cace330ca6543c35885948c7f275c496459589ca27621b3c08b01f21ff419583470dfa191c326863f0c960bf417f83d10862544415b937f1b1654fc490808b0ba612f403586690b2a1954b178e731d2207341b38471087a3014a5f8e6908da05146af8c670e46511c2f84e73842e222e44581c29cdb434486a83ed21a539ae5f98da398160dec59d4cf78afe4f5a37ec33d1b4a1b6437e80431cc92e968608fdd0942431a5ced027205a12847e54b7b845e04b49ef829b004d27965bd8b9d06ee2e0a3fec4bd0ffa55ac2d947cd9b3e38646f18e0f1b461f323fece6b0116043c9ca80f92a7e10e425e956b2c8210f467b826511f21ff44f895488ffb09941d086330ffa0c9c19189e5008207bc75c82eb0d0a0dc459a8ba499ef54fc045805b04b233dc2bc4e6b811610e425e96411ccb1934a884171974a05c46158bb51896312455f81472b1939865a18c19182a20545f64e5b91860b72727c0371f29392e461926291a34d9c4684e39840604d441ec52b1079094e2948b2c8027094c0094e33a19243041fc90cc85b74f2c02d93c901d60b6a6a6c2530af107d68818fab21c243c48178037012a07d2218d1031f5643548178d4d006a1c440fa86cf012a000487881a308624402009c2d3002538a617e82c09c3f4f6405a8e1b812a429a708c34129c137fe0f381c28be3152c2f8447d8d5e11f26f9c5f3294d105610384149bdf137c92640139bb6004a6f3c473292d36e63558db892130e3c484475b806e1d6a478c63911e1231e6ed88c68ff7376c3fd4ddf9b463862410c20922d5064e0ca882081df03bc0c940e38682038a041c08308e600626edd479003112c611e84b09ba3080c99e4dc98d4e575220ac53d082921a626e88688e0f0efc3834db98b52491a6dbc379227d2316a1488c4893736dc7f7849b222936de24c84a71fe136ce8708fe7174e128487c4dab97ea0f545f8492da1824fdc81145d1a3a61dfc49692ff051a102c2e84903a852240a6d3c32f199531a619982c718d1275e4eb8aae9b1f0adc6c78e909b4735f41308de295c70ccc1968ae29b2f008c4674d8f86ca0c0a6c0c38f1212532a59acd811669278e4f18b0298d30ccc6348af4929f253c55b48e193b223826c0d4d906f60dd45f74b35968a2cd459b48e1982e2acc6038bf902de2d02051c8e1014535ee6a38ceb06ee34226b8c6a71df21efa6b3ca9d09c62e826afca9d09d22e62458c8b309a1049e04088b11166049c26a4d5d89d6355e2728af88147028c1564cc9824e1252634c3751359319e35283b70aa5316ead5859128320f8a620c2e124193016087810903fd247e357891e95cf2b9c55f481586f22052572cae518912f662fd953a818702e4061802697ab40949fb90d0974f43849fb902e974b43647d190252142024c514496592ca2afa445c18d1115243e0ab890e95770ccc1968aba96ff51f427284e9158d2dc61bc8c36967b0f4c9544b1b86ea3102589c33305692bbe15a8ac682e30ad40b84ae795960ddc55e4ae5a8ce31b20b8cac702e231b2550c13f0282009a0b8c37b0d4e0ddc5ab8171154230f24b2cacb06f62a2a445c1f31116062c4b24aa1825e4dea548c14902e61c043734a619df20eb2131cd7d04c6099c1308d6684c735f46b882631bcd28a601a81f493e70104aa2814293e32ed4551832f176127be11e8257096335f425849ed8a3e319a4f4c0230392072c020890a93cf4e6459d48bf83de02a445f4575921615d2194c3a1117e009c0ff81290651279631988d293c72ff41988cbe93c32c4c58a851b163127760a3889e93b70ffc7a049d995662fe41978bdc93af2fcc1978bd893ab04740a149d38a4e14945a249d1844e4e4a4e7c03b1f15273686090c5219642dc86382412045272e28c8ba686e30e441758370814b02940c884269383002c8c749bfa1a20fec79e49bb8d5e18824dccc172a122ff2264c04d099207fa4dbc32d15c926d683082731e3926ce1fe8f4c9363409486c82711e7926b61638aa0935738846b683fd1c7526a67d78fa507de3e9a4d3cf1520520fc481349a5a06640a41f7902693473fac7cd8fe29343082c510493ba96e377a49bc93b126d26762e08664932b07dc91f498980ee284a4c1d34908ed151e2a3828093032fac32d8c16927b24f41b845478b26151a4bdc1632ab517c62f885290a362e924bbc661123525d6a7991aa92e71644ad4436186c2140cb2949718a5253ba4b6c15909dd25a62de85e4921f02e448749678cc6506a4b2c5bd0cc9258e317825c92c346ac99841fb83d607ec088495f8e8609524aec217038904e62bf8138929b0e8c16c919500be25324adc05f04b522de00a88b692b313b402683e492af01dc51c495593f20cbc514494f865e2f824a6c4b104b522962c288a4929729ac503832f14c125262e08578916f002c45b49478c6a15e24a0c9411f6e0fcc7dd494187f225024a2c94520920fcc828494587f20fb482b41fd83fa2be468284e11a1107f60fe84e709ba343a4a1c5190a4a345a49fc20f1405)) (q (ReplayFast.packedGroup 6 0x50642ca8c0709d62aba3c9c81d22591a3603389028793034402542c7858e26b4581837515e905763c9815d0d62253c1e483b90e2e357c21b94c687931e4c0ae83b90d62253c34691e90ca61c5c3188d5f08d615241e4479382ba25d43c985b30b260ec42d985910d622a8c21b855f298e079c6c595a909c62eea4bac15d077211c423194031b163cfc79d871718b64512122c4370d6d056e4f1824502b502368f58167011924de2e686648b3356ac2cc479388de057225dc3ff1ecd12ae1178d3c846b0db429c860682bb2edc6b18b7f23d237fc5de8aa3177e2ee45e086a9041e1494a2a87b90f821e643c9875517ae2ed470880f909121c5c0ae83cb231e011c2568049126e058c09a8f8119ee08d20aecf6b07a612ac0b1815d20ba04d47bf8f7909762cbc5dd89751d5912ae255847923424cc4233859897af2f045dc8aa32c1a56545d88b2f028e1a5c4078bb317ae500a708cbb517822a8c51290c9011a197438b8301176618cca5c4dff96fe2edc4da4d639ac611cc6c54da5977a2cbc5e086971765358e5db86c10c6251fa5dbcbb716fe38c4674861f176f2dfc57185a11ac636945518467176d36965bf8d8ba8063d1a6b1cb7f08e6500c7c180190c122b8c78e88fb0b6a389a133d0c91e8e099c83e408da19202347f34ae395c643225dbcbbd177e2edc10786a924ad19a633481fe9abf500c79d43278c6e0c9a2ccd41907c63af42cc832695df18146af49b5a19226d41378aee9abf03dc16f4d4d8b2652c20b3c16902ce3c0a69eccb90af134dea4d878c99df33bc78f82611e6133be1368267203133a631d864312d132e62e485cd0891047608e948497af0df410e4bc389023cd25d3c52915112e96106950c973b146c9d5892f0f6a075c3d0921695df09b47c04ae39e8e09b48174abb8e864a02267c4cf266127c603d8f3a899f468436c84cd099e166ca1149e58bde199a4f0d61308ed272e5cc8d0906ea33aa4c2c4750a4a272a4bfc5ef19190e36802838d094a25fa1c6d005130a0e324a2c9e109c2251236fc9f113ca1b7c6864ab19a3a146c68a49f38d4a0f624f8ccef13c9275eaa889cf86f633a24b6c3630475251669e851b1a6d06e60f78dfe836306e40d881fe8027358c0094699804606ecae543298c660ca2288c9150a211a3634c868d0ca51bfe4a286fe929f1ac4b05491389d2136c55843c98792447a47fcfe1093a3f92470c20d010d19a62848cc88b17171c489450b8d663b52281c6b30c66384227fc5cd0b9223fa25ec3a10c6616f21e4c3c922360fb489043c987e60fe48894363807a19a2132d58728fd0916199832d15d505c66f586690465004e0b884bd0025056e4a789e280270f44009408986c60bba009c0890c92004a02ac0550b161c5412240138026140c15d828d05820e0c1b994db09fe5514045808909ae05c4285847111c2099402d83c923f2056c26382b1173a09bcab348e193b254244f18b371fa62f8a1e4d54526fe022c9e586d9240a553c602862f0332191428483c88a17004c28182c107060aec9bf953f011205c41d088e1299a58f42c3450389fe1c5c045937f2a7e02240b8801308e225b423383a1180a593c81b85030556553c2e685868a0740dcb2783a11c96424494485870a161c64281844a925b48f48f787ca89ff05c400990c11f4200dc8678581011603e4aa2892d204608ec0f68711218a1b3c000819b13e63f745d2819f09fe432a498c6331189238641a82f70e8d1c5e38b89f0915f00f4727408987a205c404484bdab1e022a044c4bd02e202246b59052906b0a646a641f58ada16ca044c013011207d488290e10b023eac01b8e31011603e4aa2902f04764fdc0f6871121e21b3c000819b13e63f9c321863b0942163c87c41f58112004c25e937f011616cc417856d2c5e10442388b7e811305c47199511011603e402e963f0112194c02086b1106a43848178fe727ee07d4254842b220120d6045810908ce20d445795ab0b2a0ac241ac05d115e57f41f247fd87120b023e6c2f72bf11c5e55d8c2b06622afa37ec037139d19a601a80391f2105c60098e2907a205c2323caef157d05c6325864d05fa022c07c8347067a0cac25e806b0c8e002c087810908e22dfca8881f502e21b6475480a68c8f022402e95108c7f4844225459f83e2465226ccbc3065e2a92218caad17ae0cbc5f843678a522a5a1b0caa906ee2ada16dc18f06d10ac64eb8ae319720cc457c4013aa8a4dfca9f808b0ffa004c020830113e602246d288cf042e016472d84d91d21004e1e883672a8a4dfca9f808b0ffa12f41588d8b0606004c16d8d6b089258bc6c742db856e1714483892106061c5c2e982db04ca167c2f390531186533426b8f2f06c624c4aa48471087a2764a5f846d272d004e15b954f00264f2494b82ee80270adc17580131d210b6e15b85c5120e24846c5871701f2551c2ce962f04ca3a446c78f2f0b0e0db431f84310d621652158c3d10ffa0d9c38b808b01f2174c25e837305620e3c17b87cd05b616cc6b584490c9218ec2c992630caa0c8c238843d06c216547f39101095243822cac4e509d220d21b0c92d0c7e2e9c5718e691a12590c5c142db86c2022c07c83670ffa0ac43e682f707060e3c1e887172a7e174c25e82db0e8e0994a8e95110c7a19142de85790ade11c42f394bf11c2) (q (ReplayFast.packedGroup 6 0x2c3454f80e506112226318888893cb0aec5bf485d803e264442e89e5132d3dd67ba8f79139213ac4374f7980460dcc00f85ef2a093dd64c884eb10b93b2e271924c93cf11cc765832f15922ae44f38ac09d9730cc6168c1b13cf22548e792fe90af067c42c43d790ae279a114c08b02b904560bd8209072e1a947e9852906f23b2c40b87ff24ba0f5c01981150451395e2c88e569ee3127409d4eb585f63ad2269c3dd09a526ce1fd89b29e7342f479c827120413d06a0193fd1e8126ce1f68f74904f40c4884882721e507264d990e6835f085c0e4813f028206ba79acb572a122d324edcf3507e6276a7b3d48d18953d9682f8fc303da45727b0d20d15e524de49b836c8b132dc462642438b12090a6cbc6d91d5106be0df8d97035d126e24d8ff29eaf160c937948089ff13fc2bc4413812a104a7aad3012355151e2a3828a9ea756ac9cd4f519ea2149c2928b5a9ea331b42958b569e9f17b4621493d85ee24f279bcc5d2a1231124a3c94709a926fe77993cf2101141e4df90d489230a6c17742dfa6620b7c57794c8825704ac28384909e6b3d2c1fa90ec9e672f346068bdd28e2300249fc0bb27e9089667f8cbb044a324a433c867127d3cb64338f2d041629ba798cbc10a522ef2797c5230a52304240ec20310393cb6433893f15fd3cae35285549e4329b4537851b14e525c64b894c2987b2d5c636837918793c0614f82bc8ae715cc813857f21c9396e12393489c9f08040e294be927f084c49f42d9a47e256c16c4e419c822a4a693c5bd1c9d274e29d853f0a82349a42bc9d310ae305a50eca1d2b0d37263198f20943f147c50f48d38c8618ec4694d87aaa654da45fc8bf206d27d64558578871b135c1c64931867a24c24f5cddb1cb5247e35489f480bf017c78048458d62211223ec66108f924762b8891e8463376c48e41218462048247cc22f11f1272600c847313d5265e00c8473132d254600c847312a121be00c847310dd230600c84731391052e354814a845b08b44604a9189c62a42456c081115924a629e8928920b13ac48248dd84622372184c3750611315e1068dc893bb0cbc4ee49859b0e261462b47c38bd217ac3e14f2781a6521250ec1ef03ee287242cc03510b13c9660f82b51849242e48581c8816f02dc0fb936e9e4322fc19245fb841e17ea78ec24728313c669b382510d2a240a78bd2152c911d7e01b875e8c6f18dc47a4a67849e0a0a50cd4fb1432299c1ba8a229e172cb454f837b16013c2603b91989cc31b643e58e609e0b3c0c7f583f71fc53c0616982548cd310e476a44c7801e50f2262c4c7098a19a277dd0310f46438a458d4b71ac222c276aced51df30d2400949e393c63e9277ac7fb27f53bcea938eef9dde0fec8a24eef9e7e0fd486d4eed9f964fdc7f04ed58c963b52773d58101e603dc1f24ed9aad2441a76ac64d21013b1e1cf88731669274e4e989e68aeb05042ba4ebd843614d49a94eb585e6576a758c53513313a96ab2849f2add3a7e018803b1e013a6eb2595869d1f0cf436c4e8b885a1f2a743d02721ca09c479f4e85835e0d6a73fd33123424fea3fdd23d2b561fea73dc1f103d2070a24bc49721bd39ce95b92b29533359c27584df1531398622782552a76017c2304e4f9c9e0db2499c0f1126506de2f785ed179106be0db81af03fd393e2588606943b02a4459479597362e0c50e8795171938ce27683e49c532ffcaba8a3093cf279c6034cb59a122e641bd8d4685b732d4a7482da9c2306342874c579756147c5d14823885a208a3d3c7a727bd30e662b8c4306ee30e2702c473167628c46038c0b25ca2f9a53bcc1f2552310a27ac01509e9215e2958b408d3f0dec98f40a181421a7a422c63128810fae1f283eb2881177e5c18d070a4634322b7ca1d14ee148c53e40b38166211442b426788de099c2ef86af0c6640dc0fb865303ce07bc1d08473003237fc25e85f70af215bc23284c89bff1abc6d2c473003218822efc26708e600644dd85e30bbe099c14487172a65177e13382890bbe584c1be95951e2636926c5c3dd09dd30d65658c351899358e03b821323e622426afca8b065e2d2251fca3f13f534f662682b518d929863538a6097772eec56343b78d4a0edc8084adf95be0ccc1988cb295bf2bb41968ade98b728ec5168377145524de1b2893697af2b1ca848abe977731241978c30947f28fc5214bb7977a0ad45da495592aa28b2133c5b10c3e19241334af580ee2aaa4f1cfaf07fa3bca4d6ca2d281e28da4caca2d14260dec51d497594860ad452340b3a23602cc7a847e9806e1fa245fc1f7117d23465da9509177920761028a0c8bf7084c10489f68bbf11cc00c84d70bf62074239801916fe177c47d481d96fe177c44e45fb89ae0a04133c26727721b0226cc4312c764aa426c436186c22aaa133c46f04cd17d62c18e05047516562fd88d088fb0a74a78426788e600640ae891f04ce08f46be861d095618ec6a682b905ee57e44ca949a84cf20740ae859504ce11cc00c88fb0bea5854718891f0c7612ac224847d0caa25d43a382f7057125d60ad89d905621a94292854d0f6e1f54337837325ee2cd240ec15d103a08f46be861d0d0625d421d82ba92eb20740ae861d047a35f43418d4d12ea4cc4a8f4975851e0ae240ed0c90b2b11cc00c815d11f62474b0a83b1038e) (ReplayFast.packedGroup 6 0x246a048c2bb051a4aec0488aed1966051ca6d8b77101e3372048c51706e60e5c29d847329b6213c2a987b50e7e02445c58b8117122db41aa865b0bda0c2c3e2409188e6213c2a987b70de61f0429d8fd302f62e7c65f8b031a06266c4cf961f102e00cc0988090858b004c21a827d058a042403f8081021e0ca4085885108e2045400992bb04fa09fca0c81fd0612183c03585a1206e051433a944f0f721db42338c47157e3b2c62143098b42004c13f827d08e210d4307811525760c244c888be8613004c95d846719fe2bfc0358c930736039418494191976051c624846719fe150408582bb2a820a34a6d8383170e346c66f817b0e824c3a184c1fd1146343a08ac60f086a004c238827d0b4211cc184811510d62ca45639541117e0dcc2f98ad8822b0c2408a8109002611c413e85a100d611cc3b48d4f08ce138c69883d513d64b9c65647699cba0cbc18481150c1e004c95d847104fa09fc2d0806b0ed2217400f88bf1849217644a85f30fb20dcc3b68c3118c6119c27d8ecb18711da672e832f0612183c21a810f0212042c009847104fa01fc04085a1057652ecaa083730be622fc63c8861065117cea818894861304543078435021e0424085801308e209f403f80810b421ab42f982c506521da444887b90f761db43ed885d0612214418885e70bda58bc2338c2090bb1684035885d08e631942338ecb18a92176009827d058a042403f8081021e0ca421a810b10a3218415d47698d5a01ac3b4830910a2137c3b783d508ce2172428cad710a22b1242ecad31582214614b93a48ed311cc4bf45f3822a183c72e85a100d611cc23385f30ed22ba45868b1f0c5a137ca1947698d5a0cbc6628cd309d64ffa2f9c4710b42004c13e8e5d0c1e04542338435021601ac184801f0be6513c3dc87bb0eda1f6c3b482bb2a820a3445f885110ba37bc56b485d865e21ba428cad3065e31d23b4c3110bce17b4b178c208be711c408a947f0b42004c2388435022a0c2408488c709ca13ac56a4309912a1f843ef83730f7a5504a3f887e822b119c318801304fa09fca0c860f086a397408592bb08e216849d7885d022a17cc15d94bb2a820a343b4837306121f84a6d8383151a2b747e98ace861311cc57494db07060c2459645f388e62b244698851117e279c188840b0fbe112c3de851723b9045600992bb0c622174085832f022a2bcc2f9801f183622fe461962e8be70cbc35688950bde1f7c61684eb24bd0456197810b002611cc07c82bb2976550414683730ed221bc3f08953198a536c1c184eb01ca17cc5ba8cd9022a32da3f0c8950fc24982437c38329b621ba3b4c10f02121da2437cc7116ba3f4c63e485d82163e2c42e832f198617b4618954129b60dcc6d68b7290bb042c4698ac72a82536c1b9879f9b5a2a723b4c3a3052e049a307c4350216004c95d8471297e183c3b4820d29b62b1a3b4c013257611c430794bf086a042ca6d8c488c1f11c400992bb086a042c1078215297e536c55f4435821e042c00992bb08e201fc3078435297e062421e842d1c9e27a40c48473027e10cc456460f8ba6004c95d85af08e209f42d0885d0c1e1da4469944921123dd428b84d7021e042c00985af08e201fc040847308ce10b49d789230e4627a42198a1d09ca25123b4c5d300264aec03f808108e621bc21e842d12462c94087810b08e62cb4975837313d23c2a307c8bf10ba174c72e810f0216004c95d85af08e209f403f80810b4201ac239860f09d6232c65e89970732051c233843d085a1da49d78d01124618c468a879f192a03944278905295a04bc2e78b88919711cc27585d3021601ac356832f10fe1dbc4a887b90f6a0f4c233876d23a633146f78cd30c621e7c63d82cd051a232a3cfc10f0212004c1d1962f274a049c14b8de68c1f004c13e860f19a24e92307c5a1002609f423892bb0ba6217423393af085a042c040860f0f3e135c7ba8d6703f9183e2d08e5d0ba6217445f8467065e3de430794489ef313ac42e4d6799a228724bfcb1f08ce137ca0f876e91a7179c2f785ed2c5e119c569476983fa19d4a24879f0bce17bcb178ad08ceb11cc68884671a021da41ea86750edd1e7e3cf85e72c5e119c4bf485d90ba22fe009827d04fe0b140858081085a334445f485d8ba63974087810b00264aec2d7847104fa01fc04085a108ce10f421693af1f16217426b8f7511a633449d28a1d28fe3dfc15b8d6706e63dea668c0130b5e23e2469c4d71f1a07f242ec47100264aec2e985af0b4219247188cd110ba234a668c47100264aec72e8f8b0c92119c9d7842d0ba6042c2d780810b4201ac3558f7919a22c2c2f6860d0fb21db49268f8d163933462388013257639747c586ab0c92119c9d7842d0ba6042c2d780810b4201ac1978cc30bda18343ec876d249a33447c6c8f914393e2e23995d09ef73dec94c8ad89eff0e3c4f44e5d88ce004c13f810b04be03e49d786491efe08bc7c58e5d1972246a7c5c5af1f1638842554f8b8c920fb471884aa9eff3e2c7bf90b1215e0fb48594f7f9efe16148604f8ba07640e41f6903c9eff073c7d04f7b865e083466185ed2a09183e30785ef18e925fe27586670c1e25fa465caf3056e0e3c4654af388e657d2465c47307062bcc4658b2c95e711cc1848ae9196e2dd42758814861311cc1978adb15e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c4aa54323a8c24cc4191434fa96e4cea190cae700ee292a0aac155064109a6134849721c109a624e84a321f1098e12f801310e5000e18082f90006098c1a782ff10ba0e84134839f073a034c59a43a184d235f41d0839d1ca6390c4aa8307154e01dc0458d7490bb000c17f83a1073a1c5c70c434f80060e841ce834f01961c5a1a7c2ff1c31098e3248e3100060e8417c8d7d0c960d3c1318e191c2e35b41838169154d0d3e009800385fe218442e93d504be0be418080230b5e15e42da8de31afa38647078e171c3a0d3c183800290c335f411e82ff0505217617f8dcb0216131c79342ada80e0ab218ac31513da31b2428c3490bf105be274816e908f00dc5cb4839a9c620c602d85f88593238c9c493f5035d087e10f82c9298d205e40b84a9094e440240bcfe709463fa23eec4730fba2aaa39ac399072a30aa01ac0350e6a52023eecbfb17f22fc41078f0c8c2f4a543ee427780f6083435585a904ee0d021dbc149040614841db81350c2d1f161bb886c867f15b419f855e8ed3135c0e389730ca51d7e27e859307611d0621e82bc8e7709e400946fd84da25ea375c0411ac11b06a4085830b6e025428187091eae1d8c9be467584fa004a31fc091011518a60cf85028c1f196c1bc96428c07008c6c046018d760ef216fc2df0f95114623184508bf30a0c00945198046243c8bc4503806a4fcc96544fd84be004c4e8446d88da02da257c189002511a6145815c886b13ac43f43b782fa4922164c5011991077611e9348816f02dc54541cd847a0b2205bc0b716ae2d6c352820f11221f043aa81dd039a2cbc1a0939d16990c3e3199332839b02dc5ab8b5b0d4a07345ac88910f821d541db8b4d061e2e921dbd2bb03b90c3e19580b716ae2d6c2758b4d1e6a357c1b983770c662d2c185c4fb055652e20eec1dd016e2d5c1078a1516b61a9444887bb230e01dc27e87b50e7e13ac0af83d902062d3c0eb8e5b247a357c1468b4d0d663b3ca578b4b06e64b420eeca1500ee02dc5ab8b5b0d4a07345ac88910f761f6c8c387b90eda13ac59785a9086a1a8430892b50812462c06c875e839b02dc5ab8b5b08e628540e6830b165e01d40afc6a5061e4b8c0ed81d503ba057a185c1cd08d22d4c2398a1516b602dc5ab830b076e2d240a3830e876f4f041a19419049e020a0e6c46916a618c435780b716ae2d6c352820f061613ac44887b70faa12bc5a88f512782174c1db95a30cb62d540e68b4a895f02dc5ab8b5b0d4a0cac44887b50e7e13ac5978b13066212bc5a64469816e11cc50a8b5716b61a94107814909c215543da873f08d22cbc03a8b13257a2d341958331095f2d2407e8b4b06161abc2a28b2f10fa004c43d85032cba0dcc4e8859305c224548df8b5488d302dc5ab8b5b0d4a083c27085550f721ba42398a1508d216c405b84af0656146431484ef0d8114660a480b716ae13845ad86a5041e15543dc879908ca4fe45a744fda3022d1a21aca1500ea02dc5ab84e7041e2d64354958b27064b6444285a90f6a1eec1e98b47169e546c3d091870f9619ec350840b082e075c5aa851909f90d0619983ae816f10d41a09003016e2d1c06e820b0c022d4c0a484e310710d0605b8b470c022d4c0a48b4d08e228541a085f900ee4d7c37591870ead17e63008830897f1d3c37484698292138c9af434188e22854358820d016e2d1c1958d5f06662cbc5ad807720021a9c1858545075a19741b98b4b09f60aae330824f13e90a860098f468443004c0ae40b785420d041108b4d07460c2c43e84690656357c12386330d621d1c1b680b705d61734155891b234e0a1a234c221169a0d0450a860116a60524271935f0dd21d3c4328b5900ee08342348b4f01be2a42150c341142a08845a6860116a60524597833309c64d7c15086eb16b2461c44085f8868308845a6820d0c022d4c2398b5906822cbc1998ba50e9e1ba41aac14909c654c21a0c221169a18045a98149061658bc123823d1692357c271862d27421cec3ce93f906a908861108463169d088611091b1165e11bc5ac860116a6180c50a958f06560d0403d84bf1691180e3008b53041601d406f81030da61dfc9294601886a11bc105807708c62d645a78601169a08845ad86a3110a46c45974601ac3a00941e994991abd17e62348b4e87375664932435588d62d3a194c0df23261c04369430b86aa1684545832906162d5c1cd8a1500ee082c2318a1516b2179c5a791930db61f7c30a86a316b50e6e185847116ad0d56545839b0bfe2d1c2fe8b4f06160d545ab439b95160c2c5ab839b0c0618045a38b4f06ab0d544228b5316a237cc21ac47114290e6e43e857886ab0cac1948b590bce0d241a38b2f169a16a44704329861611bc5ab430b8a962a2c5ab8b5109ce0ca450a830b00ee2d642fc8b4f13e62d6a194c329165e11cc5ac86a90bce22442d48db0865313ac2a586910d2a4aec5a68f35056a0dcc1958d5f2972211c5ad430b8d52179cac587b50f761dfc8c387db0c2a0c2c5a38605169e0f64188c3f71c490c2e10780dd258908d62c5823486130d8c37e42c5982e2fac5a08115914e4792048c3d108ce02441848115086a042c00992bb0b4211cc6258abf18861aa427585ed24be1f7c1884091858a0c2408a860f086a397408580130b5e01ac15d94bb2a82119c31f8091053a) (ReplayFast.packedGroup 6 0x174c35f49ed8ea61ef421a455988e24e74622888b17063424686852915f24e746478c451a1a11cc68589ed1a12083ca2787b70de603e40cd80cb0ab2174c4f98cdd0dbe51647e991ed137927ce1c196648ab3183c2ac8cdc93db2be423884eb1a1127ae075824706765144b1782d7012254524f4d02f220a3eac88086c121e1279e140815c93b740341ff900893ab3f241ff8fc69247092c49146c99e221b2477f435782f60d5a4d5cf3b219a0fdc861421f981238a45f940038006087a4cfc00313a90b2600182c88143000c05049598006256228cc0030a3106be00181ae823b000c08e499b8006349a49bc003126d151e001854689ff000c27f44c5800613124cbc0031d0926460018aba8957000c2554985800632e20d8c003036125a600189688b17000c2c541278006049a264c0030991257e001895e8e87000c3a147a580061e92116c00304590136001804c8d07000c34145878006161a2dec0030b79163e001858e8637000c18d409b8006026a2a4c0030a91150e00185428a73000c29c41b5800606d225cc00309711fb600187ec8967000c2594449800611221b6c00306d907fe00181fe92ff25fc27484e31a7125fe58e84db1629159e00185668553000c0d68aa103660132117c22f0552092c2bc42d580060b54341497b930a49cc23a8d42928b559477d41ab8a5208248d491d1035524f610592c492474cfc4f54589816e16242834909882e1f2a457c20d2619193e05b85899636162211ac0030c9e08d23c9c5ff0af11d067a681631fd91c9e1018f928e3b000c3418844870f0e1c0f946ed88e61814821951501220a0a35fc7b70de61ed439f86bf03551b8ea7182b683f314a40fc46bfa7ba4c3a30bc32f1ae111161a48383046d0efe8ff866c8747000c2618566873f105c230439d84be004c393430b800633a2153c93d0721098e3c9826307ea0fb47ae4263a2560fec7af42378c660c2a0fdc20b0dda4d7a0f9c29506d207c430b41eb887e1d020e1c5830afe442a0bac3bf012a1afa004c17528863902001c2631bc6000c2148439087610dc7158e3d1b3e1b0471a4003800635f400485a1047a17e400185a11355002600185a11df226aa001c1c30dc638841cf83a31c76387470794051c56000c96793d5054e38f46cf85b50b020e7c1ce82631bc6140c7ab837b16e1000e1d1839f280a38ac71080090006367c01b809503d6066c05a86cf0e223884131844483d73b5470e81eb1afa08f4140890883d7002400181fb073e0e8c8d38e9080133b540f5871d001107ae1d1839f280a38ac71080091bc6377c2c28502838708dc14686e303d607cc00480ab03860adc4914237928a1b8c710800304c638746f188af1b3e38f441587110d9e356411b4945928a000c09782631c42378c0e78d9e928b174c14686e303d607cc15c80090156070c491c0b70e3b248c6de46e3860238ec6de8e211bc64fdc3248944888b20ac6f14237887a38d20e7c585006e08dc388872123161c343e886cf0e121c740e786e3088907ee04881fa8dc708148da8ee11f6a1114371852b0d4626f49c791c892e7164c69b4963898647f24add38912b91b260cf8f8687830f0408c86c892ab11cc55a4953aaa225465ca837716f1253e8ac83f51f0d158e10c81c2867f27ac2b181e9067d251671084a71c6124a62c088469247067470e45218ade288c2908a82921f06dc96142cf8bde0b3a485c33d206d227630f889c8d3b22ac34e46358b0246da1a0c20d06810b7e07b82de8aef000c2bb42b38a4a0aca269c63509a50c261e58308884b03c421248679e5a20762a588668253082440e40898252022200ec4730039035602280d50df706cc00186fa8297084c0a54909873a3b1a458d5cb11610fae8fa83ea91a70e9463448cb8d4a24a241ac0231215146e117883489f3196428d84f8917f065c33194f0914f379414548a381961da623987690581222e23980c729b60e3c3b448898676216e2cc8edc8ed3007415b46eb83124e2234ec6330d2515d63588653129e258a24bc529092346a43078fd30f6e174c14686f310b60aea219c5a105150c9e2e995b48567083c273901084f3276c8744175840608141038a02824b34742948b888147119c7a9401d8b8a08bc21982b30122004c04084832c62049413c80a30d1e1a1434888f90b3a47a400e847102ea085c4458665241613bc14d8496803b0acc219809100260204241812504f2028c47c824f049647a42ce963108e213bc117801d296e1bac444401d9b1e0c0c00e8490824b0acc04884391145028e2e288f90b2e16741598013045e092c051859b049e10cc13c823d1afa120cb18807f0102161c2ba83270d3a0c0c0928c048d3b0be4a5b869c8aeb05d410b89091e2e1e6c2ba4327845e579c4588b7b06050ace4538433043a0acc2e2822f0ba658c423893f5271207ec233843d276e12ac3218649120e52fc29c858d0b5e164c3af89730caa58bc3b483271e660f5c8938c6702b5229e32582b3890619a4145843305664e2421c843d08e24edc27e83d71db1228e76a85f88c0f16fc303484981d6231a1a2c34510910a2605b8f5118c214a462e405380a60a2243ec25f002521ce21587ca90df13b4ac3486d989a30a427b8a4a90d73e748324861839611b242ec1cb016d17c60fb832512b5125e45989468743)) (q (ReplayFast.packedGroup 6 0x155c2978535161229d4690835b00ee13a49ac8d8c87030c042388463025e150429e81d303be07841c08b0914ea348427485628703054c23884630a8249b48d7835b05fe4d6431582c713ae254a163c70b1b4239c472a8de91aee56f413683810ef9054e0a9846302a610b417c812f05fe0c041f091af2bb61074163835b1cae2112163c42d02a60c041f091af06b60b1a20ec67d0a8207640e986790a7e347c5c78d29157633921f0c5410a7a114415f8c50858f054c17f83010c560be42a095db07c246ac1638b0519f21b7c660832f1ca90b1e17c83012bb6054c17f862b025e19f42a081d903a619e4163841d1702340caa8946e858f19f42a081d903a619e454a8b0f058e51ba20ec2f905fe054c180862b07c246acaed870b0796150420f8b95198e11c44e7841c883f0be417f8153060218ac1f091ab2bb61c2c1e5867d0a82076462b8b7916de11c41bb841d865e4d6447543e18cfa15040ec853f1a3e2e3c67d8b0718ae34a20a9c2f90a8214f429d8ac502a6348c695841f083a277c2a0853b135e14f4695812f0cfa07640e98679060215e4aed83e11a66339c5508abb1725277e29d81530a82277c661853d1a56107c6918ac515d20bfc32286491616278472f8aa71ccd27862a0853b065e0cc467f8c01060251344f04ae98a8214ec3858b0b0a8214ec4d784e90c623a8ca3b83f1008236324efcac505f20bfc8d5415382a6105c905415388b22b14af3841708b22b14340853d03a6078433c853b13be119c232841b05fe2a046aa930718220b9426a81ef03ce054c32484b905152b56b178c9a958b14f429f853b13a6105c6a54abb86f251ba553c3ef0e1736847118aa7085210e455d83d1279a1c2c3d7cdcf1bc215946dd470b886e2b143858ad50f5e2b5e6fd83e51be92b5677483e51d851ebe29e853b0aca370475d8711033e1ebc2964ac5a31e003c5628ebb1bf615947744ac5894a127c5628ad723fa2b9c2618ad507ee573c2b28d8295cf3adc2b28ee295af3acc2b28ed695ab3abc2b28e98958b35a46fc8df707ee47f42618df095773afc77585651c012a9e71184291c4636847168437279a10e45538e3e955f0b0405b4aa78aca36ec6fd83e5094a19246fc4949929211224a3c49f2b711416298818d04360712211c42311b215b42698461128e14142c3448bab7a46749f4411b8c4e046c2454a918ece1ddc2064a8b881a39f237dc05900ae1bea533c25f0f452956593840c9447150429d8d228acb150417185650ef92856389882b1bf126ce29f853b1aa123de2a0853f28891dee3bd841709291dee0268ea70a8214f429d89af1a560fc41f7841d1b223b9448d801287cb02542a0853d2b6e1cea095c3ed1d5e57c41fd8d98809b130c22c83e513a604ac2ae804c8ee73a4c1fb8d788e7714f429d95ba8e1714f429d8d832b8e3642370d5bd0ee64aca137c26f1ad209cc700426f84de09b46ca46358c6a103236bc2e30c6b1dec31a456380ee24f495c816c835f0e2c0d785628127024c70d46d38a663d5427746bf89d6137c58846038192097c009832b27ea4e249a6854301d6089c94083b08ab30e3c301454988e6542c2398333065a2ba21f1c14507c615240c587188977084437043b99ed60ee41fc89b287730ee41fa83f31edd0ee625d913a828b01341f240e3995215642d083b9194e0b5c52a80e3191e2b540a28333179601dc9178c990d560cbc63b8c23088a320c32e87530f7a50e42318ca48ab3308c56a814501c6323c1978c7719520ee4653833317960b5c52a844519060ddc35f8ca52aea156235fcad5028a038c647832f18ee32a41dc8ca706662f2c2228c830cb61aac16b8a550cba1d343ea83770cde145c3a987bd065618cc74a820b003e14a479593ab16ca135c651899923d24d1c55043b9828a2b540718c8f065e31dc1998bcb0656007c2d885f718464f0453388f681c71acc0a2832b238a32a41958ad516ca1afc5e5833118ee03f464183b9194a308c385838905c2038a35fc893184505160a28ca505ae295456a807702be32a20b9c07704161ee43dd86e9230e05cc34fc1db12790516654855905ae295406f8ad5041601dc49e8a910dae1b4c65086e90efe11bc65386a3261638949af83d3028a21ba2acc463193111ae48d91e886cf14a435f42d785ae28542ac847305ae288c56a8333194e27b45d242d788d603ac16b80132996288c2ac84710e761fec58c8a9706ce1a7a39dc73b074a11cc6a28b15196a499c3a887db066609dc6dc823d2692348a511c46b05ae15645e58a2308e2301a511c0eb0026532c6d18b3b155e0e9406593f509d6503c19582b12bf20b841758be70e16302a44bc5ed25251fee199880a8e7708541068b148ddb1f6c6dc446b8ab20b5c5dc847318be1aac56183410ea21f6c3a987bd1b7210d4627846b18b90b5e2ac801f112e288c16b44ff8b9a161a16bc73b0dda13fc79d82d705160b5432487fb150743241fa90c289ff192c32682790ff60a1412584fe8e772a0c075873b00fe3aa41e880911cc92a0e37683d1012203acb2a95488ddb27ac617832f15850b5e075962f0dda0b5a511c849112d0d9e1b38b18943b369c58a4897912e28562388ca4912f32a444b855903f22d944458c22912f156456a820d065e31dc21a87b70faa308c445844516ca320c294889713eb) (ReplayFast.packedGroup 6 0x373c75b819f095214b43d6875d06d6192475f418782863684ade87790f5a061c0d186490e163684370857d020a3b9439d8ddc834703142ae8143020a1c2c0e98dd9093a374c3248ddd07fa35941f781a31b99074e0a1870b0952128476681d303b3192477241d3818a15740a1870b07fa36441f78ea70347130c6cd845f0745061e082870b1b423b6c6eb84a90e75050e062852f028603142a0853d08c634820a1c143030d047e082870b023e373a0c3c0c50a8214f423185351721050e062867d0a8214f40ec867902860dcc2318d2f1ba22c220a1c0c50aae041438581431bae12646e98463092a0fe41f680171bba47d46e641438e1636840ce84a71ce903160a180c50a6e14ec29e80c502862e8c0c384751c6d061e29e853b1a7e03163858da10cfa15040ec81d303c219e429d81a30a2e10ac21e81df018a061c1638d231a8e0e04675846708ca067453c8d450cde1fd43f587f30db61cfc3ed8359051a48f407191c907fa040a163c1051b7e077c0d1843d08561c2c1e58da12bb2128475985651bed061e0ef81a30856050c6d0870b006e14ec5cc81870916128475941df834610ac0a1870b0a7e14ec23c82c717422e640c384a703bd0b1e0d1843d0856145c6d0870b006e1a0433e81d303c219e429d82c71446351c233846514f2351498387a30702067433787f30fb637d452a86e10afa18321c0c1051b421c2c01b8dcf14aa3782163c1a3087a10ac0828da10f5e150429d813516161c2c2538da1033a0f340d1843d0856145c1638501020a1c2c1e58da112da2b9c38486490ec656f475f8aa71d3211742c342c79b421c2c01b867d0a82074c0f086791bea37e470195910c920a4c700866f07fa1b520d1c2c70c12050c082870b1b42150429e853f0a7611945c98c530bc60e041da81a323161fa43ac85690f1212146e9819f1d99068e1da85410a76050c16384651726068c385867d03b2074c33c8d3328de14ac2508ecc876b1c2c1e582c70a82119429d8c530bc6112c4e98a23091a34cc2a0853b02862e4c0d1870b0cfa07640e9867928de14ac253877b1db50b1e16385410a76050c2338b9303462c2c33e81d90cf234cc6e88a22858f1c2c1e5853f0a760b1c23b841708960ed463185e50c621acc2de43b58e1611dc20b82c7028604146d080370d02074c0f086790a760e241da81a314422ea424593071b9e3aec25481050e1636843d183bb95ae36ea1dac1050e160f2c6d08e711fbe370c1f28e76834704146d0819d034637621c0c10507023682163c2c7082e11da1c0cde1033e3ba2163c1430e160f2c33e86790a76112c93685d316fa0b1c1c08d5b1a32206c33643818d024a4c340867d0cf214ec68d866d0fe61f6c30942c78d0214ec5108ba92af62e1a0a1cda10e1600dc0cd8143085a122c716414383361c2c29e853f0a76050c21585331a9634fc0c384a70942077e0ef86491b421c2c01b848b1d7e3acc55395c483bf3684385803709163ada0c3c1051b421c2c01b848b1b9d050e0a181050e160f2c75c844b08b22b14ac38143082e2b1422c845b020a3ae40ef81870c6219142c784d483bf135c29e814308ce14ec540810503960dcc0ef8679038a08645918d1300ee565c44f8cd506563d520cac3ef1dd5050e29d85410a7a34ac08281430856274c3858d23032a376424e84a31ba6375c24689631b9a2a9c0d4c6491bb9065629d85411a4614f469589d30e1612a425384a11d9a3b6c24689631d4e19240a9caa71dc9050e29e853b0a8234ac0c689d3020a1c2c1e5867d03a634cc299844b039607142e98373161608641478cff0c2e330a08fc4a71d6d041618081530e160f2c082844b083e047c7eb814308ce00641dd82f92bb606a455741058e160f2c0a98381083e047c7eb814308ce00641dd853b087a0c0446c926d05fe18c41da81f1032a142423086b307be2df408282c6876b047c17f841f02a610f4936814308ce006446c83010e160f2c1c08fd70776048c29d85c30a260f743428461084a07a425c83b50c4d0eee299818d08960c042e1917922ea0f742114143823e3f5c20f838102a604bc38583cb0cfa15040e9853b1a4634cc0a183bb24da112c28982f919ce174c180868505fe46ac66183e11726214c67f8b0b13c20ddc6b843e183a619e441e43bb8a760e042a08d23083e04bc33e81d903a619e42998b93035251bc1b983e0828714ec2a08d230cfa07640e98679031a063c5c98abb19cd047e09781530702107c2b180c50a760eec286850f1c221a3c34281e503de047c268864d0602050c1da80410c4f2df416343bb883e054c06283811b421c2c01b85410a7610f429981a91732226c5c98bab08ca2ea4245870b079a054c17c83bb1d663b0c72484990236189c2ea8eb70f1e1c1432485a31d7d06a628b8381025e19f40ec81d30cf214ec31581a90de21be439f87f50cde33d41ac828d18da10f415d462b8702107c299853b16fa10f43fe8c3c8ac7031433e81d903a619e429f853b1a7233c431589b30a66158a315c0c50a7614fc678867d03b2074c33c8e111aa2158e55d8ba0883f0e0429e853b2416054c6d08d3f1646158c2748eb71d920be420f456389ae14f429d838116461504695812f03a6077c0f084670ac62a0220fce4d2b7a10763c5811a87c30be4aed43818a8214f423184710702))) (q (q (ReplayFast.packedGroup 6 0x292c03b8aca800b009c002864900c10016003804d000a06a401380470b22001c026809d0b66097c002842f1d6e103450a877c813b009c003804d0c1211cc30e8019089223ec2e586351d6d01363248026808f013401380070c923a8a013c04d000a011c013804d008e027c7554047813a0414061804700d615040c3811b023e3b947338ed304de12740958ebf08b2564c1438bfe8257011c73386fd1bba0904095411f813e041208dc1050236011a04ec105008e027408dc3fd1c010276003804700d6030c04e89b50ce216ea04ec1050186011c04e83fd1ccd02760828047000e046c4b1809c823704140238007024604b4415870f07fa1cf476f8ddd1ca219c40b183371c190416061804700d614fc0308153030e3a4c6f68e591d1a09c40828e830986258c3388493050e381c9ab8e45060e2f6a082c1531d26011c6f682710afe030c72c80c502a63a4c0238ded1b821c243c4811b028503160b18119093e4f4a061c0c30c9a0182061c047000e193404e409f87fa011e29e853b008e027c0618d69030e0bfc6c88d65095204ec3ae87ad0a5a068417e8d768187030c003804d0c9a3a8a04fc04d000a027c6b98dc51cbd027e0238007009a027c6c68d7f1ad209bc0c38d9110561c44390813b1ee212a46c493d11ac9027e02680050186027c6e6940b0df60d6a04fc09f009a011c0618df1000a21c43888721018a12a40d140c5808e0dac04f40c39b8a001204fc04d000a3aac6e28d94808f0134002804707a2371473c4047800a011c6bc409d87fa3b7a04dc9611de90186003800508763a22003c007013635ba003c005085e0274002800700c2129c01d83f91d7e29542208eea813b001401f809125ea001c03084a7009a4fdc6f8409b87f601860268005004e00140a980611b8a35e2030c1531bda0ffc74980070c963964136811f2779001e0028007027a001c0028061017e52da030c061279a00140228d611d060be4722841d03a501860308005013306ec01182a880c301340028027887639e2003c4d7009a001400380c5008a3f5c0138061013a026c04c84cb1b2639ba04ec0051fae030c00c804500c23ca46b0855f05521a1ca3b4099800a3f5c0268541013e027417c809b0996391c70994d71d31018610d8d60804f00140228027020a06cc6b04027800a3f5c06180190246011402680991266009c51180610946068e21f8ea6820b00140228105035a3582082c0051fae030c00c8045009a14ec0ff84cb11663ca4753919109463172061c123008a358434c81ad0366030c467815703fd03160028105018a01346e688a10009001e0268005000e37340d188a1000e03120d1c007000a041608580c587f63592003c10507f20fec0628005034607646ca810b000d0766026800503b211cc0858d7f0b22299c2d941d9800e00f4002842f0882360c52a8d98800f00640028045234a013400285410a7a14fc217813b0eb21d8c3c48487000e044c207802700ba3a620d1c04d1d3a362476980912b91041608283fb1ad104160268005021657246f840c5800a1264251843f1d990136062804d020a068c1f78ede8353110477141a387da0316026810502a63a4c1f98e88809b04140a9804d1d12074c3ba876511ee381c1fa86751af10136002842f018a041402687670eee0fb4771840d1d6d01362d0810507e223dc1f6804c832b23544a441058c920014082844102a60652082c00503b2042c0d48153020a39f454881a2823f1c243b181d2820b07640d483ef0b023afc206877d0eea1c4c3b2811f0026041470041d983b20fbc1f88d9483b3054c3b94195832a3a5a0e9c005088210bc5458e96835310bc00241a391ee381c0028e9307ee35e4ad28838830f10fc0024153887600120a1c00502860be421d8e448287001409ec43b1b8d04ae17c8e50823f0fbc47b811f0c9200146ee8e0d02163a8208fc3f10c920fbc6ca410584be4b02062c441000901366c68e090cea3b7a002c11f0856047c082870b000a01346eb83f907da0fec6ee8dcd2be23592026c0c5000a1adc0a181050e163684340854108c611bc0268505171a33e409e8d24809b03142378463009a001435b811f0e16368434085410a7a114467e8d2d025604f60ce819f1b5a0fe476d412b82861c2c6d0918b0eba1eb429e853b0a5a1d6c70a401b865e006a026c11f009a10b4002870b1dc60fe4775404d800a047c385842d02563b8a002c143023e3684385853d0a76054c002813d033e14b43d587ad0f121d744a3918b085a047c757804d1dad04f6082870b1b9a061c6b283fd035100160828aa70352368438580370a8214f429f853b033e14b43d587b10f5a1aec372875d256615841de80050279054e3858153030e3a9c1f781d8830f031408f845900ba38ca0a9cd911bf604146ec870b0b0a054c3268e6304da4b020a9c1431b4239cc38541438e16050c0c384a909423b6c76681a31d4e054c38581870952050c3248eda830f050c082870b1bb2375c24e8dd30346373455381871bb9068e026811e830f04140a186491bad050e08281a30e15047e082870b0286061c08f81a3894e128c6ec411f9b42050c08f95bd0ec61d64082870b02760eea08fc18709ae050c082870b1b4214f429d8ebb1b9e047c0cf852d0f5a1d7409d8df4830f050c0828da10e1614f429d81871d76) (ReplayFast.packedGroup 6 0x168414387b48767037410886ab2aee17cc3a585a1050f474c1d9828680230fc402280110819107e4b087468023004420f8041084a0a042c98920884b107c02080490bc65564211c6491de5107e020804900220034005828b13a22a84840939b087a3b641eb841d88c638ca20dd0271e2a0ff4819441989ca25fa207c52b1b6d047656f811d17c5103618082c087e3012476a41c19f2a40ac8138455231500c601881c11e3600ac7cb43e5883211821f0c8311d890d8e1b18f9700663f3a0f0c6330706539417584fb29724a5c4b991e8836f0f8426b847108e65084065801301f20f5c12094bf289e1ed43bf84d907a606dc487951b0ba60fbc1fb8f5b1eda10a40f08f1e87c311cca10801302b61a8c15883e102b611c412085250a9a1ed43bf84d907a60ee421b94c087c30cac27284e909b609044228913136e2bea034c069206d05ce275817328710f7e26b831287bb30c4a078c2a879f1a9c96488e487871a24a6a43bf81960e243b443bd902a14a41ddc9f510410ed603d8a10874704bc28b819f10b90e6621b82e68313008c0c493b6834301740d0438d88ee106c23043818b2e181a13dc14b2b15018e324827b0cea018c5418f3a86e3242423b406380c6164c9e7958923420b621a8c4ed06250cde01e8e9e805b00ec01c802c86531ab495a41418b1a0502192cac913f62ae4b038ac686372c8426f8b2a862b0bf4173c2c110c10b669fd82d51de90b1e55081c4857b085c2e7406980d205460a8893e855315bc290852b143d0a9e18a835118b90a664bb831a852f4cc4140426f807e0b02133c399072a0e5c659415789a213340ab91f484cb0dec40f42638b06140a12dc0c911c506be9c493f5035d020e041834704be004c1d8408384be004c1a380830f1a2742041c25f00260d1c0ae939503d25584041919513a2569c18d801526b9020eab0837d04be1b6449683470d662f6404141418b2214e41cf8718806300dc018803d1de1020e9f0942680c30e3ca6d9045019a1a4a026c7530db624f2003c1410bc6020c195806102821104026843d1d72001c1279036800f0504220806108e60064195861b0d5e020c317843d03960dcc35a846f0ada0db432a889d09ae174c02683851246219c5dd80071e561a941df408381060502030c32b00c20134239822884af3a84141422985063a84145414180c237fa026c06108e600644dd85e30d5e11cc00c81410bee08a425e85bd0b8217149ba804c8453018421c8141002611cc00c85790b3a4e6a0a0c013065604fe21c826680c316c41958473028208a409f85b100260cac12d82670b26095c30e826504a2098c14b818700c1098e35786330b2616c48ca85f111ba098a132c6330b6209944b942298b62004c195825b04ce11cc00c81e70452095cafc85f704cb18cc357859308e600642a288dd122a24dc131c06504b30e3c15e4257865616c4009825b04ce164c239801904ae2f646a682990af108a62d8832b08e6050209fc5b100260cac12d82670b2604fc5ec84ab1a9904fe2d8832b08e6004c12d82670c6604fc0a0c649045104fe0a0813f0b2616c40698595071e09644b980152c8d096e9e6825b0b620cac21d84371d7240dc9f395950e2d096e2d686af0b62004c23980190656187421d825b0c66151448a93cd04c610dc75c95f9126e1c0c7aa846f09dd098e9e6843b02ba10dc9f3425b8b622704ad342419b0e2762116c149041601dc19441ed92ee47a20f5c6511e8d078e00e926283c33ddc7c381ed1df9077e0098f4a83b3015c02c8996831f21cc23b414388ce56ac2fc411d95520cbc5e9410d88e62dd454f832f1711041e0a184710b1a1a44344809108e6192c096864903b2063c0ef810d020e032408e418f88e207642e484730d221a24096825f0c964f8404883c30c92050c2c6869503be10fc08680c9019602344b281e10a0e0bdc1c88967031e25ec4a241e192ca1e94153826283bf17f42ff85c90b7e171c34493e107861a4434a938927ea112c0ef85370a2a07840f1962d03d60aec15341eb83d616220f1c2f70f4d078619288890925077e9fa9389042e0b2417b95f90a8d076604884730d221a2409683c30b1a15e20a1c58d012211cc6b583c30af211cc32580911ad610e49e6843708764e2495d85c90bfe463c14081d912ba1a4415d837102850766005869a812703e404980b083a731242f98c24834731aca848c4a82a70054346406583a6019423985b10c92192c114406588de10fc21d81a308821abc239801901a60344060891d03a616c430e86490c9615e4255863b08920f3c32f947703b2123c4bd85b10c120ae418082f712e6054c24d838d10be01920a9ce0502a641fc130903083b3247411882d904a224c20e9c473003211044dd41a9902e3f8425290e0834710ec23284732b56110435780190c42192c9d782668343015c2304007800e21b206ad1a7013a4d6402b80d4805f00bca904187819a012a0a9d03f27ee4462032cf631ffa019471387090b721ccc856906f05ce42d20a1c76910c104f61a1828082773cfc3d18f14825b14e42d9401f8586007c4614005800a4f12095c0050e61047e0029334823700140f14105800a1b0a061c0050f8d027e7f684a92211027602c935880c30b4c116404d93de166c12d84f51299011e75288ff2ac9009e26b8264800f)) (q (ReplayFast.packedGroup 6 0x349226ccd49046e07e45cd4237962e3524aca8d0b0d4e111c53d8077075e073426c8d45112213ac27b87b901c61ba44578ccd18be0cec78e823709de432226cc4472b2a342c1d781cd14f601dc6a486a706920d4469d84e3029213641018ced06ee4abc11b81a289b3138c22395951a1629ec6a486a72b2e3332268c21311221344482444783460ef61df8d4909ea111c1de8d410346032c68586590d4e2c5c106876911160dcc5cd87bf0a4636a2223c3bd1a82068c68582371736136422343bd83462c5c685820d0a062e6c27a8d490a02249449a8ced08e20ef46a243bb87762052280c5030a0113d623884f48a07068c0c685332c05140623892a509eb35142758b16888f11c46a243af8666111c53d83330422352435383af0ea61b6c44084631a49115e06e80df01c6396c692431b8422196c32e811f823e1d2a11bc32b2c6e342c4608d49071e249458b8333039a08dc3198ced00c20ddc18d8bd4846f0cac1d282371249000e08382d7012211cc2d08b17160a22542f780e50fbe1ef43c2845724a60f4c58884f510fe2c5400181f710dd13d626b8eef2b0e10ec9fa40038d6218c4276815700060db2270c20f09d6546a257c6730cf61852223c80b1a89110e7058ac28637111c22193cd03950af69548c52836b0c6c27588428313032403f8081095e04240c482bd036a22b226ac43908b91226009939a825304a42fd89a0875316a41d4445d80264204aac8ef287bf236441141bb837624ea0d4c8170352438a0cac3df0b5e06521efc64b00320244a514297aba60a5a1c9c42f08c107360d18ab507262f7c0a381cd09c22d0c60c84d51472082c604959517f650843df87530f7a0acc60a83df18322ad426a86a708ba4aba1c9cc0918320e4c60a81cd09c22d0c55a959526e22fea228d4db019b033405e8930872707342708b430a02306426a8a392bba2fec353850717da196c1c9866f0fee1d54abb43939832302428f8803182507362708b430a02306460484f517f60ddc5f6850308a224d41758bcf18260e4c28f828d1d7a135451c80dd0a02306455a8c09182a507415984890f6a0cac8e981cd09f5140e284941d0a05142660c84f517f60ddc5f6850789c23af45a14503956a2f7c27a8c1917f61a9c26a9597147113d627095951685138660c84e106f658545fd44e198122ad426a8a3909ea13842a78c1489eb140455a8c09026a3f7c60c8bfb09ea2fb422a817d182624d475a9421217d13d660c8ab5181213d45fd450198322ad460481a307120e3c1c18bfb16862fb427ac17b08a91386aaa81a289ab13545fd81a3071213543c88bfa89b320843db87d50a520dec47244d59ee613642a58c0909de13542708b4311162efa270c471182a0e944aa921b17da518460c942103f113662388955182a136426a84df89d6432226cc95506561364009854b074a3024a0e90c9284207842ac8bed24362d0a26cc22109ab11c44aa8c1509d60cac15a8c1482b318e40ac8f550fda23121d9c0dd040a47941bd875307661b6c9a2425180160054128890283b307649ac44cd98924794636446bac0237ac9de8ffa8613197c23542ab810a068423b40a7814e52f40d0421d8bde54d2101c38509f60aaca4a41a398de0c2405b81a304063194564821d18d6138434b86b3187e0d1ca394309ab2a068e1018c651592087463584e11896068c15a837306560ccc1978c6f177e30cc1bb8237187d0876564820318ca11c42318a49045a3152101cac9043a31ac27582032b2a312c35684cd177e0c24524817300ee565c27b832b18663c746134309840608746359595189613ac15a81a315e6595c18444cd8ff631aa10ec351040702dc637820318960874619832f02de317a10ecc6f016e080c62591e50e9a1f5462f96570999080ea2b8c6b18be02dc637852904060acc27381350f721edc37486f3137a30fc05b8135040603f41be8c33028e1c9c0b6832b043a01dc52444d183b647ca266c0b718de14ac62586a71ece30fc265c65b0cdd0c2661f837718dd07fe8f2942f24f106f65de8517037a2ed499b931e837b2ee45de81bd154602dc5e091a90f6e1bcc1048517026a26f45d980fd1762051ca01880e837b02dc5de82090a2e11cc5518bbf12721edc3798bc1177204d44de8bb301eb0df43c840d5901e076c49740b983b6203a022c349008a004c325843b210101160dd81bd035a4edc06980450ca206b40d980d509de10ec2318145273501160dd8023037a06b402283090172150c550404589da06ec02281ad004606cc05f88b303fe019423b80f51541116622c844a898b57cc60e44c380ee21dc49e44b98cca0db2228c38308a10e8e05583a2845b138c116448b80163c621b1cddb1c9509de19982768613079c245415386120d8a01ec00b02a500be01e802e893f18746b543418d560d0224dc0131e81124e15b8860891b084c5ce432385d60c8a1dbc4dd076d122e0fb8518890f13142b343eb8d620faa242d3590cd2016c32485f888eb2adc51d8c03045a303a22fc07712de07ee0ed81fa88bb255c55a445b8d4a50e222ad1e506f64c5c33b445183160bac3f7407180e2036c93244258ea21f6c3a591d30ea61b6c35585ef0fc647249958756881b17bc1068ba5010e1d4c1f9884084d309a487d91010932438a1f8c9411f710a1e06e96072b16) (q (ReplayFast.packedGroup 6 0x1cfc1ac928f0caa144c591400d88e211cc5948aff15b20b3439791d30f0a1f5c95483f31129000e006801d000601448c7800b051602042d7825c80a3003400e828b0102041c3419262801b000c0288437087610a421c846708e200740ae93f5077e0904445800d01d627cc08e918f02ba056c0058d970562561c272852515c601f410483a70861003600e815d087610e400183bf1116119c2398069231e00341d8841103ea06da034c9c104a9000e233801d08e6166431994290162000c240806902b901f67de914b22a61b0482a40038162563c233885b08e201f40fe897f09ca13ac001407da31e003c21c84370c6650a42d7801d08ce216c028843b085211c403e80f923fa221c1538f6481630074145801d02ba10ec21c807da7ea1f341604051a79a01f40588051086e10ec21c8471003a4e244ae94630e8244245598ba7156d01f6324814308ce049c00e843b27ea561c21b80510656050ca518429271216bc41b807d087211c40ac894f153206d439185290a46138c6a54159886e01441958143003a528c214843b271216bc41b807d087211c48b38723279a237a0a1c5a101620144195847108e607349ce84810c22050c3ef94190f7a09043548891155621fc27282b0828702c423981cd0c221f7c3de87d90eda119c1e58471038e1f7443f8c01181a0f5420040b180a20cac21c801d08e6097c5e180510872007488582731e9901f69e6895a80a3014421c90ce80a310ec21c801d0c96193402889d51dfd0146325801d0872044c32580b108764f3400e916f0c9a10a421c846700a2192c9e68437087610e400e80f900f902c632693cd086e10ec21c801d2012418c7e391671f0645a40cf82710c9a10e4325916908763f1c07c8cf720c501f67c48f230d9233da028c9db0c96014404a83ff22c1014632580f902ca014436386cd0161014603e804f00a20ffc84f95ab22b5049ead58080818f085ca6580c703e20712090c6310f35044e833910a821f146cb17410b80ee1342084c5830475029638c85868127044c4b1409180220482047caf51459020604893da80ff0374497403588e6068a00ec01306920072011c19f13510076087801301020424048810b00fe008c21e801d0e6e10b40c4899f06c611cc141849305ee372412e956b070602440098283021e0204084899f0e6e11cc00e809b006a191431e843d08e2119c277899b0702049c4ce8487032500d6085819102a60244009825f07e21bfc23587110d9e0074216809280470644011803501220bf40a19510806b042c0c880230602054c04882fd028615ec009873708e2097c084810f01f213bc1728127011e26a4a0a89a480470e940118467002601fc084810f07ce0294264402388e20e9432684ef0026042c3b4807f010204240878159004620d44cf846c8047043c009847109de042401182e5024e023c23981a30c9a135c3c8819104be042c04880f90a2e55244d48bbb109e15343dd89a50fb600d45148610874b0644048951108ce0eec9c24191802602048c740a587a211c423385710026042c375805d0102064429b856d014a0244239844b074a17921ddc59d0026024442843a582161da417e8142841308241dd43538c92065422e431b8c9619248f5421d8cd2536a016c02d1f9d06fe2318426834b1a0c15d418589020ec20c0c0cb08ed01ce039819b063633ac11b81291a121aac53c82111a8e35ec32d865d0ea61d3436d87d5034a075c0c281810cde14b43d8929b02061b4401580b4834b01cc0d280d318b9069618d8ceb1a8e04a46bd8d0914f219743a5873f275a0b843a786e900e608dc0d2812f037e0d4c58a91792c9a332c50e83a5028e3ecc3d48349180d06fe675865b0cba1d2c39f8359051a1d343ea86ab0a2e06fc9df92ed18b906966848a790cba1d343ea865b046e111c9f38c5c80e704a46848237063633ac53c8b992c521d2c39f87530db61be40bd89cb0422270c4e28d470cb64c3c906821d034a045c53085d500e5087618d8ceb0252342453c8d470cb6272c1088a6118ba02ac10e8b99063633ac0948d09046e58a43a5873f1a8e4bbc98744478a2e479a10ec1291a1229e418d89cb19d62e6411b96290e961cfc6a3930f051a0e4410e87530df2483432d86db02f608444e189c514c217549ee81a5022e01ce355929b253a03fc06c80db052201cc39244438c461b1210eca79042208dc2e98477247a087407143a584220e546658a1d028e041407d816a863708dc0948d090d5629e418d83a501c6037462e84451996006c58a43a598ba4cbc23b431b846e04a468486ab14f208446038883110a038c6919349047a09dc58a41298252515cb0a8c5c825308dc18d83a515f2515caca84472c2a04a45dc844316fe562c3dc87bb0dd21db48c387db020603fc0ed80d901b605b405b88ef11e602bc09886b90b5254bc3ac918b0811111eaca86b329ce0ebc42a837d1876271c63043af8d66539c05b431bac2a291211bc2371a16585462f4237888e08dc0e683af162d08de0d182371126342a11bc4bf06560e9411b8b9b088e29ec49284570c661114676837502f60c6c6a444bf846e2c5c26c8d3b1736111c53d8d49097e50c226ccd4906922c5c2238a7b00ee13646a284ed0d6208dc5cd94310e9a1f5435386311182211448d880d1a820c241b685fd1066) (ReplayFast.packedGroup 6 0x2a44c880cb271102a6054801d076102a619e866904be008400e847301964e24088895f01ce0e740fa8410814711cc54f8b2d03f22c0201ac021077e119c01a84710152346c3518aff001a2e1c0518bf9003a33fc2f680b10ba619a42d4807b0c1a1f643eb876d23a61cfc7658d0f0176090441f8f590c32078a05dd6572356310466f40b1806a11c40548cff0bda346c351899315fe263c0068b8701462fe4a5f80b11926039405d80c9067a32ec41f8225028e4c5411f872b0e5e474c2db929f0bae1ce43c287d702f205f418b831908861852064c47115fe00744f840bb806a11c40548d1b0d46028c5fc801d0656089c1d885a1047a472439482ce816311c40548aff1a3600345c38021019627cc5be8cdf02f602c43a2928b261d02c637c86771a1102a6051803508e202a460b8b2b017602c42388b2b2692031e11e8276817711c405180a9182e00d4595800d297e0ccc1d48cae8153028c01a800d08e252fc001801d01522d041bd80bb28621d4c3c280c7179a17cc2d08467007a300459e83b8818f028c006847101522d0405d837b0042031c1c181f305ea42fa063c021017611c405180a9001a2d0401a94bf13022fac9b6828d24c6179ca4480cb247102ee051847104820cac00680a916820dec01a8003003a119c2cc8c011132168401e83b88153119c01a800d015202c601a83410ea21f6c199800d08e252fc058880904ee0ea42f3823d15a902c66dc8034815311c454e91e508ce1d443768b0a80fb092403e40a38042032c010801d06920a04a1d8107034a0074a1d800308e60d4a03ec02100960074a1d8349050216bc424825c809700741a482812946000c2388473009500d6010800308e2007423989c91ab6346401a83490502028c97d804b8c6609340a8964d11ea0bb405d938900960a7c210807c8147007423884731a3200345d4837b06920a2c0838b291392000ca1887530df2028c67983830532239a051c17b0cee08da01ac47108e6346400694bf08e600342388ba91ab62ca40e6833328621d343ea874b0e7e1d3c3748021101a355403d83551a9e00d466b8935067a46ac6208cf2804311cc01081a2806b22bc2748236804300d4010800d273a11c4572846718a617b45de85a918921f243cf406988ce340a01ac021006a2f04034939d189901a63fd8aca806b00d400680b723521f043aa91e501ea119c0344035801a02dc8d487c10eaa47943db87d50a5211cc0d18035008b0de432d91e6806b4e7461b4021a73a00d40108045001a11c4a5f8003003a028c6148c4d105a17bc69e95092a360cac61a864f0b4218cc191939a8147003405b84730042213c0228471297e46a429487b50f821dfc3aa91e5157e307c27585ef08ce546c53b83ef188a04d42564021806a11c4233800d008a52fc001801d01460cec2cc8ae5016e30942668c5303a61d4c2d08785004225ac1c8946518c5028e01a847108ce00345728045297e2eec05b8c25099a31245638c3118a6074c3a9840d0f0a27741fb92a8808b27ac2388045186a20b469e404588ce0114034c00d016e11cc0d18471000600746248c430a5217b476885a1007a4202022c00d016e11cc0d1846713d6000c238801d23ca0dec3a987bd23522eec62988990b420d24a99400dab2a0034022888b08e201a41b9834916fe2342034c01d00d102062f685ef08ce3232006c0c9003a4d3407480e72712085c44580450102028c1638aa105920dcc07680eb08e6068ca00847116fe02a4046803d0b4247d400686d3041e2eea054c47117ad028ea5188a88103032400e934d01d6222ca00847116fe432423884730346135c3238f250bde0204001801d01660f4c051820f056a513c3da877f08ce29da051c473034611c426b864718922e943a9878508ce0af2040c5a109c22384624406981920b22022c0c90102097c00e888b008a057426b860308e201a479d4045808a0cf4445838b06e6180c2388b7f07ba34f4323806928d627746244045808a007412d4045803a011417d82c8810300740d7405182b60ddc08e403d81020074028943b01460e742ac939d01521934058803d08ce06da01ec8ab0c66218c485803d127d02c6001801d2a6502a605180511bb658bc118954681470074028943b010250342278703021e1b62040c01d00064e6a03ec7e50151012e498809100950146028801d0006028a028d39d09ae00741ce8285000611c400e8467176e4e6c19585990e2d000e9e6800280930cbc63e400d83a654247a7951a800701440248437087600749c4895d016e000c0068437087610a421c847101f23cc4413405180060074239805080d301ec323404980060074239804900a3097c02884810ca20ec2028c0030c9a13f2024c01d086e031c21d8429087211c407c804907ae209a024c003001b192400e943a8007000c8c78049086e10ec21c83148007563c00190c9087610e423889e500064324006805109d6000c8648d57001901460068003219201442388b7f086e11c400e806900fa4f34063407d89ca2a5a034c1f91cd10146006800309bd003600190c908ce11c4239800d00a213a45bf8d2305ae10341de4051801a000c864847109d23422006c28d0006432421b843b0852119c238801d08e62bfc5638b0b1652003480d82951fee4e241008af1153a0dd40bd83ab0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x104a1a86b10896162c0798505276a00fc02082e707220aec946808585a6231a005c059008600fc020800b0006022ca1a8019010a16bc0ca8463062647d407c8579089212ac33082bb0722193c73640f98006022c31d81950b5e00642bc8003098e171c2e4844b057614bc24a879b0209021623180590086002ca888ef907d5016677c8003010a03e42ad84b300b2015c4cb808b00b603d41e8805d10de131c8d385f9032a14bc189843f091e06641ae810598b236ca07cc0030116021402d80f507a2016402e886f286a1ac426391a70032157c9d481e501f216842d885af0c7647f428880f3020a000c045825f098e00640358793270206a477d823701c6177c8cc82a8820b000c8d3808b0b620654225936500b2192c02d90370c7616bc2d080f504be131c00c806b116e0db425581ed05720bbc18089cd03523bec11b894b01c646642ef40f98006022c042805b10a103d6324864d050503ce2c581be81df15b41f483e481db000c00c89072c7e0f92075d5d326620a0a074c00326b1039e10d818d0a62032e1c7962681930ccc91640c789ba477a05dc42d1cc102c6735821e81534fc42ce857881470afc1d1401d8b021df43e9801c8123000c11440878026000c12b408192fe106435f407d88e6022c2d88019000e26ea029c0070b65012e10383750759001e003866908e600642ee889c800f014c2f180070872110423984850c3e004c21e842d04be012c034c9a31352426c86e85730c52409a031c0692135001e239843d002611042428439000e018a034c9a3114a2692003c25f0c3e012c334846f000e02dc7a880690f460fbc7cc819f1fa1001e00388fd1baa3f72034c0b71ea21e8c43540638c3e012c84d405388721e1c025c66908ca56ac09f8465002611cc9d786692b56014a01eca6314e60cbc5084035a4b60e1c07780f301224d42010c17b0235007600185d8801b06c429b40038042032c3b48063001a11c40108389297e0e0c0018035003a2ff45f18497166d0076031800d08e200841c494bf006a00741a4943b00960a042d08593020e08f403e825d002a020401e8b61092e325a01ec08100420e241c18267001a11c4a5f8035007a1aa40438b03171632fc0bd8891028e1ed408280e500d1021e01e85ef010200342388021071252fc01a86a9092e2a4c448866708ce032c3da85d3010e2e02040c00d00420e241c1803d006a2ddc6718aed18fe46a404087b50cce174c23380cb19b6021e20882bb0b9a1742031c373006a018c40f800d06e600d40018087151213aca84408786e600f401a8021001a00741a4943b00960a042d0807d0fc22d74a158a8c80c70dcc01e8003006a003400e8063168a0d24a1d82810b4201f43f08b6a80c70dcc01e803500420074031832b010e50ec02582810b421f8403e804980922b72043c021070600d40018ab717de486c6054063800600d40068471281e0f6c1eb84d708e200741a4943b050206d40318e9a807b000c01a8021001a11c423981cd068a52fc01e808706e60e0c02580a901462cb4a158cd8815311cc54f810d27c9028e23981f90a521244a8940879146008201ec03508e6008400181cd068a003423894bf1a3a2e24092849119c200841c188a2800700d4010800d003a11cc01e939d0006021c68e8b01171246a43dc87b50e721cfc05180a919c20e0c14a81f3274a0b84175823d062e32f2054c60f1fa606ac2e993dc81474e746ed847306561524319825102a25934b2782e1241a3382043c0a9000600d4239803d273a213c0068471297e008400e80870aa60f6c3da873f014502a60018021007a4e740068471003a11cc5d692970d221814a9c81812711028e9ce8ddb08e60cac2a483330c66094454f8b2d02a25934b2782e11ec1021e0018035001a11cc0588003007a4e74239800d004211c41d081d1175a00d49f280a28007008401e8035001a007406593890176000c98f87f911a64a5c3489538800702ec01e8467006a4e7400685a908e252fc07582c300060074054825f018e021ca8d832b02b6166477740c78bce17b416e80c7161d02ee01e8467273a0b0c01a80bb01522c0c68185a90bda138205dc02108ce00d4239803d273a213c0068471297e154c3dd87db0b5254a430885e70bda174c94b8d031702336c0068471273a52fc0108367006902a629282d6807b00d400680c9007a0ccc0548add04ca2a32054c0c9007a02a42f7800d08e24e74a5f80350042119c0738333065a097c28b87230176234c936893508162a3c0ad881315c102ee2d487e0807b0034238939d297e02a401a803d01da02ec29480e881db223458140e98bde039e2d49528807b0324195800d273a02a412f803500422d8464b8ad10a520cc48d48c730f6e1f5401e804518fd00f6319838303c20bac27d8973007903260068471273a52fc05480350192039c39683a905ad039e05d85290a4e3432064c03501521aa40068471273a52fc2a987bb0fb61fe405d86a9123e2b4416b807b1e0d02ee549888d16c102c61998253153d02a605481e7006a11cc9ce884f001a11c4a5f825f0162135c01e85550f721ba4240890b0a92028c7608cd9197a07e45ba40b180060074779801d001a00d49ce80a903ce097c227890b0a9254ac27580a28153097c001801d015200f41ce844f077102a612f8021003a) (ReplayFast.packedGroup 6 0x347204fc0651aa502560328d5a8127019469a409180ca32c203ec06504e1013e17c8577069e06b40d980bf03760bfc04c804f0c9202ca027d15506b21d0c0aa8649050a1c5a00ec07d05fe4f34020864913a25204389804f1e7e3d2c09d939b27a23d1424e8f490aae10ac00e83a2809f010432489d129021c4c02787a307fa4e6c9e890fd093a441c2ab842b003a43d2027c04129021c243b1804f21ba098c36084130336438c278934e809f192487290c10e2a0fdc86d959320f20be40278243060e42ea03ec649279a278a020c07d1e9a024c020864900260bfc048404180fa3d34882804107a2439a020c07d1e9a024c04a8499094643fc884812300823ab46b0409580ca0254867903500fa3d3404f80a904c220bc84140a98f4640d204ac2ff012501f6049807d279a439a03ec3fb07fa01f4882409380763d3404980a921ce031488583fb01290316054803b039102a621b843b05ce0bf404940958ca24412049c06500763d347f68093220a0fec1ff83f521ce442c8778429087610dcaac90f71f62442412f809510ae40d2049c0a91fda00ec7a690cf02c640d413686492216070c1fb90ef087610dc7d89109018a067c87f8093027102a601d81c900fb1924885403b9fda004c01d910504be0f4481a807d21cd00ee1e8803a813f0fe4885407d894e1e8a01dc07d0ec21c4c8738649206a3fb401d910b10fa08e203ec06521ce3fb4324910b07fa0dac7a6809f09420fbc87f90ef27de155c6c5829880cb1abc05486490c9613cc03e815d00ca0cda1d4c20900f604121d3c0db0205078e10081e306ee07b21d2d3f71e290e8e86e83fd1e85040610880ff0202495403b80df15a501f61a4807d0f010e1e0098f3a86a7002c79d406d8b5e18bc329402b805601b46d7434389d257aa187c6dd0dde24f40ed935e861714a491b87b70faa1a94265416182c21ffa163d31b039909361a1830e8047192c01142038686080a053c015014d001e0038968846b19a4a2d41f18c963cea0c2c0150915057e3208234818b09b4062413d80ee057a078c4ff038d02ee123813c8103079428740699ed2562a00cc019000e0c2c034808100ba03a421e8019000e525cab1858708720204034956b27da120c334844108ba124c141828f1de9020600c8007292e558c2c3866908d101a621c848900321104003843d04e20204ab58669050601a4126802f03e207a407882c68103110400c80b7087a10e4a88909b273626a40cf8387134501a67458019000e55ac33486bd0175006600380190bc209c40408013087201a40e38d8b273501a6003843906a5018e0038669030a274200cc0810cd2065414583870872178421e842d0882097c00c806300d10e261e8828a810302040ca800709a9020600384d50cd20a2c33483910506016c07482fb23d2001c138843d085a17840e38019071207c40fb851309a612540408db286c709c40788362874311f40e34315886e0c521cbc4290f9609c219bc007123a02c625582ba8153001c6d2402f838e0a7c1f2402d866e00bc0164003800602c200cc01901510e4600183e0807b000c01e438d8006260a047c003011d06ee00181ba83b3000c0ec4129800604a2039c00300e50e26001801907bd0c2600c8308870f000c24242ab80060aaa1c0c00313110dc600183b486cf000c23a436380060e32192c00306490b1e00c82c6831f000c0c7436180060dc21a7c003069d018600c8060813b000c04e421f8006087a1aec0030dc50026001800886b3006455043558006229a190c00306410d1600188388683000c24d433b8006219a198c0031e410c66001881c862f006431b42fb8006131a177c0030bf50bb600189ac85cb000c4ca42dd8006316a16bc003147d0b4e0018974859f000c50c42c980060f1215ec01912410ade00194028563006448d42a980322452153c0190d250a7e00c88d88533000c9dd42778006469a139c0031d0109c600184768447000c11142678006281a12dc003141d095e0018a4e84ab000c403425380062012128c003105108ee00188248453000c40c422780062892112c0031465085e0018a26841f000c5094209800628b2103c003148908060018a4a83fb000c52341f3800627ea0f6c0031485078e0018a4083c3000c51541d3800628020e3c0190af107160018a58837f000c50b41b7800628f20dac003149906c60018a5e835f000c52841ab8006296a0d4c003145d06960018a528333000c5024193800629a20c8c003142106260018a308303000c53e4179800629aa0b2c00314e105660018a3682a3000c4fc41438006295a09fc00313f9049e0018a0c824b000c504411d800627fa08dc003147504460018a1a821f000c4fb410d80062a1a083c00314b904160018a0281f3000c53740f580062a12079c00314fd02960018a728117000c51a40598006282a023c00314d9006600180188087105c608403f95123af41b040238c92279a010c3970041002e00184c7234e022c358943500b2010401f8043001619242ab864d0c7a13b48fe80f500fa4cc407985bd08c6008c4b480190c9a03d431e85bd008e0adc82189370605011e2bc83830b2e0292011c42d0ba6097c00c8e11110e14342f2824b1b1e0dcc0238efb0f2a008c77640f38006022c00580f509da131c8fe863d0aae01648d38043007e)) (q (ReplayFast.packedGroup 6 0x2fcc08c8bf90d52139c04783d901ca2fc208cc119166e3af45da411997ee2fcc5558bfd0cb2023c00984e9076e2fd4082c4ed1e8d03960e680e50209043e45a88b9041207340e8838304f62f1a072c08f07a607341048aab09d61aa4a1c87b90eda100c1e592b50156358c06c80db04264ba40858bfd116a22e42a5801901ca043c5fb8533166e04d45f9410f8066123408c92510a39041610486a90a962ff4555845b1ac61ed40eb80dd0f422f1c3e58359081612d45fb40e588b201f2061c5870a6e362c15440978c0a03dc1c94081958e515c55f405982e6043c04080590186041413380e50d6206441bd809708f211ec09284630c6213b40ab865300160d2417e89b102a1025e0c880c3020a096c0b9809701020164087817d04ce0dec90b87a10fd64de2072c127018604140b9810f04ca0642061d61503e5025e040805902e6043c2918190810307cc12d81910d46020409f85ef09e205cc087825304aa030c0939457020a00241bd91e5253217cc3a9874b0bae17543c291d30e7e118c0cc80e5059a4bfc1468097117e1b140e98657000a188c1ab40c381020644061825b02e6043c02281d306fe198c0cb836f051a46a43da91d3126a0474449825b027e17bc0a8823f059501168d487b70faa14a402240c382e6043c13281048103064412d8181024e118c0cc85ed02e6043ca2b810506f636b42d085a902a202041a48844810306040939457020a0e54358825b08c606642f6852f0d46049477381850b42514408e862d0102030c32d81d103a502060a7862d07aa1e743c292a70982114c26b8479081602042af418582e6043c0c2852b04cd06160c0812708c606641ea852f22ae099c1ea84db0c92454a0c0c17305de043c0e8849703a505ce0c0819104ce06141a88172830b07cc0c1c0192b69060628581f282e707cc0b981250d62118c0cc83d501a614d410d838f133246bc6ce805907c611ec898417f80320ae20b9c10504b61a8c1bb81f303a605cc00c8127067614940bf81810332154c3da91d304b20a3414a82cd027d06060bf8173024e149419d8019020a0ddc0e981f3072a096caeb932f00b204fc2f78273289e1cb4a9488cb0f6a16a48e981510406096408e828d061a0b2a0bfc0d303e505ce082837703a63af40f9402b8422075c0bf8183097600ac081411f8c46200204fc5ef0e5e1f7c3f1809f0c29043691b87b70faa19648f340f5826636ba037c06f074d03ce14f82708197549427f822e818f047c93340b3a47a01f204ac41700f901860c28450807b001c05980f509d602541959401000e03d400c80a5007a542419986330236018410181e28167001c03e844d0032010405984eb0196565414280a90216358c95a812f0066036406340cb81661aa40b9832b2802001c00c804100fa113403b84eb0d524ad403480d9021604bc01980c7000e0064ada8c4c818f02ac0cd950916260dcc0e580b510b210ac365876305c640aa059c007003256d46364095800e025407a84eb056a56540524095800e02cc04a9595050a05ca059c00701661aa435595951a3502ce03b800702e6565468d8e690125027e2d0946c812708341cd4007800e024c58c80770301024e0038093013e01ac0208669032a0a2a04fc0930692001c03580932942027c059807709d2029408690c9041a2e9427685570e9e03cc86586e910d2031c1e9812f063626aa059c0b31606064443280250e9e1094587873915ba48f49a486051cb608f438e8aeb27422c8204fc0070126027c2e9800701265284ada8191160602cc189846306a2135c5878b210bda55d4a3d832104062baa04fc5d3294201dc01e863300c20802003c093013e002c0f58f3b000e13a43c18f46800f1ac4a50821b1a1a0cbc667863303ea010425e843d062e001c0f780ca83eb18cc2e9806118c107ae1a48092813f002c0c894a1160602cc0f5832b004a027a0f5c093086602cc0c894a1160648bc04fc463161d024e35894a100260b1c049809f06e23cec0ad863303d602cc58181910d5616a4441821101ce22140ef8add161e07d491e8605052a12e20f5d4a10026024c04f83711e760ccc0548d0d0b5213a40ef81dd8c923d1a04fc01318162adc08d84e900ee3d1c276846306cd024ea50832b012607346058ab717fa046c35584e900ee07ec9324093865652841b8809301662c0c0c886ab0b520094441821110762c3c0ee8adc81270dc40498013021a06042d484e903d6077a049c3710626118c1a8865103be16a404f822d01250b1e163822109da135c009846306ce19244e8437180f20dc2163c64d0625019603282c686d701941cb400380ca000a1b1c065071904a60328128846f019411b407380ca01ca0e6c06503990aae03282aa834701940d1436180ca0d8a192c0650649063e032818e86b301941b0412d80ca04b210fc065043d0d3e032955882bf01940af433780ca12da183c06509010a660328ab083eb01940fa428580ca213a138c065208509b60328bac84c701942d9425b80ca096a130c0651929090e0328ada8473019468041c980ca32720e1c065165105960328164837701945c441b380ca34620d6c06519c1067e0328d14821b0194086410780ca041a0aac065191104ee0328cac827301945b4412380ca31ea062c065160102fe0328d108167019459640a980ca) (q (ReplayFast.packedGroup 6 0x30c230404783460b4c3238d3d08be04f462440378136019c2ce841f010a097200ec64905fe021c023864905fe274414593cd006e19249cd8ed9002a00641eb801d01a6013a00ac4ed0029011e32493cd083500de2ab801903b2192421f8437003a106a00ac6b10602107400a835b043602648d7846307c5003e03c807b00b100262a580192b6a2dfa000c0011aba02fa000c037017e0a140048001297e03e44b885510f76461c047800f171634340238b02801f000407c8009017e0a14a5f89710aa21eec8c3808f006e003c5c28d07008e2bf2032c0792705003e01b80bf050a002400080f912e2023c00794bf0aa206ec3dd9187024202a2007c0bf050a002400094bf01f225c42a880370f76461c3dc86e9011e003c11b8af900ea1a846c281db02da0674086400f817e0a140048001297e03e44b885510f6a1e8493c840b006e1eec8c3877f011e011c06292d900ca2bdc0078ad080cb0f641888dfc808f01d406a80b900c900de0008111017e0a1400494bf01f225c42a887b50f42011c0529279081605943dd87db011e00dc48f81af001f1f2c1e9800f270500de004807c800300240cd80f9017e023c00082990662250cac585a900f21ee43dd80690eda461c3ed80d9081202a4494952e8003066c07c80bf050a023c2a687b90f761db43cc91870fb600040cf8d17008e261c4c585a9023a084c03c888500de02a4a8d80692706102433f85eb01b200dc42392f91b5e1b2c0a68600800302fc18c80bf050a15343dd87db230e066c0478001015205940f6891f01a606bc0078009011e059405f938307a6063c0098efc815301e407f4001817e0a142a687bb230e1ee43b6808f0002059405480790cb2464c081823901ae075c06e961b04c2102c302846107a6100c36b8c66800302fc142854d0f761f6c3da87a1011e16a4a97951b0bda0484128823b014a000408e86cb0ec61f0c17184f908fe05e2090c5a92a3617a42f6854d0f761f6c25787b90eda01e4034840903ae0364b0d92f9233a504a08ec5a70bae184207cc00f024202fc142812507b2084c08e808f0aaa1eec8c3810301ae049c0dd8b812706181407c4127801204840c6836300fa14cc1ac92870ce20a82090c0bf024a084c08e82850012023c093807d0aaa465c3dd8691230e040c06b80dd073e0484130412783762d8406e8068824b02fc142808f02ca04940d7888d00b1049605f8009011e05942d4833b024a1dba08ec0bf050a002404782c9023a059405288210f761f6c2d4876f123e0f4c1ac81ae823b02fc14283d900120b2404785550f76461c08180dd023a02a46818c97082e1f2c090c3d30b521dba08ec009059202fc14285550f76461c08180dd01ae0f64090811c824b0f4c1ac4121811e16a405f81a3138e08e413092e10359047605f8529050a002416485550f76461c08180dd01ae0f6408e876f01f30f4c07c411d8bce36d411c860504c103e6004839f00f9039609a810e817f039400480f91a3601cc295808f059206cc351888519fe5404649860500f216a40cd811d09ae161c326863d0caa02fc1e984070ed61f548f38b7d26920c8c36c40bf823a1924072800901f2346c039852b011e0b240d986a32a02324c2d48079031e02fa08ec0e5001203e468d8073011e06cc16486a32a02324c08e818f06b20dac090848f04d10476072800901f2346c039852b011e06cc16486a32a02324c4428cff00f216a40cd8c4907a6047466f8b7d02f6196ca37866f0fe21db420284a7080d04761c1829526920b6c26740e581ca002457f810589d201ca072c009036631245c38d1b0d4603e457f820b011e0064a808c9301ca0cac030824081cb16a400980751e760c3c3b8840708120f4c1e588110c963e0205fc0131f090026004800f811e01e41d440098012041400980e5011e02fc2d4800f06260d442318125095212743248f0f1fae3df2004c009023904960bc8af91a0a08b467c411d820a004c072808f017e16a400781df08c607741f684a302f2490467c4105811e02fc2d4800f0796004c0ef8557069e3bca072c0131e91003e0728013024a047408284290ab6086c0f28127231e003c8fe8f470a1e3d2478184a50bbd049e08e808f00260494082843b0872118c2ad821b03ce21bcad5834f1e260bf477b826b171504969e6811d80263cfa082c01301ca263421b8f3e81cb004c05f808f0b5203942ab8f850ca20c1c6778f3a81cb02fc26b8105011e16a420484630eda1f64072819301eb17b438f40e5817e023c2d484d7020a10243b687d90ee21bbc36e84630a2e1c7c07f85ed12f225f457b820b09860e9c0ed80d902da33e4072813701e9041604780bf0b52029458184c301be118c68140e58a5619247c240bf846e03140b280e5017e08b4231823881cb0314274801302ca023c03c8104811f0824555820b039a039408e835108c6023c5f88dab248104765f98bf901ca066c0e68bfd0d460824555820b116a22e415987bb230e023c0858d63256a0e9c09b8133023303646d740e584122aac0728be317fa2cdc59a817b17e604d433b86f50dee1ba48c3810f84161a7c1a140e5955603942748bf281cb043c5fc8013011e0394331819702323d1c27685570aba118ca1681450a26057c9cd4119976a0744072410f976a039455584eb021d03965558209039a) (ReplayFast.packedGroup 6 0x38c272804b0d5600945ae95971519009600280e30f76461c3dc86e92b66039456e4015807a0016002804b002a00943558055010e02944958927184a2b6405c807901c6020c2228c788173066c025865d01c602c63a986db0e9e1ba410884e9021e023c22f40a5800a0054012804b014a2ae42318ebd15a602c403c40a5800a038c0258015004a1aac04180b900f219743a986db014902e602a808704063af460d40a58096005403b86ab000a038c01280ff0156029408786e90e9e1974abb807906e62992052c0ab0436012c097937b014900160028b6715b2005401291e50ea61b6c3a786e90191001600a804b004a030c1bd80b900aa021caba8463000a01b461040c38172012c0128055010e02dc03680a4817302e40258015004a1aac02a808709ae038c06180b72b2e2d7422280a481870054108802523ca04d422a874f03aa1ba41a140b9809600540128a8d06f655d4061406d86921ac403681c7057a0e0c1d0829d057e079421f898c802b00940d5801500b208340df837b00aa021c0db804b0d56038c09a816f065e06d422280790cb605eca374015836e0c4c75e83510a6a034c231838f01c601e40a18999034a46bc1bb83d5002a071428f9134812301ac2a3408389d2565a012c025009606c46579575012100960258055010e06c46148caf15ba020c5b5837500f2111463e832f004a02462318c9e810706c41a88463195608b464f404b8122068c0258139071e01540438349009604e405c81a300aa021c06781230c663a540668082819f02e41218107065e01dc1a940b9827600f40d18055010e02e422281228173090c3538107028e0cbc95f404b8486012c091832f28621d3c374810725ae13a4071404b86f6090c35381a300aa021c071844500f2196c0bd8dd0800b01e4353804b0ea21f6c3a98785022a08ac3a5865b26da0ddc23180b9045206942f680f5112e00142d185a50baa188c2b58707231a49f40708290817301e41bb9575019d029603c83770d4e02e423180a5045206942f680d7037e012c44b88990e96168c00280d52a3214ac07140d78bda016410683272a69029603c83772aea029206ac5d70cb6045408f936c814b01e432e87530db61d3c3748463014a2d8c067c0790cba1d4c36d874f0dd2118c56980c981ca038a052c463122e2464108819b15a6040449e831309ae038c22f808f014902e605f803d184a068c26281b7183e55d42318c20807b02fc14280790172325c0648b6b007a2b72064c04b0ea61ef421a8adc8173032403c80d5017202fc03c80d7019e2d841bc830a819f56cc06784eb1519035e05f94d300f2125c0df40d581320322067c3772a11032605f84c51852307c98f80c58a4a038a061c46315a502fe05f8055010e224c61440bf817e086402a91b1010d02fe02a8087075e01e405480bf00aa021c359804529ce309205fc055010e04ec1a581a32c6e02e64e3813881530154a1a808680f3322c567825700f2321c02a808701522d7cad98c7f11263072054c07902aa321c12b8911121a56540198c7e814b076c07d816c811f058c0998137020603fc1d381188067066c354810b0652358c01980d901b636bc09980e280f3095ca2b8c8b00f22d7c567835108c632141168c808107086c29a80cf106901e663f815504ae0decaba846319010196ac587b70de6149c0d380d501f6058202ac25f00ca585402a4065836e068c02a808728ae020c61291cd10f608641b980b701fa30a41858c1c80ab021c03280790b5201540d5800100b2083419984630b56069203cc065010e01e42d481df011e01540528c2501a6021c31f800115b2087406440a5811e019404380010d56084444285a900f2118c569801303be03243288312811f019404380010d56084444285a900f2015400981df011e118c569833303e1023e03c80231e7e2d9c65783a50b521aac8f2837b0a561d346d687d50cf619ba032c00100aa04ec04886a7010e041c03c82430666118c41981c880ab000404380550122099409c80091626090a02ac54b00320104000808701c6029404780590e5a0cb429382152b6648dc3dc87bb0eda1c6c8c380790b5213940328409015258141e685e924e2176c13a80550f9d0296199872c811f00040718a8d0e5a038c00082150a96021c195832d00262ae402c8acd00f213940328f4701a60e3c1e9801d0da6072a043c0a50002023c5988087179a2f445d78217039a3af42318bc5179202c61bb9574811f023c00080a5810e2f34aaa8bae811f085c10281cd010e2f345e886a323ca118c7178bc8810f021c000808f16622ebc04cc54b0305023e1328bd0810f085c0e686a9175e2f440438b31008a2f141bf8aa500264ad403b810b033a3cf2043cbaf17a2085cb1b8aa5065604f2040c9cf12a101ee4c282b880eb0b0ca02406786f614ac1e7402380ea019c1e8802280df068c55f806f00b101d63248067279a0f442d0807b0c960a041d886430c76098c1a7849f000204b40e6808d08720164108843708760b9c15d837306be17cc03a833f154901ee1a3864900ce0f4414082450c8644a4ab0826300fa07a41bf814080eb0dac1b092f280cf019c324833708720c1c21b843b0852097c9e683d1034602344f482e700b20dcc5bf854b08c60204037d5751581019e21c843b0b2602c2027c417053e)))) (q (q (ReplayFast.packedGroup 6 0x340cd9401002a0b9c73d842b1d5a2dfc023829f08c203ac73f93fb11e2032c18285b51c3e0cd42ed8fa91f4a3e7c3e28fa2802b066c17b8385054a026c4d493d92156428c1f790a4801b17e411e815300d60034181866b016e000c00281a3002a25943278ae509d60bac142801105ae011a006c0b70bf208f413b815300d60dcc17b801506fa0a9404d807d000646c414481e703d2544484d804f0019005600281a30bde1c3c39e87110d9e2dfc0108015008e0c141688334803700241a2801905760b041c18277001217e4345805b10fa000c17b808508220ab4147964d003601f2010cb7f0346011c79b8735177630d416b82852a1214940348d85157e075c06c8065016900260058008803707dc0774009803221f4001827f0b5e008c31d86490c86071c4c2858b00fa0a7cb1a81a105560c248d1802902e2112c15d87110a6e2dfc367819b1c3e3eaa003c39d0007000ca2b80070026000c01281cd00122ef405b81bd044e2f0415b86a9256a042c055812f033a3bdc1859474801358540014007ab2a000e012800100120084001819b000e006c189846309ae087c0e6820d24ce1d4c36d874f0dd255d4087845f117a22ec047401b8002001c1bb80090006086c01080250626118c1a8801b1d7a062c4ac834080372fa41168be4800f00240038003804200240008025039a006c0018373166a4cdc14a804500562d145f0815b028e02b4019402b8002009410681cd00060dcc59a933700360a54022837b16660cbca8687530e921b6c3a786e9028e074459f887510f200843558013070224f4058807101fe0e1c0b5802b01b202ac334916d01460f0490b40038042002400081cd000655d42318b3880070094000800900420734106926708c61d4c36d874f0dd20394001403388c6300a00dc033166a0dcc0028021004a00f4000837b166a0dcc06e81cd0bde1aac1c0801b05a225bc01a8b32807b008406e81cd0bde0004355802500ee006c93282d117c200d619588ec8067008400280dd004a000410681cd009a499a010c227023600240128001041a073401081890066499c3a987491d7a07841a882250fce039c0454033804a00041068009004200cc1138373006a0b72019c227000200140198ebd05b900ce0e692670ea61e142318351035225ac1124021802600240128001041a073417292670ea61e1401080050be6168423181a912d64aa411283d309da09e2010c0250002046c107820d044e062422a806702f6022c0e881e080130094004803d182e00045a091e50e96474c3a986f906f62ef44648159041a073401f8bdd028e008401988bf1e5e304444781ff11d2105454d80af0262036c06f81748043305c8f2875302b207344c08beb26da008414680dd01be00143d98c0103fe2bbc7308095182100fe01e8c1700022d048f2874b23a60dec5de8159041a0734319833d007e0b144c08beb05c205ec9b691ab018e0a3406e80df000a1ecc60082df03fe010a01fc3830066011201ec001041a073401f832f00920b9401e91c324cd0126000820d039a1aac1eb855324961ed41b98b35266e474c019804517c256cc599404585d6593c0f78368807f000410681cd13da543201ec435000100260048183177900260048025007a01140698373003200fc0c5932702fe0a5414d8410808b0dcc0e680010d564e2c11384eb2b2e042c1948bb1025e02ac0dc964e807f00f416e8001004a0dcc00c820d039a1aac15a8555065601443da91d305720a348f08061000900f60e68001004a1aac01e803f05da01dc049403f804a13ac082403d804a0cac01e88d10442004c00e8166807b00941c7803d02d2004c79e403d800207341069267033654244dc8159119a2324058807280670a3414a91e10009009601981cd00b20094559884d10962a8c55b803d151246a40228aa925aa0dfc0a58004807b2a8c2858033954600040128ab30032016455b95b32b6a2a22012d457039a016400080252aea118c556402580022a8c55b837b007d00560fe81ed243e081a008d58b0f7a027a002c0150152038c01e8005183e00540128c910c6213b41a880111161009600281af00922b44105801500660092024c00509d22b4201ec005035e00cc00a8ad1041613a401e84ed192200960a483430dce009406f8700807b00140d7820b00aa021c60f803304c2005464b86a3062601b47ea8b6100f238e420791d90f2d00ce0028ad101c604bc0028c1f002a04d47588b60804b118c6464015802a00140198c1f004a0e0c01e4033817e0df4012c055010e21540198005183e034c0028015004a00f460f8055010e00cc2228c73069202ac5b0852923521edc3798ad10446051c07181a7101e05dc048403380aa021c1a4866b003200141608c1e804b001464b805510aa021a00acc2500aa021c0028c93017e0dfc42a4005802a0014025802511b6235c0db8033157100960028099002b001400a8025018a2daa012c005002a149c0714015800a152c00c8015010601540438025009206c40df81c503f20cac0cb838308fa0b0415883548093020c0028215009647743e08755002a01540438865088a01245ae832f1519012600a808300aa021c22280052b660122041c005036e02dcad98c28804b001410a804b23ba1edc3ea801500aa021c2228025036220340df4025800a) (ReplayFast.packedGroup 5 0x2692023c001038101161618324808700044d3403f858615d201ec0011fb100ee161963c807308c400240359dce0012019c001206500b6125800480570004813402980023f52013c001205d00960008fca8043000478a401b80023e5200bc00120550056000902c8013016454e8aff0766070a000c01b0002005400140018036008417f864b004a00040d18009073a005c21d800103460024012864b073a0c5400bce8727ee16a4840939b0ce2559a000c2ff004a005c17e864b073a0ae4160801b0002478c19c86d900be01f404b83c307250006012801700120bf43258f39073a08f408982b9051a006c0008027069a53f4002844f1e0a00e408b81090e121ccc17485690c4618942fa86ab0255009e00d800105fa0024012864b13620e7415c828d0582034c19582cf04da084443286ab26d21d4c3a880050db61f6c93a80811d1e025a012c01b0005003e007800280370d2400482810036009401480271de500a61a480090515009e00b933123560b62012c3490012008c145401b869200243c14017802e10ec00d8017004600240138029002e19a401240298036005c011800905e2009e4e880028037005c21d80170046002414586690036009617983988037005c01180092955005e00d82f7002e0bd412f800913a219241d8815d0b26014c16a82b88037000c1a48025002e0bdc00482810496092412382f9003655b49ef86490012451c4df40258006002417a828a8037071c00f82a30b3e4bc200bc2f500420be40048281047a0a2c2d0801b05ee45540028649002e068c2f7808d00b22afc56587e30d4e474c3eb91c8802f002414582f7032a0a042c9801b030e009400b80890571009618f831d054e0c5c05e8f008037008417b866b00120a2c324828100364fec779401b84be002417c802d04661c343e8828b0502164c0e385b50c92065417082eb003602dc020808d0b062afc55e81150bb5006e00482f900360a0200bc25d0742005cab6401b863a093c17582f700120af41e4801b01820afca0280a10896156c11140218012000c4e8875f04c5006e18f82a6802b002412f80628013002c1e880150012007409780e9013a15dc02e802700ba016c00c887d008201f41b1951121c23eac05385a1039e42a200ac00b001203a400c95b506b5002677c8008801b0b0474882352ad9002600580090722003443e800908d61c44367801b0bf2000c1259451068a01f4059801510aa03dc302827726ba1acc076836c802b02cc17d806b002a2404ab6401582a60dcc010400d80120d1400485f904ee0bec43e800302a611ac38687d10e1e1cf438886cf003215ec00d803b00fa)) (q (ReplayFast.packedGroup 4 0x9a008c00905060a2c013805b007e2dfa000c05105060004016801f01e20012000c28300222114998828b07a20002008c28b00120064020801d09ae0a0c0d183d10066009401580010c1619c400a8009034601cc0088206801b00ac0068026802b128400a400d87f60082004c009001e004c01040098692224c00680230c92002400f804f002e0a0416c8ef28013003400486490b5e008c00d81c7005e002c018402f8d6212f403d401b801a00243248023003600bc018c2812b863bca017c019058209bc21782ab053e01f200dc019006e0b02004c00d0046002400b828100960b641e38ef2802f003413e80390561002600680230012002c14080172b86108a00bc00b00460a3c14b842280130e3c1c1800d004600bc1408009055e00dc77a80428013006415d803100ea01f422680410056006c00b8021008e0fec1e695910dae01dc1438009052500de06080d10d3900be00685af0956006415d8dc5234601f402b802e801b00dc003828b05f609dc02d834501d20d741608303001a006447c83650d6212c201bc00705160e4413b834500a2006415d804d00320aec079803b0b0e544417b803680a3002c145400389fa000a003c283000d00160598004809f0934002404d810a0012025c0bb0009007e00f800480930d8c00240018002) (q (ReplayFast.packedGroup 3 0xd1c000838b002a0df4001830102520064014813500161a5c0084003800200741c580150c92000c0038025286e04a400b806b04ee04d4004800f0009004e09a803c801f006c02c807f0015000600980210002003a009c0010025002600480ca803700240d1401980122dfa00bc0090511005600480b68023002455e400d80122b2a005c009158d00061a480150002008c006800b08c60c4c77991f500220d6c046401180122594037400d8012000400a85a1001a2dfc008400d8046012413e800c802b1924000401180120cec0d185ef008a546c6248f0903f900060008011002a211401a83892a210056004800116fe) (ReplayFast.packedGroup 1 0x328ae0002001c001068e00043358001068e0004002800d071600541b980030252006400940058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32006 : (runProg 6 (evenMask 217) (s32006,get4 s32006 0) p32006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h100 h102 h104 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u90 Z2995 90) 122) 124)
  have u126 := (R u124 (R u122 (R u90 Z3004 90) 122) 124)
  have u114 := (R u124 (R u122 (R u90 Z3006 90) 122) 124)
  have u106 := (R u124 (R u122 (R u90 Z3007 90) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32006 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7141,(R u1 Z4 1)⟩,⟨Z758,(R Z4739 u76 76),Z758,Z758⟩,⟨(R (R u36 Z1839 36) u40 40),Z5288,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u127 Z2849 127),(R Z6223 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z179,Z4130,(R (R Z7317 u24 24) u88 88),Z179⟩,⟨(R (R Z1017 u82 82) u88 88),Z4894,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2095,Z5446,Z2095,Z2095⟩,⟨(R u63 Z3244 63),Z6546,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4302 u22 22),(R (R Z7557 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5009 u76 76),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2327,Z5729,Z2327,Z2327⟩,⟨Z3463,(R Z6731 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z632 15),(R Z4528 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1529,Z5140,Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z5996,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3683,Z6875,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4002,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4764,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1907 102),(R Z5319 u22 22),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2907 u88 88),(R (R Z6362 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4178,(R (R Z7400 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1063,(R (R Z4920 u76 76) u126 126),Z1063,Z1063⟩,⟨Z2145,(R Z5488 u106 106),Z2145,Z2145⟩,⟨Z3264,Z6582,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),Z4348,Z7657,(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5046 u76 76) u126 126),Z1388,Z1388⟩,⟨Z2355,(R Z5818 u106 106),Z2355,Z2355⟩,⟨Z3521,(R Z6761 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z690,(R Z4552 u126 126),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5179,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z6047 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3733,(R (R Z6947 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R Z7235 u82 82),(R u65 Z63 65)⟩,⟨Z939,(R Z4787 u22 22),Z939,Z939⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5362 u22 22) u126 126),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u124 Z3105 124),(R (R Z6396 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4228 u106 106),(R (R Z7502 u24 24) u88 88),(R u102 Z283 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4944 u22 22) u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2215,(R Z5625 u106 106),Z2215,Z2215⟩,⟨Z3324,Z6620,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z502 90),Z4440,Z7759,(R u90 Z502 90)⟩,⟨(R u124 Z1427 124),Z5069,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5844 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,(R (R Z6797 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z717,(R Z4656 u106 106),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5207 u22 22) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3764,Z7022,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4090 u76 76),(R Z7284 u82 82),(R u65 Z127 65)⟩,⟨Z972,(R Z4831 u106 106),Z972,Z972⟩,⟨Z2029,(R (R (R Z5402 u22 22) u106 106) u126 126),Z2029,Z2029⟩,⟨(R u127 Z3165 127),Z6474,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4264 u22 22),(R (R Z7526 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1235,(R Z4983 u76 76),Z1235,Z1235⟩,⟨Z2249,Z5660,Z2249,Z2249⟩,⟨Z3417,Z6680,Z3417,Z3417⟩⟩,⟨⟨Z573,(R Z4486 u106 106),Z7815,Z573⟩,⟨Z1483,Z5091,Z1483,Z1483⟩,⟨(R u49 Z2509 49),Z5954,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3641,Z6834,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z739 15),Z4696,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1811,(R Z5246 u126 126),Z1811,Z1811⟩,⟨(R u102 Z2789 102),Z6163,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3832,(R (R Z7085 u24 24) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),Z7165,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R Z4745 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5295 u106 106),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2859,Z6275,Z2859,Z2859⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4146,Z7341,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z4904 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2108,Z5451,Z2108,Z2108⟩,⟨(R u127 Z3250 127),Z6551,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4318,(R (R Z7562 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1344,(R Z5031 u76 76),Z1344,Z1344⟩,⟨Z2340,(R Z5734 u106 106),Z2340,Z2340⟩,⟨Z3488,Z6738,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),Z4534,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1537 90),Z5145,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2598 49),Z6007,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3697,Z6881,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,Z4007,(R (R (R Z7206 u24 24) u82 82) u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4771,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5326 u22 22) u126 126),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3018,(R (R Z6368 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z244,(R Z4190 u22 22),(R (R Z7406 u24 24) u88 88),Z244⟩,⟨Z1072,(R Z4925 u76 76),Z1072,Z1072⟩,⟨Z2154,(R (R Z5493 u106 106) u126 126),Z2154,Z2154⟩,⟨(R u63 Z3272 63),Z6588,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4354,Z7679,(R u65 Z449 65)⟩,⟨Z1393,(R Z5051 u76 76),Z1393,Z1393⟩,⟨Z2364,(R Z5827 u126 126),Z2364,Z2364⟩,⟨Z3536,Z6768,Z3536,Z3536⟩⟩,⟨⟨Z694,Z4628,Z694,Z694⟩,⟨(R Z1628 u24 24),Z5187,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2666 36),Z6066,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3741,(R (R Z6951 u24 24) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u76 76),(R Z7248 u82 82),(R u65 Z70 65)⟩,⟨Z949,(R Z4796 u22 22),Z949,Z949⟩,⟨(R u102 Z1970 102),(R Z5369 u22 22),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 (R u122 Z3111 122) 124),Z6419,(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4237,(R (R Z7507 u24 24) u88 88),(R u102 Z288 102)⟩,⟨(R Z1150 u24 24),(R (R Z4949 u22 22) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2224,(R Z5632 u106 106),Z2224,Z2224⟩,⟨Z3357,Z6655,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),Z4450,Z7770,(R u15 Z519 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5075 u22 22),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5851 u106 106) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3613,(R (R Z6802 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z721,(R Z4662 u106 106),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5214,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3774,Z7034,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z139,(R Z4100 u76 76),(R (R Z7293 u24 24) u88 88),Z139⟩,⟨Z979,Z4851,Z979,Z979⟩,⟨(R u104 Z2064 104),(R (R Z5411 u22 22) u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3197,Z6484,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z331 79),(R Z4272 u22 22),(R (R Z7534 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z4988 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2257 36),(R Z5686 u126 126),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3434,Z6695,Z3434,Z3434⟩⟩,⟨⟨Z585,Z4494,Z7846,Z585⟩,⟨Z1494,Z5099,Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z5963 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3652,Z6842,Z3652,Z3652⟩⟩,⟨⟨(R u79 Z744 79),(R Z4708 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),Z5252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6191 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3868,(R (R Z7091 u24 24) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R Z7176 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z4750 u76 76) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z5303,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6312,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4162 u106 106),Z7350,(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),(R Z4909 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),Z5458,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3254 127),Z6558,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4323,Z7638,(R Z400 u88 88)⟩,⟨Z1356,(R (R Z5036 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2344,Z5740,Z2344,Z2344⟩,⟨Z3495,Z6746,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1550 u126 126),Z5167,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2623 113),Z6015,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3708,Z6891,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u106 106),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4777 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1958 102),(R Z5348 u22 22),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6382 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4206,Z7425,(R (R Z270 u22 22) u38 38)⟩,⟨Z1111,(R Z4931 u76 76),Z1111,Z1111⟩,⟨Z2191,(R Z5507 u126 126),Z2191,Z2191⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6596,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z460,Z4360,Z7699,Z460⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨Z2378,Z5832,Z2378,Z2378⟩,⟨Z3543,Z6775,Z3543,Z3543⟩⟩,⟨⟨Z707,Z4636,Z707,Z707⟩,⟨(R Z1653 u88 88),(R Z5195 u22 22),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u124 Z2691 124),Z6082,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3749,(R (R Z6957 u24 24) u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4058 u22 22) u76 76),(R Z7254 u82 82),(R u1 Z92 1)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨Z1990,(R Z5392 u22 22),Z1990,Z1990⟩,⟨(R u124 Z3117 124),Z6439,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u102 Z292 102),Z4244,(R (R Z7512 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1155,(R Z4955 u76 76),Z1155,Z1155⟩,⟨Z2238,Z5639,Z2238,Z2238⟩,⟨Z3380,Z6662,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z550 79),Z4458,Z7784,(R u79 Z550 79)⟩,⟨Z1464,(R (R Z5081 u22 22) u106 106),Z1464,Z1464⟩,⟨Z2477,(R Z5859 u126 126),Z2477,Z2477⟩,⟨Z3617,Z6819,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5221 u126 126),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2750,Z6146,Z2750,Z2750⟩,⟨Z3813,(R Z7044 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4112 u76 76),Z7305,(R u36 Z148 36)⟩,⟨Z986,Z4856,Z986,Z986⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5431,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3201,Z6503,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4286 u22 22) u106 106),(R (R Z7541 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1315 90),(R Z4998 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨Z3451,(R Z6714 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z589,Z4502,Z589,Z589⟩,⟨Z1499,(R Z5120 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z5982,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3660,Z6850,Z3660,Z3660⟩⟩,⟨⟨(R u79 Z748 79),(R Z4720 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1822 36),Z5260,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2820 63),(R Z6199 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3876,Z7112,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R Z7184 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4756,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R Z5311 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2886,(R (R Z6354 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z4172,Z7375,(R u65 Z221 65)⟩,⟨Z1053,(R Z4915 u76 76),Z1053,Z1053⟩,⟨Z2138,(R Z5481 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3259 127),Z6571,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4339,Z7648,(R u1 Z415 1)⟩,⟨Z1366,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1366,Z1366⟩,⟨Z2349,Z5747,Z2349,Z2349⟩,⟨Z3501,(R Z6753 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z669,Z4544,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6023,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3719,(R Z6908 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R Z7228 u82 82),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),Z4781,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5355 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3063 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,Z4211,(R (R Z7490 u24 24) u88 88),Z275⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4937 u22 22) u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2209,(R Z5601 u106 106),Z2209,Z2209⟩,⟨Z3317,Z6612,Z3317,Z3317⟩⟩,⟨⟨(R Z480 u26 26),Z4424,Z7736,(R Z480 u26 26)⟩,⟨(R u90 Z1421 90),Z5065,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2401,(R Z5839 u106 106),Z2401,Z2401⟩,⟨Z3575,(R (R Z6793 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z713,(R Z4648 u126 126),Z713,Z713⟩,⟨(R Z1657 u88 88),(R (R Z5201 u22 22) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z6092,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3760,Z6996,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u76 76),(R Z7267 u82 82),(R u65 Z116 65)⟩,⟨Z966,Z4808,Z966,Z966⟩,⟨(R u104 Z2004 104),(R (R Z5397 u22 22) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3127 63),Z6455,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4254 u22 22),(R (R Z7519 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R Z4962 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2243,(R Z5651 u126 126),Z2243,Z2243⟩,⟨Z3395,Z6668,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),Z4470,Z7792,(R u79 Z557 79)⟩,⟨Z1471,(R Z5085 u22 22),Z1471,Z1471⟩,⟨(R u104 Z2494 104),(R Z5867 u126 126),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3632,Z6826,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z734 15),Z4684,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R Z5240 u106 106),Z1783,Z1783⟩,⟨(R (R Z2776 u22 22) u38 38),Z6155,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3828,(R Z7050 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4123,(R (R Z7310 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z1004,(R Z4885 u106 106),Z1004,Z1004⟩,⟨Z2083,Z5439,Z2083,Z2083⟩,⟨(R u63 Z3235 63),Z6535,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,(R Z4294 u22 22),(R (R Z7552 u24 24) u88 88),Z353⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5005 u76 76) u106 106),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2316,(R Z5725 u106 106),Z2316,Z2316⟩,⟨Z3456,Z6721,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),Z4521,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z5130,Z1510,Z1510⟩,⟨(R (R (R u113 Z2540 113) u114 114) u121 121),Z5991,(R (R (R u113 Z2540 113) u114 114) u121 121),(R (R (R u113 Z2540 113) u114 114) u121 121)⟩,⟨Z3666,Z6869,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z753 79),(R Z4734 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1832 36),Z5264,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2840 127),(R Z6215 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3880,Z7133,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7158,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4740 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5291 u126 126),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u127 Z2850 127),(R Z6227 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4138,(R (R Z7318 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4897 u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2096,(R Z5447 u106 106),Z2096,Z2096⟩,⟨(R u63 Z3247 63),Z6547,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4304 u22 22),(R (R Z7558 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5011 u76 76) u126 126),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2331,(R Z5731 u126 126),Z2331,Z2331⟩,⟨Z3464,(R (R Z6734 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z633 15),Z4530,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u90 Z1531 90),(R Z5141 u106 106),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2548 49),Z5999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3684,Z6876,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4004,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4767 u126 126),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1911,(R (R Z5320 u22 22) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2927 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4180,(R (R Z7401 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1064,(R (R Z4921 u22 22) u76 76),Z1064,Z1064⟩,⟨Z2147,(R Z5489 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3266 63),Z6583,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,Z7662,(R u65 Z441 65)⟩,⟨Z1389,(R Z5047 u76 76),Z1389,Z1389⟩,⟨Z2358,(R Z5819 u106 106),Z2358,Z2358⟩,⟨Z3522,(R Z6762 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z691,(R Z4622 u106 106),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5183,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2653 36),Z6050,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3735,(R (R Z6948 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u126 126),(R Z7236 u82 82),(R u65 Z65 65)⟩,⟨Z941,(R Z4788 u22 22),Z941,Z941⟩,⟨(R u102 Z1967 102),(R Z5365 u22 22),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 (R u122 Z3108 122) 124),Z6406,(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨Z284,Z4232,(R (R Z7503 u24 24) u88 88),Z284⟩,⟨Z1129,(R (R (R Z4945 u22 22) u76 76) u106 106),Z1129,Z1129⟩,⟨Z2217,Z5628,Z2217,Z2217⟩,⟨Z3325,Z6623,Z3325,Z3325⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4442 u106 106),Z7760,(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1429 124),Z5070,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5846 u106 106) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3594,(R (R Z6798 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z718,(R Z4657 u106 106),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5209,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6127,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3765,Z7027,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u76 76),(R Z7285 u82 82),(R u65 Z128 65)⟩,⟨Z973,(R Z4837 u126 126),Z973,Z973⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5404 u22 22),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3166 127),Z6479,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4266 u22 22),(R (R Z7527 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1256 u26 26),(R (R Z4984 u76 76) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2251 36),(R Z5662 u126 126),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3418,Z6683,Z3418,Z3418⟩⟩,⟨⟨Z579,(R Z4488 u106 106),Z7838,Z579⟩,⟨Z1490,Z5094,Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z5958,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3642,Z6835,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z741 15),Z4698,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),Z5247,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2795 102),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3854,(R (R Z7086 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3978,Z7168,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4746 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5297 u106 106) u126 126),Z1871,Z1871⟩,⟨Z2870,Z6276,Z2870,Z2870⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4148,Z7343,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4905 u22 22) u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2109,(R Z5453 u126 126),Z2109,Z2109⟩,⟨(R u127 Z3251 127),Z6552,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4320,(R (R Z7564 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1345,(R Z5032 u76 76),Z1345,Z1345⟩,⟨Z2341,(R Z5735 u106 106),Z2341,Z2341⟩,⟨Z3489,Z6742,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z647 79),Z4535,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),(R Z5147 u126 126),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),Z6010,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,(R Z6884 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4772,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5341 u22 22),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3031 63),(R (R Z6370 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z247,(R Z4192 u22 22),(R (R Z7408 u24 24) u88 88),Z247⟩,⟨Z1074,(R Z4926 u76 76),Z1074,Z1074⟩,⟨(R Z2159 u58 58),(R Z5498 u126 126),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3273 63),Z6591,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4355,Z7688,(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5053 u76 76) u126 126),Z1394,Z1394⟩,⟨Z2367,Z5828,Z2367,Z2367⟩,⟨Z3539,Z6769,Z3539,Z3539⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1629,(R Z5189 u126 126),Z1629,Z1629⟩,⟨(R Z2669 u60 60),Z6068,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3742,(R (R Z6954 u24 24) u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4053 u76 76),(R Z7251 u82 82),(R Z87 u82 82)⟩,⟨Z950,(R (R Z4798 u22 22) u126 126),Z950,Z950⟩,⟨(R u102 Z1975 102),(R Z5370 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 (R u122 Z3112 122) 124),Z6420,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨(R u102 Z289 102),Z4238,(R (R Z7508 u24 24) u88 88),(R u102 Z289 102)⟩,⟨(R Z1151 u24 24),(R (R (R Z4951 u22 22) u76 76) u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2230,(R Z5634 u106 106),Z2230,Z2230⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z524 15),Z4452,Z7771,(R u15 Z524 15)⟩,⟨(R u124 Z1438 124),(R Z5076 u22 22),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨Z3614,(R (R Z6803 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z722,(R Z4664 u106 106),Z722,Z722⟩,⟨Z1712,(R Z5215 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6134,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3794,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4106 u76 76),Z7296,Z141⟩,⟨Z980,(R Z4852 u106 106),Z980,Z980⟩,⟨(R u104 Z2065 104),(R Z5412 u22 22),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3198 u58 58),Z6495,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4282 u22 22),(R (R Z7535 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R (R Z4990 u76 76) u126 126),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2260 36),(R Z5689 u106 106),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3436,Z6703,Z3436,Z3436⟩⟩,⟨⟨Z586,Z4496,Z586,Z586⟩,⟨Z1495,(R Z5101 u126 126),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3653,Z6843,Z3653,Z3653⟩⟩,⟨⟨(R u79 Z745 79),Z4710,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5254,Z1817,Z1817⟩,⟨(R u63 Z2811 63),(R Z6194 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3873,(R (R Z7092 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u22 22),(R Z7177 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z5304,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6315,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u106 106),Z7351,(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R Z4910 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2133 u106 106) u121 121),Z5460,(R (R Z2133 u106 106) u121 121),(R (R Z2133 u106 106) u121 121)⟩,⟨(R u127 Z3255 127),Z6559,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,Z4326,Z7643,Z406⟩,⟨Z1357,(R (R Z5037 u76 76) u106 106),Z1357,Z1357⟩,⟨Z2345,Z5743,Z2345,Z2345⟩,⟨Z3496,(R Z6748 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),Z4539,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z5168,Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z6018,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3710,Z6896,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4024 u106 106),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z40 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4778,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),(R Z5349 u22 22),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6384 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4208,Z7429,(R (R Z271 u22 22) u38 38)⟩,⟨Z1112,(R Z4933 u76 76),Z1112,Z1112⟩,⟨Z2192,Z5587,Z2192,Z2192⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6607,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z463,(R Z4366 u126 126),Z7700,Z463⟩,⟨Z1411,Z5060,Z1411,Z1411⟩,⟨(R u102 Z2383 102),(R Z5834 u126 126),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3553,Z6776,Z3553,Z3553⟩⟩,⟨⟨Z708,Z4638,Z708,Z708⟩,⟨(R Z1654 u88 88),(R Z5196 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6084,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3756,Z6971,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4060 u22 22) u76 76),(R Z7255 u82 82),(R u1 Z102 1)⟩,⟨Z961,Z4805,Z961,Z961⟩,⟨(R Z1998 u40 40),(R Z5393 u22 22),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u124 Z3122 124),Z6450,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4250 u126 126),(R (R Z7513 u24 24) u88 88),(R u102 Z293 102)⟩,⟨Z1167,(R Z4958 u76 76),Z1167,Z1167⟩,⟨Z2240,Z5640,Z2240,Z2240⟩,⟨Z3392,Z6663,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z551 79),Z4459,Z7787,(R u79 Z551 79)⟩,⟨Z1465,(R Z5082 u22 22),Z1465,Z1465⟩,⟨(R Z2478 u40 40),(R Z5861 u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3618,Z6820,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z730 15),Z4678,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,Z5235,Z1765,Z1765⟩,⟨Z2753,Z6147,Z2753,Z2753⟩,⟨Z3817,(R Z7047 u82 82),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4120 u76 76) u126 126),(R (R Z7307 u24 24) u88 88),(R u36 Z154 36)⟩,⟨Z990,(R Z4858 u126 126),Z990,Z990⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5432,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3232 63),Z6512,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4287 u22 22) u106 106),(R (R Z7542 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),(R Z4999 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2300,Z5702,Z2300,Z2300⟩,⟨Z3452,(R (R Z6717 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z590,Z4504,Z590,Z590⟩,⟨Z1500,Z5123,Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z5983,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3661,Z6851,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z749 79),(R Z4726 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1826 36),(R Z5261 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2826 63),(R Z6200 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3877,Z7113,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R Z7185 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4757,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R Z5314 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 Z2888 104),(R (R Z6355 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4173,Z7392,(R u65 Z225 65)⟩,⟨Z1057,(R Z4916 u76 76),Z1057,Z1057⟩,⟨Z2140,Z5484,Z2140,Z2140⟩,⟨(R u127 Z3260 127),Z6572,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4340,Z7649,(R u1 Z426 1)⟩,⟨Z1375,(R Z5042 u76 76),Z1375,Z1375⟩,⟨Z2351,(R Z5749 u126 126),Z2351,Z2351⟩,⟨Z3510,(R Z6754 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z671,(R Z4549 u126 126),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6030,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3721,(R Z6912 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R Z7229 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4783 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5356 u22 22) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u124 (R u122 Z3099 122) 124),(R (R Z6390 u24 24) u88 88),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z276,Z4221,(R (R Z7491 u24 24) u88 88),Z276⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4939 u22 22) u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2211,Z5604,Z2211,Z2211⟩,⟨Z3318,Z6615,Z3318,Z3318⟩⟩,⟨⟨(R Z483 u26 26),Z4426,Z7738,(R Z483 u26 26)⟩,⟨(R u90 Z1422 90),(R Z5066 u106 106),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3578,(R (R Z6794 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z714,(R Z4650 u106 106),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5202 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6103 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3761,Z6998,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),(R Z7278 u82 82),(R u65 Z117 65)⟩,⟨Z967,Z4809,Z967,Z967⟩,⟨(R u104 Z2006 104),(R (R Z5398 u22 22) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3128 63),Z6456,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4255 u22 22),(R (R Z7522 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R Z4963 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2244 36),Z5655,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3397,Z6675,Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),Z4472,Z7794,(R Z562 u76 76)⟩,⟨Z1478,(R (R Z5087 u22 22) u126 126),Z1478,Z1478⟩,⟨(R u104 Z2495 104),(R Z5870 u126 126),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3635,Z6827,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z735 15),(R Z4690 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z5241,Z1791,Z1791⟩,⟨(R (R Z2778 u22 22) u38 38),Z6158,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3829,(R (R Z7054 u24 24) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4124,(R (R Z7312 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z1005,(R Z4886 u106 106),Z1005,Z1005⟩,⟨Z2084,Z5440,Z2084,Z2084⟩,⟨(R u63 Z3238 63),Z6536,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z354,(R Z4296 u22 22),(R (R Z7553 u24 24) u88 88),Z354⟩,⟨(R u90 Z1326 90),(R Z5006 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2318,Z5726,Z2318,Z2318⟩,⟨Z3458,Z6726,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4522,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z5131 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z5992,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3668,Z6870,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4735 u22 22) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1833 36),Z5265,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2841 127),(R Z6219 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3881,Z7134,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3973 u76 76),Z7159,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5292 u106 106),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4140,Z7324,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4900 u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2104,Z5448,Z2104,Z2104⟩,⟨(R u127 Z3248 127),Z6548,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4310 u22 22) u126 126),(R (R Z7559 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,(R (R Z5029 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2338,(R Z5732 u106 106),Z2338,Z2338⟩,⟨Z3465,Z6736,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5143,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),Z6000,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3686,Z6878,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4005,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4768 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R Z5323 u22 22),Z1912,Z1912⟩,⟨(R u49 Z2930 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4186 u126 126),(R (R Z7402 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1070,(R Z4922 u76 76),Z1070,Z1070⟩,⟨Z2149,(R Z5490 u106 106),Z2149,Z2149⟩,⟨(R u63 Z3267 63),Z6584,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,Z7673,(R u65 Z446 65)⟩,⟨Z1390,(R Z5048 u76 76),Z1390,Z1390⟩,⟨Z2360,(R Z5820 u106 106),Z2360,Z2360⟩,⟨Z3524,(R (R Z6765 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z692,(R Z4624 u106 106),Z692,Z692⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R u36 Z2659 36),Z6054,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3738,(R (R Z6949 u24 24) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u126 126),(R Z7243 u82 82),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4792 u22 22) u106 106),Z943,Z943⟩,⟨(R u102 Z1968 102),(R (R Z5366 u22 22) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 (R u122 Z3109 122) 124),Z6411,(R u124 (R u122 Z3109 122) 124),(R u124 (R u122 Z3109 122) 124)⟩⟩,⟨⟨Z285,Z4234,(R (R Z7504 u24 24) u88 88),Z285⟩,⟨Z1141,(R (R Z4946 u22 22) u76 76),Z1141,Z1141⟩,⟨Z2218,Z5629,Z2218,Z2218⟩,⟨Z3326,Z6624,Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z4444 u106 106),Z7764,Z512⟩,⟨(R u90 Z1431 90),(R Z5072 u126 126),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3595,(R (R Z6800 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z719,(R Z4659 u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3769,Z7028,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4096 u76 76) u106 106),(R Z7287 u82 82),(R u65 Z129 65)⟩,⟨Z974,Z4838,Z974,Z974⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5405 u22 22),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z3175 u121 121) u126 126),Z6482,(R (R Z3175 u121 121) u126 126),(R (R Z3175 u121 121) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4268 u22 22),(R (R Z7528 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),(R Z4985 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u36 Z2253 36),Z5681,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3420,Z6691,Z3420,Z3420⟩⟩,⟨⟨Z580,Z4490,Z7843,Z580⟩,⟨Z1491,(R Z5095 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z5959,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3644,Z6836,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),Z5250,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2801 u114 114) u126 126),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2801 u114 114) u126 126),(R (R Z2801 u114 114) u126 126)⟩,⟨Z3861,(R (R Z7089 u24 24) u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3980,Z7170,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4747 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),Z5299,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),Z6283,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4158,Z7345,(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,(R Z4906 u76 76),Z1023,Z1023⟩,⟨Z2122,Z5456,Z2122,Z2122⟩,⟨(R u127 Z3252 127),Z6555,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4321,Z7633,(R u104 Z394 104)⟩,⟨Z1350,(R Z5033 u76 76),Z1350,Z1350⟩,⟨Z2342,(R (R Z5737 u106 106) u126 126),Z2342,Z2342⟩,⟨Z3491,Z6744,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),Z4536,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1540,(R Z5165 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2621 113),Z6011,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3703,(R (R Z6887 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4773,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5344 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3037 63),(R (R Z6371 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,Z4202,Z7419,Z249⟩,⟨Z1075,(R Z4929 u76 76),Z1075,Z1075⟩,⟨(R Z2162 u58 58),Z5503,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3274 63),Z6592,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,Z7692,(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5055 u76 76) u126 126),Z1399,Z1399⟩,⟨(R Z2370 u38 38),Z5829,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3540,Z6770,Z3540,Z3540⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨(R Z1630 u24 24),(R Z5191 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 Z2678 124),Z6070,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3746,(R (R Z6955 u24 24) u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R Z4055 u76 76),(R Z7252 u82 82),Z88⟩,⟨Z951,Z4800,Z951,Z951⟩,⟨Z1977,(R (R Z5372 u22 22) u126 126),Z1977,Z1977⟩,⟨(R u124 (R u122 Z3113 122) 124),Z6431,(R u124 (R u122 Z3113 122) 124),(R u124 (R u122 Z3113 122) 124)⟩⟩,⟨⟨Z290,Z4239,(R (R Z7509 u24 24) u88 88),Z290⟩,⟨(R Z1153 u24 24),(R Z4953 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2236,(R Z5635 u106 106),Z2236,Z2236⟩,⟨Z3375,Z6659,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z525 15),Z4454,Z7782,(R u15 Z525 15)⟩,⟨Z1447,(R Z5077 u22 22),Z1447,Z1447⟩,⟨(R Z2475 u40 40),(R Z5856 u126 126),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3615,(R (R Z6804 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z723,(R (R Z4672 u106 106) u126 126),Z723,Z723⟩,⟨(R u36 Z1726 36),Z5218,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2744 113),Z6135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3808,(R Z7041 u82 82),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z146,(R Z4108 u76 76),Z7299,Z146⟩,⟨Z984,Z4854,Z984,Z984⟩,⟨(R u104 Z2066 104),(R (R Z5414 u22 22) u126 126),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3199 u58 58),Z6496,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4284 u22 22),(R (R Z7536 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z4991 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u124 Z2274 124),(R Z5690 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3437,Z6704,Z3437,Z3437⟩⟩,⟨⟨Z587,Z4498,Z587,Z587⟩,⟨Z1496,Z5116,Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3654,Z6844,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1820 36),Z5255,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2814 63),(R Z6195 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3874,(R (R Z7093 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3988 u22 22),(R Z7180 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4752 u22 22),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,Z5307,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z6335,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4166,Z7360,(R u1 Z201 1)⟩,⟨Z1051,(R Z4913 u76 76),Z1051,Z1051⟩,⟨(R (R Z2134 u106 106) u121 121),Z5461,(R (R Z2134 u106 106) u121 121),(R (R Z2134 u106 106) u121 121)⟩,⟨(R u127 Z3257 127),Z6560,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4328,Z7646,(R u1 Z408 1)⟩,⟨Z1361,(R (R Z5038 u76 76) u106 106),Z1361,Z1361⟩,⟨Z2347,Z5744,Z2347,Z2347⟩,⟨Z3498,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z4540,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5171 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3716,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z41 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4779,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1960 102),(R (R Z5351 u22 22) u126 126),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3061 127),(R (R Z6386 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4209,Z7475,(R (R Z272 u22 22) u38 38)⟩,⟨Z1122,(R Z4934 u76 76),Z1122,Z1122⟩,⟨Z2203,(R Z5591 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3299 127),Z6608,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z472,(R Z4368 u126 126),Z7701,Z472⟩,⟨(R (R Z1416 u26 26) u60 60),Z5061,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u102 Z2389 102),(R Z5836 u126 126),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3557,Z6777,Z3557,Z3557⟩⟩,⟨⟨Z709,Z4640,Z709,Z709⟩,⟨Z1655,(R Z5197 u22 22),Z1655,Z1655⟩,⟨Z2700,Z6086,Z2700,Z2700⟩,⟨Z3758,Z6977,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u76 76),(R Z7260 u82 82),(R u1 Z104 1)⟩,⟨Z964,(R Z4806 u106 106),Z964,Z964⟩,⟨(R Z2001 u40 40),(R Z5394 u22 22),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3124,Z6451,Z3124,Z3124⟩⟩,⟨⟨Z294,(R Z4252 u126 126),(R (R Z7517 u24 24) u88 88),Z294⟩,⟨Z1168,(R (R Z4959 u76 76) u106 106),Z1168,Z1168⟩,⟨Z2241,Z5643,Z2241,Z2241⟩,⟨Z3393,Z6664,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z555 79),Z4460,Z7788,(R u79 Z555 79)⟩,⟨Z1469,(R Z5083 u22 22),Z1469,Z1469⟩,⟨(R Z2479 u40 40),Z5863,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3619,Z6823,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),Z4680,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z5236,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2755,Z6150,Z2755,Z2755⟩,⟨Z3823,(R Z7048 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,Z4121,(R (R Z7308 u24 24) u88 88),Z158⟩,⟨(R Z993 u24 24),Z4878,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u104 Z2076 104),Z5435,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3233 63),Z6515,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4288 u22 22) u106 106),(R (R Z7543 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5001 u76 76) u126 126),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2301,(R Z5704 u126 126),Z2301,Z2301⟩,⟨Z3454,Z6719,Z3454,Z3454⟩⟩,⟨⟨Z591,(R Z4510 u126 126),Z591,Z591⟩,⟨Z1503,Z5124,Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z5986,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3663,Z6853,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z750 79),(R Z4728 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1827 36),Z5262,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2834 127),(R Z6203 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3878,Z7114,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R Z7186 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4761 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),(R Z5315 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u104 Z2891 104),(R (R Z6358 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4174,Z7393,(R u65 Z226 65)⟩,⟨Z1058,(R Z4917 u76 76),Z1058,Z1058⟩,⟨Z2141,Z5485,Z2141,Z2141⟩,⟨(R u127 Z3261 127),Z6579,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),Z7654,(R u65 Z434 65)⟩,⟨Z1381,(R Z5043 u76 76),Z1381,Z1381⟩,⟨Z2352,(R Z5751 u126 126),Z2352,Z2352⟩,⟨Z3517,(R Z6759 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z688,(R Z4550 u126 126),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5177 u106 106) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6042,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3722,(R Z6914 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R Z7233 u82 82),(R u1 Z45 1)⟩,⟨Z917,(R Z4784 u22 22),Z917,Z917⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5359 u22 22),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u124 (R u122 Z3100 122) 124),(R (R Z6394 u24 24) u88 88),(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨Z281,Z4223,(R (R Z7498 u24 24) u88 88),Z281⟩,⟨(R Z1126 u88 88),(R (R Z4940 u22 22) u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2212,Z5605,Z2212,Z2212⟩,⟨Z3320,Z6616,Z3320,Z3320⟩⟩,⟨⟨(R Z484 u26 26),Z4428,Z7755,(R Z484 u26 26)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5067,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5842 u106 106) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3585,(R (R Z6795 u24 24) u88 88),Z3585,Z3585⟩⟩,⟨⟨Z715,(R Z4651 u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5204 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2724,(R (R Z6114 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3762,Z7004,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4078 u76 76),(R Z7279 u82 82),(R u65 Z118 65)⟩,⟨Z969,Z4810,Z969,Z969⟩,⟨(R u104 Z2009 104),(R (R Z5399 u22 22) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3140 63),Z6458,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4256 u22 22),(R (R Z7523 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z4965 u76 76) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2246,(R Z5656 u106 106),Z2246,Z2246⟩,⟨Z3399,Z6676,Z3399,Z3399⟩⟩,⟨⟨Z568,Z4482,Z7808,Z568⟩,⟨Z1481,Z5089,Z1481,Z1481⟩,⟨(R u104 Z2498 104),Z5879,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3637,Z6829,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z736 15),(R Z4692 u126 126),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,Z5243,Z1808,Z1808⟩,⟨(R u102 Z2782 102),Z6159,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3830,(R (R Z7083 u24 24) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,(R Z4126 u22 22),(R (R Z7315 u24 24) u88 88),Z162⟩,⟨Z1006,(R (R Z4888 u106 106) u126 126),Z1006,Z1006⟩,⟨Z2087,(R Z5442 u126 126),Z2087,Z2087⟩,⟨(R u63 Z3239 63),Z6539,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4298 u22 22),(R (R Z7554 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5007 u76 76),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2319,Z5727,Z2319,Z2319⟩,⟨Z3460,Z6727,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),Z4523,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),Z5134,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z5994,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3670,Z6871,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z755 79),(R Z4736 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1834 36),(R Z5267 u126 126),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2846 127),(R Z6220 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3882,Z7135,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3975 u76 76),Z7163,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R Z4744 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5294 u106 106),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2855,Z6255,Z2855,Z2855⟩⟩,⟨⟨(R Z190 u100 100),Z4142,Z7340,(R Z190 u100 100)⟩,⟨(R Z1020 u82 82),(R Z4902 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2105,Z5450,Z2105,Z2105⟩,⟨(R u127 Z3249 127),Z6550,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4312 u22 22) u126 126),(R (R Z7561 u24 24) u88 88),(R u104 Z383 104)⟩,⟨Z1343,(R Z5030 u76 76),Z1343,Z1343⟩,⟨Z2339,(R Z5733 u106 106),Z2339,Z2339⟩,⟨Z3467,Z6737,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z645 79),Z4533,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1534,Z5144,Z1534,Z1534⟩,⟨(R u49 Z2597 49),Z6006,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3688,Z6879,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4769,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5324 u22 22),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4188 u126 126),(R (R Z7403 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1071,(R Z4924 u76 76),Z1071,Z1071⟩,⟨Z2151,(R Z5491 u106 106),Z2151,Z2151⟩,⟨(R u63 Z3268 63),Z6587,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4353,Z7678,(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5050 u76 76) u126 126),Z1392,Z1392⟩,⟨Z2361,Z5824,Z2361,Z2361⟩,⟨Z3525,Z6767,Z3525,Z3525⟩⟩,⟨⟨Z693,Z4626,Z693,Z693⟩,⟨(R Z1627 u24 24),(R Z5186 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2660,Z6064,Z2660,Z2660⟩,⟨Z3739,(R (R Z6950 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u76 76),(R Z7245 u82 82),(R u65 Z68 65)⟩,⟨Z948,(R Z4795 u22 22),Z948,Z948⟩,⟨(R u102 Z1969 102),(R Z5367 u22 22),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 (R u122 Z3110 122) 124),Z6415,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨Z287,Z4236,(R (R Z7506 u24 24) u88 88),Z287⟩,⟨Z1142,(R (R Z4948 u22 22) u76 76),Z1142,Z1142⟩,⟨Z2219,(R Z5631 u126 126),Z2219,Z2219⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z518 15),Z4448,Z7766,(R u15 Z518 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z5073 u22 22),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5849 u106 106) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3596,(R (R Z6801 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z720,(R Z4660 u106 106),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3773,Z7029,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R Z7290 u82 82),(R u65 Z130 65)⟩,⟨Z978,(R Z4848 u126 126),Z978,Z978⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5408 u22 22),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3186,Z6483,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z328 79),(R Z4270 u22 22),(R (R Z7529 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z4987 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2255,Z5683,Z2255,Z2255⟩,⟨Z3432,Z6692,Z3432,Z3432⟩⟩,⟨⟨Z581,Z4492,Z7844,Z581⟩,⟨Z1493,Z5098,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R Z5962 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3645,Z6839,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z743 79),(R Z4706 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R Z5251 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,(R Z6186 u82 82),Z2806,Z2806⟩,⟨Z3866,(R (R Z7090 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z4748 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),(R Z5302 u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z6294 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z194,Z4160,Z7349,Z194⟩,⟨Z1037,(R Z4908 u76 76),Z1037,Z1037⟩,⟨(R (R Z2130 u106 106) u121 121),(R Z5457 u106 106),(R (R Z2130 u106 106) u121 121),(R (R Z2130 u106 106) u121 121)⟩,⟨(R u127 Z3253 127),Z6556,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4322,Z7634,(R u104 Z397 104)⟩,⟨Z1355,(R (R Z5035 u76 76) u126 126),Z1355,Z1355⟩,⟨Z2343,Z5739,Z2343,Z2343⟩,⟨Z3493,Z6745,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),Z4537,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1543 90),Z5166,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2622 113),Z6012,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3704,Z6889,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4776,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5345 u22 22) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6372 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z258,Z4204,Z7424,Z258⟩,⟨Z1110,(R (R Z4930 u76 76) u106 106),Z1110,Z1110⟩,⟨Z2189,(R Z5505 u126 126),Z2189,Z2189⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6595,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z459,Z4358,Z7694,Z459⟩,⟨Z1400,(R Z5057 u22 22),Z1400,Z1400⟩,⟨(R u102 Z2376 102),(R Z5831 u126 126),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3542,Z6773,Z3542,Z3542⟩⟩,⟨⟨Z704,Z4634,Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5193 u22 22),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 Z2682 124),Z6078,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3747,(R (R Z6956 u24 24) u88 88),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4056 u76 76),(R Z7253 u82 82),(R u1 Z91 1)⟩,⟨Z952,Z4801,Z952,Z952⟩,⟨Z1989,(R (R Z5390 u22 22) u106 106),Z1989,Z1989⟩,⟨(R u124 Z3114 124),Z6436,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4240,(R (R Z7510 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),(R Z4954 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2237,(R (R Z5637 u106 106) u126 126),Z2237,Z2237⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),Z4456,Z7783,(R u15 Z531 15)⟩,⟨Z1452,(R Z5080 u22 22),Z1452,Z1452⟩,⟨(R Z2476 u40 40),Z5857,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3616,Z6818,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z727 15),Z4674,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),Z5219,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3810,(R Z7043 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z147,(R Z4110 u76 76),Z7303,Z147⟩,⟨Z985,Z4855,Z985,Z985⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5416 u22 22) u126 126),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z3200 u58 58),Z6499,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4285 u22 22) u106 106),(R (R Z7537 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1287 u121 121),(R Z4996 u76 76),(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z5692 u106 106) u126 126),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3439,Z6713,Z3439,Z3439⟩⟩,⟨⟨Z588,Z4500,Z588,Z588⟩,⟨Z1497,Z5119,Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3656,Z6845,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z747 79),(R Z4718 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1821 36),(R Z5257 u126 126),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2815 63),(R Z6196 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3875,Z7108,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R Z7183 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4753,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R Z5309 u126 126),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6350 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4170,Z7371,(R u1 Z213 1)⟩,⟨Z1052,(R (R Z4914 u76 76) u106 106),Z1052,Z1052⟩,⟨Z2137,(R Z5463 u126 126),Z2137,Z2137⟩,⟨(R u127 Z3258 127),Z6563,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4337,Z7647,(R u1 Z414 1)⟩,⟨Z1362,(R (R Z5039 u76 76) u106 106),Z1362,Z1362⟩,⟨Z2348,(R Z5746 u126 126),Z2348,Z2348⟩,⟨Z3500,(R Z6752 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6020,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3718,(R Z6907 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R Z7222 u82 82),(R u1 Z42 1)⟩,⟨(R Z887 u22 22),Z4780,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5352 u22 22),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3062 127),(R (R Z6387 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4210,(R (R Z7489 u24 24) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4936 u76 76) u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2204,Z5595,Z2204,Z2204⟩,⟨(R u127 Z3300 127),Z6611,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z474,Z4422,Z7702,Z474⟩,⟨(R (R Z1418 u26 26) u60 60),Z5062,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z5838 u106 106),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3559,(R (R Z6779 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z710,(R Z4646 u126 126),Z710,Z710⟩,⟨(R Z1656 u88 88),(R Z5200 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),Z6090,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3759,Z6992,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u76 76),(R Z7262 u82 82),(R u65 Z115 65)⟩,⟨Z965,Z4807,Z965,Z965⟩,⟨(R Z2002 u40 40),(R (R Z5396 u22 22) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3125 63),Z6454,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z300,(R Z4253 u22 22),(R (R Z7518 u24 24) u88 88),Z300⟩,⟨(R Z1176 u88 88),(R Z4960 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2242,Z5647,Z2242,Z2242⟩,⟨Z3394,Z6667,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z556 79),(R Z4468 u126 126),Z7791,(R u79 Z556 79)⟩,⟨Z1470,(R Z5084 u22 22),Z1470,Z1470⟩,⟨(R u104 Z2491 104),(R Z5865 u126 126),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3620,Z6825,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),Z4682,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1772 36),Z5239,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2764,Z6151,Z2764,Z2764⟩,⟨Z3826,(R Z7049 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4122,(R (R Z7309 u24 24) u88 88),(R u36 Z159 36)⟩,⟨(R Z995 u24 24),(R Z4884 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5436 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3234 63),Z6519,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4290 u22 22),(R (R Z7544 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5004 u76 76),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2313,(R Z5706 u126 126),Z2313,Z2313⟩,⟨Z3455,Z6720,Z3455,Z3455⟩⟩,⟨⟨Z618,(R Z4512 u126 126),Z618,Z618⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨(R u113 Z2539 113),Z5987,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3665,Z6859,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z751 79),(R Z4733 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),Z5263,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),(R Z6211 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3879,Z7131,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4763,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),(R Z5316 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 Z2897 104),(R (R Z6359 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,Z7395,(R u65 Z227 65)⟩,⟨Z1059,(R Z4918 u76 76),Z1059,Z1059⟩,⟨Z2143,(R Z5487 u126 126),Z2143,Z2143⟩,⟨(R u127 Z3263 127),Z6580,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4344 u106 106),Z7655,(R u65 Z437 65)⟩,⟨Z1382,(R Z5044 u76 76),Z1382,Z1382⟩,⟨Z2354,(R Z5817 u106 106),Z2354,Z2354⟩,⟨Z3519,(R Z6760 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z689,(R Z4551 u126 126),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z6046 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3724,(R (R Z6932 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R Z7234 u82 82),(R u65 Z62 65)⟩,⟨Z922,(R Z4786 u22 22),Z922,Z922⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5360 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u124 (R u122 Z3101 122) 124),(R (R Z6395 u24 24) u88 88),(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4224,(R (R Z7501 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z1127 u82 82),(R (R Z4941 u22 22) u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2214,(R Z5607 u126 126),Z2214,Z2214⟩,⟨Z3321,Z6619,Z3321,Z3321⟩⟩,⟨⟨(R u90 Z491 90),Z4438,Z7757,(R u90 Z491 90)⟩,⟨Z1425,Z5068,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5843 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R (R Z6796 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z716,(R Z4652 u106 106),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5205 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3763,Z7006,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4080 u76 76),(R Z7283 u82 82),(R u65 Z126 65)⟩,⟨Z970,(R Z4812 u126 126),Z970,Z970⟩,⟨(R u104 Z2010 104),(R (R Z5400 u22 22) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3164 127),Z6459,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4262 u22 22),(R (R Z7525 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1181,(R Z4979 u76 76),Z1181,Z1181⟩,⟨(R u36 Z2247 36),Z5659,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3412,Z6679,Z3412,Z3412⟩⟩,⟨⟨Z569,Z4484,Z7809,Z569⟩,⟨Z1482,Z5090,Z1482,Z1482⟩,⟨Z2503,Z5942,Z2503,Z2503⟩,⟨Z3639,Z6830,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z737 15),Z4694,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z5244,Z1809,Z1809⟩,⟨Z2783,Z6160,Z2783,Z2783⟩,⟨Z3831,(R (R Z7084 u24 24) u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z173,(R Z4128 u22 22),(R (R Z7316 u24 24) u88 88),Z173⟩,⟨Z1016,(R Z4893 u126 126),Z1016,Z1016⟩,⟨Z2089,Z5443,Z2089,Z2089⟩,⟨(R u63 Z3241 63),Z6540,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4300 u22 22),(R (R Z7555 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5008 u76 76),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2326,Z5728,Z2326,Z2326⟩,⟨Z3462,Z6729,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z631 15),Z4524,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1528,Z5135,Z1528,Z1528⟩,⟨(R u49 Z2545 49),Z5995,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3680,Z6874,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1838 36),(R Z5285 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2847 127),(R Z6222 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3884,Z7140,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32006 ok32006)
