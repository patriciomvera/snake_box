import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 1098986069003108388) (lf 90117)) (node (lf 1368103) (lf 1080943082922508304) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 129749620613168) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368171745412) (lf 3195211) (lf 990899676335603760) (lf 92368171745412)) (node (lf 1053944578863022218) (lf 1080949679992307736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361361107) (lf 8855446078252865290324) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695729) (lf 1099008066416705644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570453523) (lf 119857706909763) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 1117012562409111576) (lf 12416606357) (lf 12416606357)) (node (lf 5839167513) (lf 860285394758287372) (lf 5839167513) (lf 5839167513)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164982626875768844) (lf 981880387217866798) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1532061) (lf 8264979106917989695528) (lf 1532061) (lf 1532061)) (node (lf 778319) (lf 111063492804644) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 81367081975828) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3227941) (lf 6789167522324991524902) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8855193839290336739344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1941707) (lf 8265105217603160948794) (lf 1941707) (lf 1941707)) (node (lf 1117024664621465828) (lf 891817741928415288) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1946296333) (lf 3244381) (lf 1062977062656868400) (lf 1946296333)) (node (lf 1433647) (lf 864786790262095896) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 9298276025712291807322) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 6789068426640514777096) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 1008913528579162128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 8855193845887406506012) (lf 65424633159703) (lf 65424633159703)) (node (lf 991257) (lf 1062926485121916940) (lf 991257) (lf 991257)) (node (lf 1153058410315284712) (lf 6272640659568023879692) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778267) (lf 1116994973108994106) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 860280998456541222) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 945837291111579668) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 801734195516145706) (lf 4630814725)) (node (lf 26940786647049) (lf 7822284257551779889168) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1099000917779185732) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 3260781) (lf 8117513257211776352326) (lf 3154239495)) (node (lf 3288719377) (lf 1116992771199516696) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 105012487651336) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 8560036922513145774088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 136350381572120) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 7896134290838605381660) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 828739301008605196) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 981901277938794580) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 860288695306485802) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 828753594659684388) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8707755008982864412714) (lf 11208351879)) (node (lf 127554691580040) (lf 8855446040869469945872) (lf 127554691580040) (lf 127554691580040)) (node (lf 1843345) (lf 8265105228598277226574) (lf 1843345) (lf 1843345)) (node (lf 1135039063399416036) (lf 990907379560972370) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 62125695639569) (lf 1008919572671741976) (lf 62125695639569) (lf 62125695639569)) (node (lf 7986667603) (lf 1044957718224109576) (lf 7986667603) (lf 7986667603)) (node (lf 16712114389) (lf 1062924286098276360) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361555) (lf 1134996726765027356) (lf 10537361555) (lf 10537361555)) (node (lf 16711688377) (lf 9298239962830412316700) (lf 16711688377) (lf 16711688377)) (node (lf 16980353243) (lf 91265840758820) (lf 16980353243) (lf 16980353243)) (node (lf 16980599021) (lf 8560172032700990390284) (lf 16980599021) (lf 16980599021))) (node (node (lf 12953329821) (lf 1080987063388209219) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 8855392014166615818286) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241477) (lf 107764957872176) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 115454224236580) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1062960569982205988) (lf 155659)) (node (lf 56628540153895) (lf 7822122127965194256400) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 8855392018564662329398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121098345) (lf 134155384815664) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3342667) (lf 990900775847247920) (lf 5033271307)) (node (lf 7315267627) (lf 819747494782369816) (lf 7315267627) (lf 7315267627)) (node (lf 8929206034056162730178) (lf 9298239993616737894484) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242032) (lf 6272523563778688778248) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 1135030259721961496) (lf 16443138197) (lf 16443138197)) (node (lf 991319) (lf 882782499154460684) (lf 991319) (lf 991319)) (node (lf 70926621122617) (lf 747674506507878412) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 88521223348365) (lf 1116988376039227438) (lf 88521223348365) (lf 88521223348365)) (node (lf 2072769) (lf 7896071247040891846696) (lf 2072769) (lf 2072769)) (node (lf 1827023) (lf 115455096930340) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 990873288056274964) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3162407) (lf 891803990382477350) (lf 1597587)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 15906463885) (lf 9150593969139103825978) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465768) (lf 1004411581708681284) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940491) (lf 3408225) (lf 8707755016679445807160) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 1008901980485435416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820741) (lf 9298276037806919712880) (lf 6241820741) (lf 6241820741)) (node (lf 16577896691) (lf 765686706262540296) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 92369915805720) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8264925057125391384604) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 105013292859412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 8560036924712169029644) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86441664369572614215221262) (lf 963875884313002048) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568816) (lf 8265105207707556298792) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925349) (lf 882796792805621798) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1098959680723877908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 909820588183650346) (lf 10000375941)) (node (lf 57727112224777) (lf 9298023783451228373008) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 8855401031261475225664) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023324234301610) (lf 1004418178912763974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 3457393) (lf 9003002015344788996178) (lf 9731956871)) (node (lf 62125695688745) (lf 1008908577555300376) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206597) (lf 882810539452432392) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250566740) (lf 7231889363602151653384) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 138546787147800) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 8265096193911231774748) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 945860935041040404) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 945832893065068556) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 1117009268907638868) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 891817740988891178) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 93461709930532) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 945853783786012720) (lf 13356032135)) (node (lf 1400875) (lf 9298239956233342550032) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 1044957723190165586) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035244966473436856328) (lf 3506557) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 63225878470707) (lf 981901273039798296) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 1099000913752653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 8560117987306438590472) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 878307491728326696) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 7822203205952626606120) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 12818186276) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050845) (lf 8560181039900245147660) (lf 17249050845) (lf 17249050845))) (node (node (lf 15101075617) (lf 1135030259721961539) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 8855446057362144362542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008067021611204) (lf 108858027065392) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195149) (lf 134148203610148) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1044956066809085988) (lf 1138821)) (node (lf 100617059377319) (lf 6420223621556246741008) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772278987) (lf 8855446061760190873654) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 891817741525762098) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3162451) (lf 1044946171204288560) (lf 10403029131)) (node (lf 3288637453) (lf 954855485616750616) (lf 3288637453) (lf 3288637453)) (node (lf 8929206034056095482002) (lf 8855446079352376918102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 7305541231908302716936) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 14161240211) (lf 14161240211)) (node (lf 134152768077972) (lf 6420223628153316507676) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120967253) (lf 909804096918732812) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 882782497342259212) (lf 8121032761) (lf 8121032761))) (node (node (lf 14832345237) (lf 927841589735833654) (lf 14832345237) (lf 14832345237)) (node (lf 532543) (lf 9150449844055423057960) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 122610311200804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 6789149498030877360148) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3424553) (lf 8560118003799113007142) (lf 1409359877)) (node (lf 57727112241189) (lf 9150368766067990708240) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941725) (lf 7822347334334842257472) (lf 1941725) (lf 1941725)) (node (lf 7315742763) (lf 1004418178778546244) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3539297) (lf 9003074058645175894072) (lf 10537279629)) (node (lf 131403384971407) (lf 837769590141796376) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 1004379691844468744) (lf 5704818709) (lf 5704818709)) (node (lf 16577880275) (lf 891787497707962376) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 113260637044760) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7822239228152575868956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 105013292957716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 6567806579146423091212) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564833) (lf 1080971125838446656) (lf 1564833) (lf 1564833)) (node (lf 12953526433) (lf 8265123222106065813544) (lf 12953526433) (lf 12953526433)) (node (lf 1925351) (lf 1062940778773078054) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 8707745989688981749780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1062942977795948586) (lf 1105927)) (node (lf 57728185999369) (lf 8265069165716397735952) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 9150593972437638709312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 1062972120894373958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 4362477609) (lf 954868679756480536) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653364932) (lf 1004411577682149384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 8707628889501600137224) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825475609) (lf 864780749122306076) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 8265105201110486532124) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839492374438441811996) (lf 990873288258060308) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 1098955282677366796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 1117010366271782998) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 9150422825756193669166) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 990885382885965866) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1044928579017981988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751602697) (lf 3178821) (lf 891813885987192880) (lf 2751602697)) (node (lf 7181131819) (lf 819740897712504856) (lf 7181131819) (lf 7181131819)) (node (lf 102158438020456222141603906) (lf 9298239990318203011150) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388627) (lf 1135023662652096536) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 122604942032908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 8707754990291166740488) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 1134999476013858856) (lf 14698373275) (lf 14698373275)) (node (lf 12550824107) (lf 9297942731852075089960) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218653) (lf 122607492284452) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 8707809035685718540300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 756683904919994384) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 9298276001523035996206) (lf 4765294601) (lf 4765294601)) (node (lf 6912794663) (lf 122609640030256) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 1044936275599491108) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1099005860212703268) (lf 1138823)) (node (lf 127005875314855) (lf 7822176171160722800656) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 8265006138411358617658) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 1044957721042681906) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3440987) (lf 1098993765584617520) (lf 13624500363)) (node (lf 1351139265060618276) (lf 1116985074618007576) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 7852433491) (lf 9298276023513268551766) (lf 7852433491) (lf 7852433491)) (node (lf 17248952553) (lf 9002641686692668473352) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182728842672787832836) (lf 954852740864573456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 7822176177757792567324) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868889) (lf 1004423672578670604) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 990868890009763852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270351) (lf 927843788759089210) (lf 270351) (lf 270351)) (node (lf 1581247) (lf 8265069178910537269288) (lf 1581247) (lf 1581247)) (node (lf 827459) (lf 129749620613156) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 8560054943508725055508) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 8707755006783841157158) (lf 2483134469)) (node (lf 31338833174537) (lf 8855256889685120040976) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 9150512907644345892928) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 1062957277017636932) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3309923) (lf 9002956971651933814852) (lf 3154255887)) (node (lf 1071961176664227982) (lf 963870381587218456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 105012487553032) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 117660831105048) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8265006121918684200988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 860288693830090772) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 8560054939110678544396) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 93464864096298) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 9002956945263654748180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 7305793452179133595690) (lf 9597689991)) (node (lf 128104447402121) (lf 9298113855443775946768) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079631) (lf 8043735292514105196622) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091621) (lf 1044946171204460618) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834161) (lf 1080969471201902616) (lf 7583834161) (lf 7583834161)) (node (lf 9003002017000365523092) (lf 945830694914506760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 891787497708060680) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 981874339434151964) (lf 1946378251) (lf 1946378251)) (node (lf 106115288719529) (lf 8855446047466539712540) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 1062972117538930708) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020088513050675347548) (lf 8560117989505461846028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 4362346513) (lf 4362346513)) (node (lf 5839118407) (lf 9150449847353957941294) (lf 5839118407) (lf 5839118407)) (node (lf 7852564517) (lf 1099000916034355242) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 101158828245028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 1062950674377408560) (lf 92918464454789)) (node (lf 129205167022219) (lf 954848888546885656) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222074355730) (lf 9150548947436481200212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 1062977062656868447) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 89619861889040) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 1117010363385823256) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 765688908842614796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 9003056017858387312648) (lf 16577880247) (lf 16577880247))) (node (node (lf 10477894764999764770828) (lf 878307492130979886) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227823600260169882) (lf 8855256902879259574312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 122608700391460) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 9003001976861882023948) (lf 1007735) (lf 1007735))) (node (node (lf 1466531) (lf 864770297587499024) (lf 1466531) (lf 1466531)) (node (lf 860229) (lf 7600923349557583544374) (lf 860229) (lf 860229)) (node (lf 15638257831) (lf 127550328660016) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 945863679390810148) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 945864778902454308) (lf 155653)) (node (lf 30239724216359) (lf 1116971880478343184) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 8265069186607118663734) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 129757338239024) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532038) (lf 3244363) (lf 1044942872669356080) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 1116978477548142616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410819158163) (lf 9150593983432754987092) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242088) (lf 5460866824533992112136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 138549404860483) (lf 10134659219) (lf 10134659219)) (node (lf 16443187379) (lf 1135026961187029016) (lf 16443187379) (lf 16443187379)) (node (lf 794711) (lf 1004400582834143244) (lf 794711) (lf 794711)) (node (lf 2039929) (lf 8117234002149041668108) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1008901984982138926) (lf 86322065875085) (lf 86322065875085)) (node (lf 2072763) (lf 8855274917277769089064) (lf 2072763) (lf 2072763)) (node (lf 1843423) (lf 111057050353700) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 828743699055018004) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8707628905994274553894) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9150341744470226436112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663117) (lf 8265123232001670463546) (lf 1663117) (lf 1663117)) (node (lf 9150666052579048063144) (lf 1044940129259290680) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946263557) (lf 3277149) (lf 1099005860212703280) (lf 1946263557)) (node (lf 26941189349415) (lf 927837185984806936) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 9150666047623862812768) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 7231790284410349322248) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 1080953530431176720) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 9150341751067296202780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1062972117002059788) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 747674507178983436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 188431) (lf 1135009371618508858) (lf 188431) (lf 188431)) (node (lf 35737953509409) (lf 8855392010868080934952) (lf 35737953509409) (lf 35737953509409)) (node (lf 942115) (lf 765703202493775910) (lf 942115) (lf 942115)) (node (lf 2105473) (lf 990873288056373268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 828755793683021866) (lf 9463472261)) (node (lf 57727649128485) (lf 8265006115321614434320) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879339946054) (lf 9150539929242110165056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3285391) (lf 8707809067571555745862) (lf 5301723143)) (node (lf 7583703087) (lf 1135007169977434136) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 74773166424072) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681428) (lf 8707610875103090622472) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905047) (lf 136352529055768) (lf 14429905047) (lf 14429905047)) (node (lf 31339772715033) (lf 8265069172313467502620) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 891794096455729172) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 882782497342357516) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 1008922875703066708) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 7084369475098456277038) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 828755796300333098) (lf 1597603) (lf 1597603)) (node (lf 17249018081) (lf 990883183660941348) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8707908131370195288106) (lf 13355835527)) (node (lf 1044936279962468488) (lf 9150593946049359642640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1974417) (lf 8855401038958056620110) (lf 1974417) (lf 1974417)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999))) (node (node (lf 10035244958226898321416) (lf 3391869) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 1117005965339246616) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151127) (lf 1062924286098661384) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461525) (lf 1098953083654111240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361547) (lf 783718705078321192) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 9298275991627431346204) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 122606686879780) (lf 14832853149) (lf 14832853149)) (node (lf 16980599005) (lf 8707745985290935238668) (lf 16980599005) (lf 16980599005))) (node (node (lf 15100813469) (lf 1117015863829921888) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 9150539919346505515054) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443613413) (lf 107758515421232) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 120952453464100) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 990907372917112868) (lf 286739)) (node (lf 88859811120685952419553314) (lf 8264843985735028801552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175328519691862294538) (lf 9150539923744552026166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642281) (lf 860288695843356722) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3359055) (lf 1044943972181000240) (lf 2885804043)) (node (lf 2885984269) (lf 837761893560287256) (lf 2885984269) (lf 2885984269)) (node (lf 8043744303020015894674) (lf 8265123247394833252438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323209264) (lf 630578717843881992) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 12013723795) (lf 12013723795)) (node (lf 1515669) (lf 1117024657037197336) (lf 1515669) (lf 1515669)) (node (lf 712729) (lf 1004410478438940684) (lf 712729) (lf 712729)) (node (lf 8121131113) (lf 765688905285795852) (lf 8121131113) (lf 8121131113))) (node (node (lf 10805813397) (lf 1135002774548742190) (lf 10805813397) (lf 10805813397)) (node (lf 16980123805) (lf 8043645199630836695080) (lf 16980123805) (lf 16980123805)) (node (lf 1843297) (lf 122609640030244) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1062930883167944724) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 990883183661023270) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 7822203192758487072784) (lf 26940786663461) (lf 26940786663461)) (node (lf 1810629) (lf 9298167921729048674362) (lf 1810629) (lf 1810629)) (node (lf 1117024664621449384) (lf 909834883244310596) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10537246859) (lf 3473761) (lf 8707773031077955321912) (lf 10537246859)) (node (lf 91277957943850287122137102) (lf 1080959575597105176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852499029) (lf 127558314950719) (lf 7852499029) (lf 7852499029)) (node (lf 16846332147) (lf 74770012209160) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 95668450738200) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 8855220867485170778140) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 81370236092436) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 8707610877302113878028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319067) (lf 981890282822516800) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 8855401018067335692328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1004410480183771174) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 8707691946493453205524) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 945849385739485226) (lf 13221601413)) (node (lf 31339370061833) (lf 7822347307946563190800) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 990900782491205702) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 3482023) (lf 8707908158857985982556) (lf 11745239183)) (node (lf 35737416622097) (lf 1080966172666970136) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330671253) (lf 882780300131205128) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 7305676339897124077576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677893641) (lf 756694358065217564) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023593) (lf 8855392004271011168284) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 945837291984273428) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 990868890009862156) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 1008923975214694486) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 9150404811357684154414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 828755793682972708) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3506497) (lf 1044932977064558640) (lf 1122313)) (node (lf 3959808043) (lf 9298275985030361579536) (lf 3959808043) (lf 3959808043)) (node (lf 50033618231379) (lf 8855446074954330406990) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 1062964968028889170) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3539325) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 1008922871206674456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 860268902083624972) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 8707691939896383438856) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698111123) (lf 1008898686447255592) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 8264925063722461151272) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890928797) (lf 6375735332) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549869) (lf 8707754992490189996044) (lf 16980549869) (lf 16980549869))) (node (node (lf 1008911880453062800) (lf 1135039058432458864) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 9150593962542034059310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 122608834625584) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 990889780730806308) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1062970465587003428) (lf 1204357)) (node (lf 96218610196615) (lf 6715371526736136437776) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 9150593966940080570422) (lf 15772377291) (lf 15772377291)) (node (lf 136905372803303) (lf 1004411580500721714) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3227987) (lf 1062960569982206000) (lf 11476770955)) (node (lf 7315267621) (lf 963862685005709336) (lf 7315267621) (lf 7315267621)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 8117197971152999383048) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 6862945485923151052828) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 945860934504169484) (lf 6510256153) (lf 6510256153)) (node (lf 136905775554793) (lf 891789696731217932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832345229) (lf 1008906383028650038) (lf 14832345229) (lf 14832345229)) (node (lf 516155) (lf 9298023796645367906344) (lf 516155) (lf 516155)) (node (lf 843877) (lf 127556167467044) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 765693303735009300) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 8707691956389057855526) (lf 2483101701)) (node (lf 31339370061863) (lf 7084369458605781860368) (lf 31339370061863) (lf 31339370061863)) (node (lf 1810573) (lf 7896134310629814681664) (lf 1810573) (lf 1810573)) (node (lf 7449960523) (lf 990899676537126980) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246853) (lf 3162467) (lf 8707755023276515573828) (lf 10537246853)) (node (lf 855780147877691534) (lf 864791188308672536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433429) (lf 860268901815189512) (lf 7852433429) (lf 7852433429)) (node (lf 16577880243) (lf 990866690986508296) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 116559171977240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 9150404801462079504412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 81370236190740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 6789167508031340363788) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 1116998271643877440) (lf 1826977) (lf 1826977)) (node (lf 17248559289) (lf 8855419032465845207080) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 1062972118746890278) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 9002893894868871446548) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3326265) (lf 1098971775351783466) (lf 2617319431)) (node (lf 89464347826477860678565896) (lf 8265096187314162008080) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1843407) (lf 9298167925027583557696) (lf 1843407) (lf 1843407)) (node (lf 139104396091627) (lf 1098987173548294214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 3288670225) (lf 963875879145439256) (lf 3288670225) (lf 3288670225)) (node (lf 990909030104334484) (lf 909801897895477256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549875) (lf 801715503818473480) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825410057) (lf 927831143905607708) (lf 3825410057) (lf 3825410057)) (node (lf 12953526455) (lf 8265123215508996046876) (lf 12953526455) (lf 12953526455)) (node (lf 123709890978005) (lf 1044916484390510612) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227619436) (lf 8707664920497642422284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 2214797329) (lf 1117010368419266646) (lf 2214797329) (lf 2214797329)) (node (lf 125908377182341) (lf 7822284274044454305838) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 1044940128319766570) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 1062942977795899428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751668233) (lf 3227973) (lf 945857082320945200) (lf 2751668233)) (node (lf 102816082649227) (lf 837755296490422296) (lf 102816082649227) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 8043744303011894837332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 1044957723861254236) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3473791) (lf 9731940489) (lf 9731940489)) (node (lf 16308953267) (lf 981902372551442456) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 860278797688422412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 8560280116893024223240) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 819750800632234030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550824091) (lf 7084369471799921393704) (lf 12550824091) (lf 12550824091)) (node (lf 16980353237) (lf 105015708942372) (lf 16980353237) (lf 16980353237)) (node (lf 1056891) (lf 9002956940865608237068) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 783705503086870544) (lf 417827) (lf 417827)) (node (lf 860231) (lf 7084387493895012302902) (lf 860231) (lf 860231)) (node (lf 16040927463) (lf 120959097602096) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1062950674377408548) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1099008059235991588) (lf 1204359)) (node (lf 100617059360903) (lf 7895963147455695224848) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388457) (lf 1062972119552196658) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1044956066809086000) (lf 7453250302387237781643)) (node (lf 1351139265060618252) (lf 1134999473395925016) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 5704933397) (lf 8855446081551400173658) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011731837160) (lf 666607514057605128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83418980732527781374738436) (lf 963859940119330832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 7895963154052764991516) (lf 30239992635415) (lf 30239992635415)) (node (lf 991329) (lf 1044912086343999500) (lf 991329) (lf 991329)) (node (lf 141303956283577) (lf 1044912086343516172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 778273) (lf 963872585778118714) (lf 778273) (lf 778273)) (node (lf 1564859) (lf 8855364989270316662824) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 129757338239012) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 8560280133385698639910) (lf 4630618117)) (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 7896161332227578953792) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 1062957271447494724) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3342691) (lf 9003002007648207601732) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 981884780365135896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 74773166325768) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 747672308155727880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 123156241842200) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 8855301932278463594524) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 882810540257738772) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 8707628891700623392780) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 122606955397162) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 9003001981259928535060) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 8560172049193664806954) (lf 10134560903)) (node (lf 128105521160329) (lf 8265105194513416765456) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101190289) (lf 8265096221399022469198) (lf 15101190289) (lf 15101190289)) (node (lf 16175177957) (lf 1044957722653294666) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1116998268757737496) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653250196) (lf 1004418174752014344) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980582645) (lf 909801896485978120) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 1008895937198424092) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 9150593952646429409308) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 1098983322371915796) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025498824900700) (lf 8707691942095406694412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6509830161) (lf 1135026963804553306) (lf 6509830161) (lf 6509830161)) (node (lf 6912860231) (lf 7822347324439237607470) (lf 6912860231) (lf 6912860231)) (node (lf 6778560549) (lf 105015306240048) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 107756703318052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 756683911430455428) (lf 3162439) (lf 1098979471933243440) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 963856087935844376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953392339) (lf 9298122900026426048596) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040714415) (lf 1062977070374420584) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 89620667195420) (lf 1204243) (lf 1204243)) (node (lf 133602945163411) (lf 1135024762163740696) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510272597) (lf 105012756086796) (lf 6510272597) (lf 6510272597)) (node (lf 16577781975) (lf 666609713080860684) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164982626875818004) (lf 927837191689322542) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581243) (lf 9150404808059149271080) (lf 1581243) (lf 1581243)) (node (lf 794719) (lf 108864469516324) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 8707908114877520871436) (lf 1007727) (lf 1007727))) (node (node (lf 2751766533) (lf 954842291477086224) (lf 2751766533) (lf 2751766533)) (node (lf 565257) (lf 7822284278442500816950) (lf 565257) (lf 565257)) (node (lf 16040911047) (lf 127556167467056) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 990899676335603748) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 1044943972181000228) (lf 286725)) (node (lf 56628003282983) (lf 1134986279256260624) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328519692063694914) (lf 9150512902146787754038) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076870068535266164902) (lf 134153237332016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92368641532036) (lf 3260747) (lf 1062957271447273520) (lf 92368641532036)) (node (lf 3288686629) (lf 1134992876326060056) (lf 3288686629) (lf 3288686629)) (node (lf 133605361377491) (lf 9298167936022699835476) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184944) (lf 630578717038575624) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403094675) (lf 89619861536784) (lf 10403094675) (lf 10403094675)) (node (lf 1466517) (lf 1080987063388209176) (lf 1466517) (lf 1466517)) (node (lf 8120967255) (lf 860288693293219852) (lf 8120967255) (lf 8120967255)) (node (lf 66528440393785) (lf 8559955859918876213260) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361557) (lf 1008913530592428078) (lf 10537361557) (lf 10537361557)) (node (lf 16980074653) (lf 7600923341861002149928) (lf 16980074653) (lf 16980074653)) (node (lf 1827035) (lf 122609103093796) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 882786895388770324) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3309861) (lf 801731996492890150) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9297915697060171284496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832722117) (lf 8855419042361449857082) (lf 14832722117) (lf 14832722117)) (node (lf 1080992019110461608) (lf 1044957721445335096) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 1099008059235991600) (lf 9887580933094851559428)) (node (lf 91276186993368266130636814) (lf 954858784151683096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 46734814781461) (lf 9298240000213807661152) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312403) (lf 1116982327450206224) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 9297915703657241051164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 1098983321835044876) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 6789149493632830849036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 516111) (lf 927847087293972544) (lf 516111) (lf 516111)) (node (lf 70922862534689) (lf 9150539916047970631720) (lf 70922862534689) (lf 70922862534689)) (node (lf 106994141370981130044981282) (lf 105014500917286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1044916484390125588) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 882798990016774186) (lf 10000343173)) (node (lf 31338833158153) (lf 8855301925681393827856) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339945998) (lf 9298113881832055013440) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3375473) (lf 8707908146763358076998) (lf 5301985295)) (node (lf 35737416622121) (lf 864793387331960856) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 860285394489851912) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724918087124272316500) (lf 765686706665242632) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 963870385950048390) (lf 138546786885656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136297) (lf 7896161312436369653788) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 1004411578487455764) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 891789696731316236) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 1008922877850550356) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 882810541734133802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 1044926379994693668) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 828760191729549360) (lf 11208417415)) (node (lf 1044936279962468488) (lf 9298167898639304491024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16175079569) (lf 9150548944137946316878) (lf 16175079569) (lf 16175079569)) (node (lf 7584211023) (lf 1044950575089516626) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035244966473436872716) (lf 3416479) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1466419) (lf 1135020364117164056) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 1062972116733624328) (lf 7986667591) (lf 7986667591)) (node (lf 16980549861) (lf 7231952413996934955016) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550643867) (lf 837761900606865448) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184553) (lf 7084333443002902364200) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053766813) (lf 105014769303588) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 9002893890470824935436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329809) (lf 1117015865977405536) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 9298113871936450363438) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676933) (lf 122608700391472) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 127550328537124) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 1062964968028782628) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8855139796094808195088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 9298113876334496874550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 882810542271004722) (lf 7584161833) (lf 7584161833))) (node (node (lf 5033517067) (lf 3457359) (lf 1062958370958917680) (lf 5033517067)) (node (lf 7315218469) (lf 864783491727163416) (lf 7315218469) (lf 7315218469)) (node (lf 8929188018558074372242) (lf 9150566962934502342742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132188991536) (lf 6789032397843495747592) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 14161207443) (lf 14161207443)) (node (lf 2007225) (lf 1135039055815114776) (lf 2007225) (lf 2007225)) (node (lf 8120885273) (lf 891817738975625228) (lf 8120885273) (lf 8120885273)) (node (lf 66528306077753) (lf 76969035464716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805813389) (lf 837769597188259894) (lf 10805813389) (lf 10805813389)) (node (lf 2072733) (lf 8265006128515753967656) (lf 2072733) (lf 2072733)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1098959680723779604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1044926379994775590) (lf 1089541)) (node (lf 31338833174565) (lf 8264925050528321617936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941701) (lf 9150666026733141884986) (lf 1941701) (lf 1941701)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3490145) (lf 8707854095871248138296) (lf 86321394720901)) (node (lf 96218744414351) (lf 1116988373152940056) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 860264503768612872) (lf 6241820693) (lf 6241820693)) (node (lf 16443662547) (lf 828737101985251336) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 102265520603160) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 9150368772665060474908) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 122605478903828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 9002758782482003574796) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 1008911880586788928) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705503264) (lf 9150548923247225389096) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876163) (lf 1044957720237375526) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 7748515297854340235284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 990885382684278826) (lf 13221666949)) (node (lf 57728186064937) (lf 7896134284241535614992) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165199) (lf 8265123235300205346880) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 1044957722384859206) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446959) (lf 1116994970222805016) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206549) (lf 1004410478170505224) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320661) (lf 8117333079141820743688) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825410069) (lf 783715955829489692) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023577) (lf 9150539909450900865052) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 1004418175557320724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298289549712696230074) (lf 1044912086343614476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 15369674949) (lf 7822257252446690033710) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 909820589593149482) (lf 7047258181) (lf 7047258181)) (node (lf 9482761497348356702400) (lf 882798990016725028) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 1062947375842476080) (lf 22541666230281)) (node (lf 7181033515) (lf 756690501989793816) (lf 7181033515) (lf 7181033515)) (node (lf 63228026216531) (lf 9150593980134220103758) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194343) (lf 1062972121699680338) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 11289920815357025861650) (lf 1080980466318344216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164759) (lf 105012755988492) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147447) (lf 9002839845076273135624) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1080956280485314600) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 8855220874082240544808) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 14965669924) (lf 16980386013) (lf 16980386013)) (node (lf 16980549853) (lf 8707773006888699510796) (lf 16980549853) (lf 16980549853))) (node (node (lf 1335331) (lf 1135043456478969976) (lf 1335331) (lf 1335331)) (node (lf 581701) (lf 9298167915131978907694) (lf 581701) (lf 581701)) (node (lf 7047274567) (lf 111057050353712) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 882806686598234148) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1098999263142838308) (lf 1335429)) (node (lf 127005338443943) (lf 6862945479326081286160) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 9298167919530025418806) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1004418177570586674) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3277139) (lf 990907372917112880) (lf 11476787339)) (node (lf 7315267597) (lf 1008898681950502936) (lf 7315267597) (lf 7315267597)) (node (lf 6241820755) (lf 9298167937122211463254) (lf 6241820755) (lf 6241820755)) (node (lf 16175177961) (lf 8559919828922833928200) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 991317) (lf 1004418175020449804) (lf 991317) (lf 991317)) (node (lf 136905775554745) (lf 909804095509135372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117288054694580748428) (lf 1135007172595253302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 7896134297435675148328) (lf 516151) (lf 516151)) (node (lf 876645) (lf 127558314950692) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 6789167512429386874900) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 9002839861568947552294) (lf 4630585349)) (node (lf 26940786663433) (lf 7822239221555506102288) (lf 26940786663433) (lf 26940786663433)) (node (lf 1941645) (lf 8043708263219759530048) (lf 1941645) (lf 1941645)) (node (lf 8255266891) (lf 1044942872669577284) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3228003) (lf 8117513256112264724548) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 927841584031383576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045637) (lf 666607518017028104) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1044909887320260616) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 116561319460888) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7822284264148849655836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 122605479002132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 7231889365801174908940) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 1135012670153392192) (lf 1269911) (lf 1269911)) (node (lf 17248559265) (lf 9298140890235679752232) (lf 17248559265) (lf 17248559265)) (node (lf 1892547) (lf 1099000915765919782) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 8117513229723985657876) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 6789203553321033809962) (lf 2617368583)) (node (lf 101716168335497) (lf 8855391997673941401616) (lf 101716168335497) (lf 101716168335497)) (node (lf 1974479) (lf 9150666030031676768320) (lf 1974479) (lf 1974479)) (node (lf 16175177963) (lf 1099000917913403462) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706439) (lf 3309941) (lf 13892706439) (lf 13892706439)) (node (lf 7583703081) (lf 981890277923356696) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653364884) (lf 1004413776705437704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 828737101985349640) (lf 16443662549) (lf 16443662549))) (node (node (lf 84626873552489231146975240) (lf 954852741669879836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 15101305051) (lf 1044957719029415956) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619420) (lf 7231952416195958210572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362346521) (lf 1135024762163740739) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 8265006131814288850990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 1062954526829281322) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1098971775351734308) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 990893079265738800) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 864776894657298456) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 8265105231896812109908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 1062970465587028060) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3506559) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 1008923970718318616) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 1004393985764278284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 8707854069482969071624) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 837765199141748782) (lf 1286173) (lf 1286173)) (node (lf 12550758555) (lf 7822239234749645635624) (lf 12550758555) (lf 12550758555)) (node (lf 14832803997) (lf 107764957872164) (lf 14832803997) (lf 14832803997)) (node (lf 1056879) (lf 8560280119092047478796) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 819734300642705424) (lf 1368227) (lf 1368227)) (node (lf 581641) (lf 7822257256844736544822) (lf 581641) (lf 581641)) (node (lf 16577798375) (lf 120952655151152) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1098979471933243428) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 765703199339659302) (lf 1335431)) (node (lf 127005875364007) (lf 8043537100045640073232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663173) (lf 8265096210403906191418) (lf 1663173) (lf 1663173)) (node (lf 136904835899561) (lf 882810542673657912) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3539291) (lf 1062970465587003440) (lf 1155085)) (node (lf 1351139264657915916) (lf 819750793317302296) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 51132995625029) (lf 9150593986731289870426) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 6272559592575707807752) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187346) (lf 981874338628845584) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 65424633258023) (lf 8043537106642709839900) (lf 65424633258023) (lf 65424633258023)) (node (lf 794649) (lf 1044957718492545036) (lf 794649) (lf 794649)) (node (lf 136905641238713) (lf 1062926485121433612) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 221207) (lf 1008908582051905594) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 9150512894450206359592) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 134153237332004) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 828743699055116308) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 8707854085975643488294) (lf 2483200005)) (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 8043735284817523802176) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 1062972120760156228) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239499) (lf 3211625) (lf 8707908145663846449220) (lf 3154239499)) (node (lf 3288719401) (lf 1008906378532012056) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785989) (lf 122604673597448) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 123158389325848) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 9150449837458353291292) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 9002776796880513089548) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 9150666016837537234984) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 860285396771553322) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 765703198936973348) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8707746001783609655338) (lf 11208302727)) (node (lf 101166412513416) (lf 9150548910053085855760) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174932113) (lf 8855392031758801862734) (lf 16174932113) (lf 16174932113)) (node (lf 16980517101) (lf 1062972121162809418) (lf 16980517101) (lf 16980517101))) (node (node (lf 26939175837705) (lf 3187075) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 1135012667535654936) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 990896930509520904) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 990866690986606600) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 9298167905236374257692) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 1099000914557960212) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 7305793435686459179020) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6510092321) (lf 1080987063388209187) (lf 6510092321) (lf 6510092321)) (node (lf 5302181895) (lf 8265069182209072152622) (lf 5302181895) (lf 5302181895)) (node (lf 15906709733) (lf 122607492284464) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 108856349163556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 3211591) (lf 891820483057057840) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 981870486713761816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092925651) (lf 8265123246295321624660) (lf 133605092925651) (lf 133605092925651)) (node (lf 8855513644349823500462) (lf 1099005865245966440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 102265520676922) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 712789) (lf 76972189679628) (lf 712789) (lf 712789)) (node (lf 16577781943) (lf 666609713886167052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875817996) (lf 954858789453594670) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953542813) (lf 7084387486198430908456) (lf 12953542813) (lf 12953542813)) (node (lf 778331) (lf 108858027065380) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 9003074034455920082956) (lf 1007711) (lf 1007711))) (node (node (lf 6778331173) (lf 963849490866044944) (lf 6778331173) (lf 6778331173)) (node (lf 7046995977) (lf 8265006136212335362102) (lf 7046995977) (lf 7046995977)) (node (lf 16040911015) (lf 127558314950704) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 1044942872669356068) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3408153) (lf 1062958370958917668) (lf 155655)) (node (lf 30239321546759) (lf 6198808649475800924176) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175256455500754599946) (lf 8265096208204882935862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 134148203995184) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3293515) (lf 1098986069003108400) (lf 1138699)) (node (lf 3288686605) (lf 783718697226534936) (lf 3288686605) (lf 3288686605)) (node (lf 133605361344659) (lf 9150666041026793046100) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577312605488510992432) (lf 6124949611188743929864) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 12013707411) (lf 12013707411)) (node (lf 2007219) (lf 1117015860944044056) (lf 2007219) (lf 2007219)) (node (lf 6510272537) (lf 882810539720867852) (lf 6510272537) (lf 6510272537)) (node (lf 66528440295481) (lf 8707529812508821061644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361549) (lf 1080959579020197934) (lf 10537361549) (lf 10537361549)) (node (lf 1581213) (lf 7822284270745919422504) (lf 1581213) (lf 1581213)) (node (lf 1827031) (lf 115461539381284) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 945837291111481364) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3326245) (lf 828753594659766310) (lf 1335443)) (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713357) (lf 8855446063959214129210) (lf 13624713357) (lf 13624713357)) (node (lf 1117020816129425576) (lf 1062954527768805432) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3375457) (lf 8707746009480191049784) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 963865983540641816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158293) (lf 9298276029010826690656) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 747672307484622856) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 1134996725959720976) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 7822203199355556839452) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1099000914021089292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 7231871351402665394188) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 778255) (lf 954868685058244672) (lf 778255) (lf 778255)) (node (lf 11806208975238511067168) (lf 9298113868637915480104) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1892581) (lf 122606686961702) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 1062930883168043028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 891806189405732906) (lf 13221568645)) (node (lf 57728185999397) (lf 9150449830861283524624) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339913230) (lf 8265105220901695832128) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 945864779774967878) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3408241) (lf 9003056051943247773766) (lf 9731956875)) (node (lf 26941189333009) (lf 954865381221548056) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319253) (lf 860288693024784392) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781798484) (lf 6789167505832317108232) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13745439023113) (lf 138549404860440) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 8043735265026314502172) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767837) (lf 909808494965243924) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 909804095509233676) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 1080980469741125716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 1062940778772611108) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 882803388063301680) (lf 13355901063)) (node (lf 127555698237576) (lf 9150666003643397701648) (lf 127555698237576) (lf 127555698237576)) (node (lf 131956429406352) (lf 8265123242996786741326) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584210991) (lf 1044950569250971730) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035244966473436872712) (lf 3473789) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 32439284424723) (lf 963886874261880856) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839052823) (lf 1098983321566609416) (lf 5839052823) (lf 5839052823)) (node (lf 16980549845) (lf 8117396129536604045320) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698127515) (lf 864783498371137576) (lf 14698127515) (lf 14698127515)) (node (lf 1116998273120780456) (lf 7600842277067709333544) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101305045) (lf 122606955348004) (lf 15101305045) (lf 15101305045)) (node (lf 17249050861) (lf 8117459182130410602508) (lf 17249050861) (lf 17249050861))) (node (node (lf 15100813457) (lf 1135030262339436640) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 8265105211006091182126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547845) (lf 108864469516336) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 129749620228132) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1098993765584617508) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9150287701274697891856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 8265105215404137693238) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 882803389875388466) (lf 8121032745) (lf 8121032745))) (node (node (lf 9597722763) (lf 3490127) (lf 1098987168514752560) (lf 9597722763)) (node (lf 7315218445) (lf 927833887449874456) (lf 7315218445) (lf 7315218445)) (node (lf 8929206032956583854226) (lf 9298140915524447191126) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 12013756563) (lf 12013756563)) (node (lf 2007189) (lf 1135043453861691416) (lf 2007189) (lf 2007189)) (node (lf 794709) (lf 1004411577950584844) (lf 794709) (lf 794709)) (node (lf 8121131065) (lf 828739301008506892) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537312397) (lf 864791194952532022) (lf 10537312397) (lf 10537312397)) (node (lf 138551351525532) (lf 8855301938875533361192) (lf 138551351525532) (lf 138551351525532)) (node (lf 15101304993) (lf 120952655151140) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 747678905225494548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3326247) (lf 1062940778772693030) (lf 872488965)) (node (lf 22542605918217) (lf 8855220860888101011472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613965) (lf 9298276008120105762874) (lf 1613965) (lf 1613965)) (node (lf 7315742795) (lf 945863680263340100) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940485) (lf 3514795) (lf 8707908139066776682552) (lf 9731940485)) (node (lf 131403384971431) (lf 1135002771930857496) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 630578720997998600) (lf 7852433477) (lf 7852433477)) (node (lf 16443662515) (lf 882780298319003656) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 105564055535640) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 7084369465202851627036) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 860280997248581652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 765688905688498188) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319055) (lf 1080969474624847936) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268019740704) (lf 9298122875837170237480) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8117450179329202356244) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 882786900221427845) (lf 3408183) (lf 1044928579018031146) (lf 882786900221427845)) (node (lf 57727649128457) (lf 8043708236831480463376) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714383) (lf 8855446067257749012544) (lf 16040714383) (lf 16040714383)) (node (lf 8389533805) (lf 1062958370959122502) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 927847081589604376) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 891817738707189768) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114419) (lf 8560054936911655288840) (lf 16712114419) (lf 16712114419))) (node (node (lf 2214797321) (lf 837759151358033948) (lf 2214797321) (lf 2214797321)) (node (lf 66524279021593) (lf 9298113862040845713436) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839366271999406669852) (lf 990896931314827284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 1062926485121531916) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 1080981569252753494) (lf 4362346525) (lf 4362346525)) (node (lf 14295801989) (lf 8264979110216524578862) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 1004413778987139114) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 891806189405683748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 882806686598234160) (lf 1677860873)) (node (lf 3959775243) (lf 783712100156669976) (lf 3959775243) (lf 3959775243)) (node (lf 50033618214931) (lf 9298167932724164952142) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194319) (lf 1098993770618060882) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 3383707) (lf 9731956873) (lf 9731956873)) (node (lf 12550856883) (lf 1117009263874179096) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 76972189581324) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 8707745983091911983112) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 1080971124227833896) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 9150368779262130241576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 105015306240036) (lf 15101304989) (lf 15101304989)) (node (lf 16980484317) (lf 8117513225325939146764) (lf 16980484317) (lf 16980484317))) (node (node (lf 303139) (lf 702640708586242064) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 9150666020136072118318) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 115461539381296) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 891813885987192868) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1062977062656868388) (lf 1597573)) (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 9150666024534118629430) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915945) (lf 1044940128856637490) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3391835) (lf 1062964968028782640) (lf 11476885643)) (node (lf 7315169293) (lf 1080956277062172696) (lf 7315169293) (lf 7315169293)) (node (lf 5704933445) (lf 9298239994716249522262) (lf 5704933445) (lf 5704933445)) (node (lf 17248952557) (lf 8707493781512778776584) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 927831143100301328) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 7600815248872875294748) (lf 31339772796951) (lf 31339772796951)) (node (lf 696345) (lf 990868890211549196) (lf 696345) (lf 696345)) (node (lf 136905775456441) (lf 945832893064970252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270363) (lf 864793393975787578) (lf 270363) (lf 270363)) (node (lf 516143) (lf 8043708250025619996712) (lf 516143) (lf 516143)) (node (lf 942181) (lf 129755190755364) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 7231889370199221420052) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 8707745999584586399782) (lf 1409392645)) (node (lf 57727649128487) (lf 8264961079325340647440) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611397) (lf 8265069192104676802624) (lf 15906611397) (lf 15906611397)) (node (lf 7181262891) (lf 1044957722250641476) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3260771) (lf 8707809066472044118084) (lf 1171471)) (node (lf 1071961176664260750) (lf 954863182198259736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 1004384089891045384) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 1062924286098178056) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 117658683621400) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8043645193033766928412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 860285395295158292) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 7305676342096147333132) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269903) (lf 963883580894396494) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 8855446054063609479208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 105014769352746) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 8707809040083765051412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 8707691958588081111082) (lf 4765048839)) (node (lf 128105521160359) (lf 9150539902853831098384) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695889) (lf 9298239982621621616704) (lf 1695889) (lf 1695889)) (node (lf 16980484331) (lf 990902975072010314) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892968591) (lf 3342709) (lf 13892968591) (lf 13892968591)) (node (lf 4362477585) (lf 1008911876090232856) (lf 4362477585) (lf 4362477585)) (node (lf 1098995421161226388) (lf 945860934235734024) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 882780298319101960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1062930883168428052) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227553884) (lf 7305739392490930634764) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6509830169) (lf 1008926174237950042) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1098983323848310826) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 97859890708516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454791) (lf 3293509) (lf 1044936275599491120) (lf 92918464454791)) (node (lf 129204361715851) (lf 927827290380009496) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 8855401042256591503444) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 1062972122370768988) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 16308986035) (lf 1080981565829988376) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 860280996711710732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237020685) (lf 864786796906020910) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856939) (lf 8264961092519480180776) (lf 16845856939) (lf 16845856939)) (node (lf 16980353181) (lf 107758515421220) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 8707854071681992327180) (lf 1056863) (lf 1056863))) (node (node (lf 1400995) (lf 837748699420622864) (lf 1400995) (lf 1400995)) (node (lf 7047012361) (lf 9150422830154240180278) (lf 7047012361) (lf 7047012361)) (node (lf 15638257863) (lf 122610311200816) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 891820483057057828) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 6567806593440074252326) (lf 1597575)) (node (lf 6715398561535624495238) (lf 8264898028930557345808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1810635) (lf 8855392020763685584954) (lf 1810635) (lf 1810635)) (node (lf 136905372803241) (lf 882806688410271800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1946263563) (lf 3178845) (lf 1098999263142838320) (lf 1946263563)) (node (lf 1351139265060569100) (lf 837765192095219736) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 64327672045651) (lf 9298167939321234718810) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 666607514862911496) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981044251920580612) (lf 1008895936393117712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633258007) (lf 8264898035527627112476) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120967193) (lf 1062926485121654796) (lf 8120967193) (lf 8120967193)) (node (lf 141303956185273) (lf 1098955282677268492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221199) (lf 1080966176089964602) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 7896161319033439420456) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 134155384815652) (lf 843811) (lf 843811)) (node (lf 1827007) (lf 882786895388868628) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 8707908129171172032550) (lf 4630683653)) (node (lf 31339370061861) (lf 9150422809263519252496) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970471896088716) (lf 8265096213702441074752) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 1098986074036666436) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3244397) (lf 9003074065242245660740) (lf 5301723147)) (node (lf 4362477615) (lf 1080963973643681816) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206611) (lf 1004393985495842824) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 8117315064743311228936) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 131952334995480) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 7822347314543632957468) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 1004410478975811604) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 801717702841729036) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 963886881576763476) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 9298239969427482083368) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 801734198536060970) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 91262686642212) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 8560181056392919564330) (lf 13355786375)) (node (lf 127555698237606) (lf 8265123208911926280208) (lf 127555698237606) (lf 127555698237606)) (node (lf 1974497) (lf 9150539936938691559502) (lf 1974497) (lf 1974497)) (node (lf 16980484325) (lf 1099000918181838922) (lf 16980484325) (lf 16980484325))) (node (node (lf 82208726765350394861289480) (lf 3219847) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446953) (lf 954876376337989656) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151175) (lf 1044940126038065160) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 1044909887320358920) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 6107389979) (lf 6107389979)) (node (lf 12953526441) (lf 9150666010240467468316) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 105014500835364) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599029) (lf 8117450174931155845132) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 8265096203806836424750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 105015708942384) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 111055640854564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 756683911430455428) (lf 3162443) (lf 945863679390810160) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 1008892084880637976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211795902611) (lf 9298140914424935563348) (lf 118211795902611) (lf 118211795902611)) (node (lf 1974385) (lf 1099005867393450088) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 105564055560256) (lf 5570207763) (lf 5570207763)) (node (lf 1515699) (lf 1080983764853276696) (lf 1515699) (lf 1515699)) (node (lf 8120885333) (lf 122604942131212) (lf 8120885333) (lf 8120885333)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164980977407000588) (lf 954858784151855150) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980123835) (lf 7822257249148155150376) (lf 16980123835) (lf 16980123835)) (node (lf 778327) (lf 122608834625572) (lf 778327) (lf 778327)) (node (lf 909407) (lf 765693303332306964) (lf 909407) (lf 909407))) (node (node (lf 10773348921001831055364) (lf 1008885487810838544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860169) (lf 8855301946572114755638) (lf 860169) (lf 860169)) (node (lf 16577781959) (lf 129755190755376) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 1062957271447273508) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ca3e7c8dd0f9d224646e88908f0323cc3c048ed91ee1e0245dc8f10f0122e647a8780916f23b43c045a5916e169245ac8b50b4922ce45985a4903722ec2d24819917216920d4c8190351205e40b81a8902b206c0d447df902a06a2006c7df00191f6e3ed800c8faf1f5c00647d58faa00323e7c7cf00190db61c9836c86df0e4c1b745278afa149a221c5810885111e2c08446880f0ef4203440b877a102a202c3bd080911de1df8476a1a312c486843d587820f52881c58522050ede0f483b6a2ff07d48bf517183ee46128abc3c7230545562f09154a29b076c8ab51378f6e44da892c6b9229944461dc9110a20b017c892452d873e441215ac39f05690aee1cf82ba88a31624228427b83ee09ea13fc1f704fd09f60fb827c8837161429643c5878a106a199c39d06650cde1ce833686730e7419c437987360de2112c1f5044908860fa8220844f07d4113428183ee0a0286dc09521b512461e3849089170f1c245421f83ea087a1f4c3c307d113e62c384f889ef161c27b44f58b0e13d2198c39d06610cd61ce833485fb07e417e428383ee0a0a1f3c3c307cd0f8e1e183e287cb0f0c1f2448f878e123a278c58709e113ce2c384f28b23160c2c845358b0a14d2298c5850a6114be2c2852e8a67161429943eb87860faa244c3c70911170e0fb9170803f170c00f510f8b0e443a88dc39d223543fe0fa90fe816f02dc04e80f891b72344362480991b620228d4c26b1f91469e0e680a121c6067c0bc42b7843e08942fe82b69063236c418485191b6214287dd0fb05d546968d086c4a34719c434d51a190ee23528cfc80311a94676030919904450fae034860307d5466e0fc87410e760bf28ccc0d3019e00aa8cbc2d305aa29128cac499096612bc7d65193873e032c8825191839e463e0ad817aa31b05bc06381c6a2f717743134ffb83a222c40bd881390de204a7fcd17b1ff23e142508ffa87ab011c1ea4b738bf2189a27fc5190a2213fc57a4ab38cda19ac2e24345868a2acc546834115112ace1a6834716e50d161a7834506962aca8c5c5f90c4546267d9849b21712dee3c2878d0ee12b065bd8ac0a30f421c7d484a5213146161e286470b8930065838bb900da298a00fc5b5003e08925bdcc0106920cfc5bd4c0197220d0c6004ac195822a6419e8adaa1a7435c869846b1925460e084848ea30345f48bfc05d044912262c28587091145f630085fd0f410bae0f982ea891b0f1c084848ca2f745ec7c3849d1f1145ee25b84a5201544c63dd9130a2f30f1c24647e7914a1f9a8bbc045010145d61e185f707cd22560fa85f9044120ee44a883aa2e702e415551718c8e026414042b9873e0ae28b7c2b522db19e433a85c4a2d72a0c0508a02876f1f2c1db4f959f3a052c76a4ec79d8e052c7ca51698f1a1e0c3945167807645962e983ca90ef229443b4803914a200a8b1c3b902ee4444895916190f220164308804a1d7180c875515f8cce0e5c16780b90551457647188e5118d0eb63d4839103ba0eb28adc6670c9e1a228acc7ab0755455e2bd87b30b1945562ee8ffea2a745043dc87a0a2a31c5c38f87a0a29f052c259811e908f237442350bf82963e7a800d0010bb2175485f50019ffe1744800514d82261242191c395064544de1c89136a29713ec2838af085f700ac09d82fb066945262c390ef005605840e3514790c64516477883a9f1f3e041178f8ea28722a4406c8e51019450639e873b0b89088e0fa8222a1d707d4875513f87321f141ad83b6a27b0e641db513b833e039289cc86b115b22bc456513783ba0eba89ac049020600aa899c39b0e9244c633587a0a25f07a41db512d8196079407c512b897603f409051298b9e07fa46fc81f0fc7237c3f1472b81e601fa393c72b0f0a1c9a893c7bb0ee144962d685a707cd448e3a884b90d8d448605a81830312071a88fc375038d22fe46c88bea23b063407880b48fb31f6446986c6a2371bfc0a1833490ff21fc46e8870a2330064008807ca22f21fc46e881ca22b0064008911381e601f2888c5d7007e12ec1e5510f8dfe050c27a510d8242442e411880191862002884c7130e321e82883c1af035a0ae43ca8336a20b19c415c51038e7e14c2880d10105260a4474b51019d0a0a5475b4085812602d2041c085001e020a87fc5f904ae0c9c0328224820b054c3878a028207041408181c6a1fb10d484250fb908e237446850f9873e0ada417c5890cf611423f0c7e1105d22f63c0868b11da225647788c490f72344429c8dd10fd1f463e8887a86a30d443f0885291271f6444a47d38fa622f243ec7d310f9212644188d9112520ae41588df1091221e46f882a85670e7c15947dd8fba221a87bcf110bc23c6a414c8dd105143d61e083d4a1e722ac3fbc8cb0fed43c60ef80ad032943be09e8141005504ee09f813b005543b605c82cb01cd43ae0348224834b06940cf873506de1d5c874c85511de2382873c3910759439603b80790055438e05080dea1c3437c797829720a1437e1498291050a3cea86ecf0d1fce0a3c7e450db83ea0ab413d501ba0363fa414a8f1ea1b30a5c1498f50a1af144c28884fb15f143560308065038d434e869851109fe322a869cc9d09f63232868c49709523ed2867d0cf21a200bc0198efaa1a3433c74d80391d05433e0188037007a3a12866c1dd0755) (ReplayFast.packedGroup 6 0x10d421790fd25373b841f8908c98030e1c600529983a64592600cb5b2532300494d5299a36631b405d8bb905a64a6487c4c01977207ec0fe80db16b60b4c04780b524e649440258b0718023a7c7628ed7022e0a341e58ee110e20dec1c4843d0852214c6148ca71dba3b6c13782710a86102a94dc0db16b62ee416991b3253643e4047927318023aaa94dcc6d01764a663318671194649641c48ca6a52f468c94ac2570c4d4a4e0b384130a65483e587853b160105862ba920f02c200aa948c7b30c9e1ccc29d8756a3af077443191d6a51f0a2c6b4528d84d647c2945c18b02054a161b7928521cd4a26135873902be475c943c36f250b215c432528381264a0631f827ea4ff199c135829b106620dc8a28869055206648ee5147a28e0aa293ec1dd23ad49ee169927981423c328f9c73922bd18ae0ad87390a7a0dbc8f9817c8c5318a42d3862aa27707343fc8811227549de05d81cd21e7489487980e4a4eb034c10d82b8a4e7010c05a527188f613d28d7d1af02f1465e33d9196a4df1914140419d833a0dba936c7330ead49ae022807ca4d30acc139813aa4cf460403e42f985f246620b0c161024e0652932c14309ed44c62a29130a4c701bc77041a584d60692930c269236547be3d491eea4bf466415c525d8f1e0ae28cbc0d70571457e135915f232e0dba92dc41502de14ca91ac6650fe61fe444588cd246949663d381cd0c9e02848b2525782d6071a927c359227a1e143c3924e91d723ac0be51f3902221728cbc857107945360ad873523e605f2898c64f05b61ea48a6919711561dec898525580920212929c8eb0ea9494602480b4a49b084415a82b30f2a4932927c211057249360de8336a49711ec88752498c0601a41f451b381ae46ca923c67b08cd1f5644187d4a48b01148c0802aa48717fc1f451e38e7e478a920c4cf21e9473e0ee91cea47f439c0be923d902221aa91dc0bb01c948e60b0816321c902b60569148a46f05840b1802aa46b111c1f9868aa467183403886870ff603a2918c6f70f4148be33484448d671acc3d0522d8cd20aa2915c05f00f948a605c866722c9489e3d590e6859702e416580e4a44b15243d4858ca447056c39a836ea44318fc13e521f8bce43d290ec7ab2437439c3ab921991a6219290bc26b06dd4856241802aa42701bc073521182ce478a907c0b3025a06528cbc7b3232e4532906c0a1241147de3da91f6a4170acc15c86750501482616d80b904d603948af9207a28a1fca902c0c5088d480e2a491d2a4031d2c29a51d383a20b6c050914d23a622ac0cf87f701c9473633291cca3ff02ec22383f70d1547f616580b923f7439c8ed80e4a3f3199c16691f7a3be47d68e18688a3e71d5c475c81311d547c60af873906dd47be8cb858ca27744ec0be51ed8bf2088a8f5d1db21cd47a60b38532a3cf199422251e580e2039a294c15d0a861ccc29451e3881e14ca8e9c1d123a546fe39a90e30cce09ac462914510aa46fc15441a58e6a1d5c0d288e1228a0aa28f0c40f0d1b05c43a5853282f7045c0bd46878d1a1dd434351df839e47763da90e6a3b71fe443551d9819643e214fd0e7053e20dc43451d78f6e439a371c65f0dc61dc28eac1771f49474e8a6914302f9474606591b4a39f1edc8739139a27216328e6c0bb0889472e464868aa393056c0be51c78cca0f6422351c58ee6439a8e1c86d119d201e4068806a38312bc83751bf833e0dba8ded18100fd46ee332868aa37316348dbc8ad119946d633890f8a36719ec87c51b18cd20aaa8d7c0e9101f1fdc40747d791861f5a46dc89111b546b63998526a35745743ab519d91a622ea8cbc75711a622a28c6c23d1fc946261cc83b6a30b02c40ca518383c244f28c0c05900b6071a8b9c7db103145be2ee8622917306a445c516581ca1a243fdc7fb119d458e00c807aa2b702ec07351599fb6175c7f4514f89463e7a898c8c90d1144be33882b49163217c458512b90aa0db2890c04922410bee1ce82fa856f07d415b50d389fe434a894c39f22dd448e0fa9180a23b07d48ce5107a32a4622876c031229d438e3d3915aa19b17448914ac1839a438a47bc2d1232d23d62c2918c91e71cf489848f1872e45ca1a2c345158123be1c8915891cb0ee48b248e3807e458a46ec1b1220d23663e3912e919707bc89448af80864472452c03f22551cae021872a875f0e441d742a9872e0aa2206c3bd0819226e0ec90ec8b1b15ec2c64325872a0c92107c1f1041d082e0f8820a841b07c410642ab872e0aaa152c397054910261de8408854f0e5c15341ff83de07fa176c1f305d921be1c890cc87570e441d543a987220ea21d3c391074d0f2e1dc83ca88eb0efc23a43df87760f7a238c3bf08e111e61df847888e70efc23945298afa14a2222c58108892056437881490db21bc436485f90de217a422c86f108920e643788388ff721bc3fd41a9915e06a2408c8af1021223e457888e90c322bc44d47f9915e1fe2006c8610019209e43088268fe321843f8484d90c221323edc8a50fb51fbe45287ee9193232c464488d91962232420c8cb108120de465883691a72394471489791ca225a42bc8e510ad20d64728834916f23bc45b47df91de1f7a445c8ef1115215647788549187230c46948a39186228a450c8d91141220e46c88828fd723643f548b391ba)) (q (ReplayFast.packedGroup 6 0x2ddc93a92b2a5b30d3c96b52c38e0e079496f83891511467630592e0951311848ce8ca690671c1c0f292df21fa032c295809325a2308c1c4839910662a6c58483b706f60d4c97148338e0e09a4295809d07322a2496c8353076e0e1c1bd82d5053629fc56492c310654b669748a8895170dec1404a898f4e1c1c0f280cb0a56024c96882af184609a496f839915322a541db838706f60d4c53685c3151643ac544845107261cd491186ed151e2c5e42b858125cd1c1e0f292df21fa14ac611809d0712147496c81d10e0e2a6c54b87a90a92193c8a6837b15151c1e0f280cb0a56024c9688c230e0e0d4c96f851d21fa0e249758b170c520dec8758093050216c48bf842f0c9e2c3c30582d51dbe4bc684583f121052c5e0f292df21fa14741c48b0d25b209a41bd8b16a5d74b640e881e525be147487e852b013a0e249758b0b161a1ebc2a4914d06f62b2a977cb0f229a2b32976d17f23164b82975c70706a64ba60f292df21fa032c295809325a2308c1bd92e3850216c42d4863f22fe462c30692e0a5b3079496f851d21fa032c295809325a2308c1c492d9070e0dec5418a8515020a04305864f0b5218fc16a918b21414b868508ef70482405a96cc51d0a56308c0588a6c8e0f079496f851d21fa308c1c4870725b22a6c3278a96a5b715245d352d98e0e14ac0fb80931846079406592d1227a1e141bd82810b6216ec97292df21fa16a48c583870a3a09a41c492d725b2193c58b8a80a5b32c3c586860b05aa3b7c948c2451fc92c5e0e892250c9e229c9618aca8e0f14ac0fb80931846079406592d1227a1e141bd82810b6216ec97292df21fa16a48c5863f0e0e4b6496b47078e0e07440f2837b227a1e8c28e8c230a5602741c48a9b15162c4e2a4914c8e0f14ac0498c2303ca032c968913d06f60a042d892df21fa16a48c5863f0b860e1c3c187a30af609a41c492db25c24b645928b1316420e4c39a9291118e115c9718b170e0e4b9e33288baa5cb010c02e92d322fd4b8e0f2838718464b7c87e8b21227a1e8c22b86830cca2c5a948c73510ae234c1b787572522055c29b853316394b8685790791fe6090c3048b20a5b72c8c96c92daa5bf0d8496ec7c522794b6e5af8b2305aa41e47f390a106a609248bf8ee0a5b34b64126823f202d4b667f3824721414b5e96b92d91fe2090483b52d9849e09247ec52d79daa3ba41218eaca1fb14ac04990fca5a704ec01582f106694b461bd920aa26b024c0fb9134a56b3bac0a58faaa5670a042dd81f70056043495a4c2383ca0d7c89e87c50a56024c3e480cb0f0e0ae410a837b050216a4611862104cd48562a185411909308e079852a8c570744315452b8712032c0f28399225a20dc295835f249e44f41db87a30f061e1c3c487c50f920e1c1bd82b904b24854611851b233b14845844c23984646742908a7ea33b15ec96883930e6a147c5388a810c121bb432792c50862115c9598a7714fa19948ce9290a5a3147c5394c23a5a2308c96a81d10b1a22a445588d311924b4c3bd92d70a3e182456552d7a59a1a0c28f8acaa5ab14845644c238a6e15242a192b318454b4613487352446215447092d30a924b42969c7570eaa4b2c38692cca5a314dc2a192b32593148457e52b38b8601e403b81f7256a14cc1e3810d012e439290ac07900ee09a40fb92b31852328c6538b5b13ca1cd4911864f10aa23843ab85370a86152c64e8c83256a496c90a52b38a3a2b345418b0b161e1cd40e8854925654b0e42a9222a563115c1f3529d868e04dc37683248a570794065912d106e4a743c287870f8a1f243e582b900ba18a495892c306f6115c295808100220a042d8863f044a0f9c27c92c9259f4af458352c9a5924b2c38892cda59a0a5c14a8fe4a59b3d341498f1aa5974b2c7a082931e1d4b2e14b82951fb14b26962871120f24b1e7ad82911fe54b1680b90a105223dea961c3b325394b0695e8b07257f142457a52bd8a16148464952b1a25a4a7406587870572079441b852b25614aee28e92b98a36143c57752b78a3a146c541452b873207943c4838706f64adc2e1810d00ba4a940408011050216c42dc863f044a10fc2ad852b22f2050c0e352b7821a01740408011050205cc2d885b9038e08940a18490a563115c896929d0196079495852b58b8607dc29a809702d60a042dd802aa567193c8f752b18f8a1e1c15c805d0f0a20dc040801106f60a042d8822507ce13e408852af8a062a4a956c64f0eb513e60a184f8a55714ec54252a98e6647ba088c51d0a36140c57c410d822204340e352a7961e141457d52a5808e0202951c29520254a8623d84f0a53b0794065912d106e44f41bd8353253a0ae494fc05d22fe16c4140801101014a7606582af24164a5e00880190101309639a8733184920de87c82b30f0e19e489e835f06a645fa241c0cb03ca120c60090f906be1e1c89e4483813a0e24653837b18521cd41c38b5b02b6032c4f189e504d2024c2e1828106de43f490588370c8a215465182d511c2193c3d38bb90eae084c29b85430a9602bc64e8c830056120c20d50fd819607943e4852d227a0dec14085b10b5218fc94b483784d230a40ad873506de216c41b829b0c9e118c6514c0197720e646008a6303ca032c87c82b30f0e1e6c3c78671227a328c1c4835305aa329c87591230c9e) (q (ReplayFast.packedGroup 6 0xa2c67d4ccf99e64cdc1488285268a33dc21d8dd499930e74679839f112a09640828ccf045233240ff4ccf807a4c946594cc999ba0414679839d073e17e4113800f112a095c12c9317104a200c6868ccf196600f467385df1966331c1f68cc921ea124c2618cd7029a3882686c82510ee1f9c0828cf3073a0e7c2fc822700a222541149317264a343472983cb07e235040a484b7267a10cc7254e5399e604144128d0d073a0e7c44a93250bf2089c0288229262e4d243f3815307ea10bc99d80749c4303fc08f4d0d873a0e7c44a8257262e0fd47104cdd820a0e74679839f112a08a466e932503fe041466e882510ee3434679931722220fc46a04d0da59e10ac2f086bd073a33cc1cf889504ae04142fc8227001e0c4497f84d521e933760828cf3073a0e7c44a822904b232cc01e81ff104a21dc8888d0d199104161ce8cf3073e225411482591ca649042ec8105266a3324660934703fe209443b83cb096a3374218843322014cd672992410bb20e74679839f112a08a401981ff248200cc0828e530bb233cc1ce839f0bf2089c00d800f262e209443b92cf07e20f2c24984b5266a392a967d34919e5041672981051a1b1e2c3cc839d19e60e7c44a82570d7a1c940df8259262e13dc2f085f9198e1c3c088862108be4b3a082c78b0f320e74679839f112a095c72986bd0e4a06c412c9317038610bc07c83f51c42379c0828d0ca48333cc1ce839f112a096498b8d7b07ea32e2729ccf3073a0e7c2fc8227001e394c2f0934d248236729a6ce53085e0c3c70282911a49394e729934b99e635d49a4d3451bc1394e679839d073e225412c8e53061e339a729ccf3262e0fc41878e52a68f010401a8cb8a68b0a1499b8dc4a6870e6c1ce92ff05fa1abc7375341873a0e7c44a8259262e35ec1f88cb89adf03f407f8d6f25fe361a99fcd6901ba33b299ec07507e24cee6f380dd1a194ce634a8620a66f0e6c1ce839f262709f4989827aa66b0644099533387360e7408382fca66303cc935532f91861b12996cce70e1a331a995c6811bc14ca604982828f271e4c1cd879d073a0e7c99485b10c92089c00c827aa6530e6c1cf8293051a09f46db516585b64592993c8d121994c9601980311a514c8e28f8c8aa64303fc3508474a60b172c982531f8a0e327298ec5d903fd4c6e286851f14b5297652e8a030a0e298a082c0dd02094c662c080c5035127d64fa834113f14bbe07e92eea60b1a8c9825317873a0e7c98ac60300d2089a989c5b10032089a988c05f07d14c3e046863708154c363b7930b83260e3a984c87707954c1e02f9112a60b1c2c25986c4a60705d43a7838ea603208c46186c09b431c0c1b34d5f97860d1c5504cf39abe36846af92fb25f233ca97fc39b073a369608986b905f936866d082851b492ffe62a834717fd4bf621a869aa5f70e6c1cf92f2a5f30e6c1cf9220a5ef047c8cf86c4a5cf013497352f58bc243d2979c09304f54bbe08f910b11954bb601e811f221607fa975c5f707d14ba6353810108e94b9e2f392409b5f230c4114cf39b5e0a5c67952e5809a43d2971c5e707a94b7635186c4a5a317841ea52c3873a0e7c95cc05d043d4ace1c98735116d48ee3da81d905c647ea917c1f703ea0ad235bc7c10c3e1a6a359c6b70d651d5e39a8756a3b7199c167868aa33b031491748df91be07fa87ec1710e9614c2611c7c30e49300606380c9005515ae2b58b178f8620da544d1db075d21660ad873506d9213e3d4853b0b1920de0f185908e0f1f0c2b385908a57076c91d448383ca12061b292dc853b09ac911401f83ca0e64065852b25be0a7487c82b30f0e1e6c3c7867103ea44f41c3837b06be0d4c1868435056e007c00c801b00ca18a40e3842f0866108c0b985e9083645b42408483106e1c1c28e8b0a906f120c0f280cb053a43e43c3913d06be0acc1cc8353056e0064295838725be0dec00d879b00ca071c0b9878f084610cc20d801f03ea0e2433884350c520c3421785e922da120404e87b30e0e20dc5878a830c9e07442a492ee906f147424148338a9205f2383c51f2571120e0f280cb053a43e43c3913d106e0d7c159839906a60adc00c852b070e118496f837b00361e6c03281c702e61e3c21184330836007c0fa83890ce210d4314830d085e17a48b6848518021c1c24192bd233a2a52383cb050a1a32421dbc85110b10a760f280cb071214ac96f90fd0e0e118414e80af01620edc241c64f15110ede04992d1055e080496f809d0732328c6528b59160a0dec0e582690502309c322922302b6216442e885110224a740be8c110a8649d464d858525650a76241870703ca4b7c87e8c2308c22edc1c4852b03ca4b7c87e87070906032c04992d10402308c6518ca5160a1e941db835318224a74427883506f6024c134809d05022c5c14d82430539120e230870703ca14ac96f883309052c5e2d885a90c7e4bb2419c1e5019614ac04992d1184620cc96187a7076e0d4c875870725be43f41578269070e0dec31485c3050211442d8863f22fe4b548ce873507261e9c58f8b771732488c3768b16a5b3215c45d43b78e0e079496f90fd019614ac04992d1055e0804611826903ee02741cc913d076e1e143c18789070e0dec24182810b6216a42dd92e523164b6458f8b810396488c8a688590a8621445d8929d015e) (ReplayFast.packedGroup 6 0x371469d8105073a0e7c35182a39c7e0c3470e8de1062a05341518a9c99cf34ec082839d1c3a0c54679408b995a0c04082839d011634046758ce71a0a0c542588cf3829a2ada673cce7097633b61868d2499cf176c02081050fa6335c0ff4cc583e2081c104917290171f7c431408b811612a404584b11a9e202c2578d5a9017064c1cd839910152fd60e7923e90171db41c7408ba5f6022c69792fb1b7a03f42ed8041020a202c6e0830d1bae1a8c46581ff045636da465c39b0732209441188031186048498186c6901704141ce839f07320c545e28bfb057e36da045c8cb0116202c70b8bf507f633125facddb020a0e7c11582a316d2096c188480b87fa0fbc662880b1c21232e4658bf501160a147024bf581fa176c02083b9020a07c41cd839f0d461f4c0ff8bf5040e08241018bcd04de09c48b948cb850a34c2045c08b1a6e04145fa8315061a34e2045c5db008204141cd8399051a232c07e8bf5062a0c34713876b01152fd61cd839d073e2fd41358bc49197176c0208105061a232c7054cdf850a37fa667d2fb1b8932b66ba8ced07f60fb465c8d7b1017010c98347e785da213440d408b871e05d4090880110ea0f2a02ac1f10116015400646af831e1a7e08481328b3b16e437545998fc221e221ec20b06071674175430186020c0c1838d9c86070c046ba830319da10f49998d29007e0e6c1ce82fd01f64bfc6c384a30d421664362911110f22014090811f05fe072c34f8d72887b4bfc6c384a30d4216e46678d650d5e365c3f3843d085236346c0808d0c6e148c23b884908151f9e6b787e68d5f1abc3f3c3051a511abe97f8d8709461a8499588d50d8e1d3c1cd83990ea24c2c6c64599a6562352181c3010606175c6ba430386024bfc1cd839d1aea367435782fd061203ec6c38d29094a00fc2e685d30b2e166408281f107360e74357830305fa006c6c98ced1b2e35cc6798d6526121ff4448847509ba10a46c0808d0f9e015c9758d7a86030c042ed85d91bcd0c0697f810507360e741808305222601043f3880b1a2633ac07f84a519be3494357830305fa3414009801b045a07fc4128803023e052403e8cac99bf444c18283010fce202c67592ff1a260104944810519af08ac67d480b820a202c66b8cdf19ce08ac6fd4ce780824cb266fd2ff1cca129407f8041020a0e6c1ce8e7d0d5e0c0c17e8e230026006c11681ff104a200c08f814900fa337a66bccd70e06010497f810519ce12ec888887910ea209c46181ff0d8a08ac3508dee99cf010408284b1079621e44138cb3060607fc1158e049967010465981fe99af4bfc66b8493094a12dc25d8e6f1cc2177c357876d0dd5335e17f8cb30c2301043084cb39ca60412405c04125fe0e6c1ce8d49101634e41818d5b0946335c17e8013003632cc67382290c21339e1ce839906cd32ce1b1807b07f632ca66bcd310b72333c1428d2e90b301f412e47e7a2260c1467387e710174bfc6a48105045a01040ff882510ee125c1e547e7820a339c11680db2226010497f81ff104a1f9c9209325101612940798cd69017041402088ca8d3f1af497f82e507360e741cc8347069a2fcc5fd815b09b214dc0be880b10aa0db442c869f0d8d4c960828041045a07fc412880325fe344c07f84a52613053408f4ce7a226010418292ff2612339c6898ceb1a0a4a241818d2499cf010499280f32652339c996c1ff104a4cae43b911099cf0c0c1fd8ce6a6530fec6635289a51207fa992c3fb01e632ca98bc5dd26714c26082822b05fe377a889d1131a0d4b3e1158de0a5131a8425380ff103a209441188911006230c23a811f0a1a1b12920c053029201d2889cde125f60a146e24e53845608b46ef4e4b86820d3454e4ccf87360e7c99448cb845a18463e981fe86034bfc08282310c220104667830926661a7418088cb1046230c7258e5307fa335c673932d09461b12725cd131a4a392c6824e538c0e0414100825f1a81392e251870d0d8935060798082999f18446678ceb1a820ff46594d4180860fbc9838d40999f184402081050462232c412887722220414303820107360e746678d250d5e0ff417e8cad0026006c181825f0101333e02081050462232c97f8ccf268639bc009801b0606392c1fe8cd69c97181c082820101e6097c03f4ccf904a21dc25283ca8fa74c244124611820a08c430888cb007a0c1469d46119a0e207c3e984351c724cac08285ef046218446678de7860e38fa6e9cdc51b930a8c6f04cf387360e7c31f9328999f1c3417f8e1c8f270224291840a820b1e4c08247e585260a346db479387921f946798dc90f26333a6e4ccf3266e1f94148828b1b6d04163f2810519e64c5c99b934b1ba60a141f78dc89ba70414679931707de379a667ccf3266e1f9467b828d199d1e4e21d84270f26333a664c043222504160828cf31bf61f941428cc899bb0afc9444cc9a66e374a3f2ccc90fca3372710c2c105ae2f5a664ccc919da365c710828f1ac9388699b8cf29a1b01749354cc98fca10b46ba47e5820a33cc98b8d9307de35ea082ccf3262e0e741cf88950bf2096412b8229044e003c0288105199235ec65c8d731a524c940a48d6f1a1a1f94400811f1c424d046ba4e2189264bd2686c07507e24cfc66ec42f1ae9332666485db0baa333e6799337199e37846ff8db70876)))) (q (q (ReplayFast.packedGroup 6 0x160c2c386c70a8604bc5a840558d4620142eb83b9114a03f436386c50396057435282ed05d6150c293813711322274428885f102a4a7402a92228fb302fc3c485830b0e1e5c2c287210fb24c7c64647d98b06161c2c2850d26451dd635186c689c721fc47244378976128c21b8d5489c3130c67a44cd8b0e162467344bf8fb221d2236c4cd08d912f69728d5488df1314679446d87da3932235c5830b0a2d3c63f853d190910e62c28589084b026432383c481bb006405a40bf884a10e469c80bf01ba1094236873308721af42c18abb0a6e32ac3cd81c50b0e15e42c484df09c239341f5846b15d62b7c3d4875511c222dc33482b9154911b62c1858515fa13ec5744439884a1e243cb8dd30e4235546e4843799e639a2212cabb01ba161c2c484bf0782132c26484bd087210dc2128d551cfe364c7348d1d1cf6396c23683bf08de137c01b80890c5e174472683eb07c60f946d685eb00a207c48b944bf81ba140c25f446d8b0e161423686a31cd2449470c44bf897e1e5c3c4872101ba160c2848b06897f38dc55d80dd097e39a426f8e4d099b161c2c483fb07ca017c67044478b0616246e040bf9576111c2bb80bf099a35546de8e7b0a6e160c2c4841f086610ac72d8d1d1c6e18bc01b80890ba634ec1e58aeb14f22b7c43c88730fe222fc32891d30cca353a223c0bf099a355455d8af11a76030e2158e36817f13346aa8dbd1cf62aec29b80dd1956160c2bc85850b12124c2b98575160625144a48ae516122a140ae81d11baa132425f8e371cd200fc47280ff09be138c43880bf0fbe205c453888d088e1dd42c640bf817e030c3e74dd5957615cc3c487970e42160c5848587254d133655d87890b06161c3cb8dd50ae613345848721254d375606e858519e639a46ea8b0308d62bc26eaccf31cd2372436d8dd49b9303742c185870b0a434c6e44dd599e639a43c487971cfe0c2c712872309321c3c5774dd39cfe03743c485830f2e1c842598dc995de14145754dc195c214145714d938b06161457e80dd0f121e5c3908d929b7b10c455d4d8191a61d4a55dcd81061a2aea6d0d2190ea536066c08d5506162aea6c0ce7f1ce6160c2c28d81196605d455d84b905fe0e1c70c8d9501fa1a8c01e85d902321ff44008803108e208c46a82eb03fe1b1418982291b4136762c3858519d9365e2c385850b120f8c1f285b100320f126c9c5051601360655d8e731b021d3c17f876b0616386473f8d551b2a03f435184b90bb200f46c6c11f1b0f467c3634d818f221e24561c30d0ee12aee73987910f121e5c2c28e2515761c8c5618771071a0e246c08d87160214f45414d879c4a2aec3878e7e9b031e440e087890b061e5c2c28a7f127a24ec57e8b0715ae15041a0834b15d62af454a86e30cae35ee19a833705e635be10c85c4958739cc2c187890f2e2aec3918e7f1c4a2b0c6b7870f160d35be2c18585196606cc0dd85890a7614e49078ae515e21ebc0978195013a02c41c38a0515ba076c05d82d723f52b0e2c287890f2e2aec3918e7f1c4a1c3c5804abb9ce6160c2c28abb158632ce6598d6f15fa15245814d6f8a7a150c5844ac38b06161437386d3091239a424a8ae915d614f453c4abb9c4a39cc0e085830f2e16141c68307070e0cd45618afd15762b5458183410a8a2c043708ae89587160c2c28ac316122b5c55e853f06822bac3708b06958714ec29c8add15862bc41a086e1241d03762c3858315ea03743c487970e5204426adc0c52459353e3d980a503a20a54697cd2f0b1935260628669228d34ee25d84a51cfe34e667a8e689a6f34941d74d2fa36e1a2a694c7b5075103762c380dd152634a457b82d51bf934a62c38a9308c6020c4fe807119c134968e5886881bb1e6c3c48dfd1b2a037434d84350522347206ecd951bfa161c3cd81c515ee349468e80dd19c2095415c8aa7059a0d7c5694d25852610d473d40dd813a07142c381b300d603e406e89fc9a271c0c2c185870a3e4af2682c05d01013406084849099e7161c2c28cf2906f20dc68e4cf58d5a1222679c109091533b61e3912499d7343c1f58cf499cf017c1f248378b0e16241f78d0f07fa0f9402f8cb08ae31ef42b8883699bf2d3c5a3c53b168d335e3d5873324351a96352873505d933160fa825e996729f49558a7e979b130c1ea4a9d8f821ca252ed31b14b925fe1b482809197015c106488785163b42415c5a108ed207e1b882808fcb0e0c14047d3849e3fa22c9d32f0b4913e637f84f8887b221c40f4301904a21dc151c04104e3176c1e5426f8a422d6a105c7b70b19022e105808b195a09bc2ed804109261f4c2ed8cb284df32b40458493060209bc6808ceb19da1a8c07e810519ae232a137ccad011609bc18684db07360e64986426f84de4bec66f8dd484df4bec3f2420b8116124c6568301020a38346838d3b04160c5470e80fd020a0c3471f86a3259e232a105c105259e00f407e810504e2082a045ccad011609ba105c2a3103a07fc2cb859305d620ac10542a39052211c21e4271a5f6374a137cd0725f637141808e0d1a7603f454e82a319ce33cc682830d1c7e17641cf897f07362f3401e8105119609c41378cc49a0b4bec6e28dc90209232e01e85d9119607fa679d2fb1b8a04141ce839f1b922f12151d2fb1b8a34ec082839d073e12cc1514a9da5f6) (ReplayFast.packedGroup 6 0xc4757522587da4892994c375012e482a992c22505654c8e1ba8280a63f159c6de531b81260aca98cc57509b54c360d7818d010a0aca985c56d0ee14b3e9679309837a03e2983c3f707fa42ca982c4330ee14c0e0f2913ca5ff008405a52ef8ae61dc2975c10d09214b3e2d485a70f3a490407c8939019619f2962c05f22e94afe16b82d3171d4ab61b08628a557032c954c1df016203e2953c3fb1d6d4a7606582b28d0722ac4648682a5272e3c5de834d152d4a4685383fd1dd54a2662a82bf17dd49fe16c82c317b149965de82d91721495e1f78ffea4ab0abc33e5241835606dc07c523f80be0f9a919c6a301fa0bb2916c67b1c2d48a622b867ca44f112c70b5225a42a401a90dc3f7200d48562259104a41f16a42d3920ea423077c07c4d1d81fa3472907c2af0446006413f51ff855e09f23f8c2db142d0efe1df87f0a3fb0b3c91451fb85c248ca8fcc1d923f50bee2df82fa90bf174442f51e38a764aa28e5c03d25dd46de96692c4a2e71e9c956483383a220ca8b3c2cd24fd451e3da91f8a24707648fe4e69a586448a711c2c11cd1324e2f98e2289ff13fc6494d4f8a7a353a892c03d03fd444e01d83caa21b0e5c98c50fb8a7a4852371c5730dc50b2e0ec82caa1c70b0c87142178f9244f209fc13f042d2f362f38bcca1af158c94950d3839e489a73fc1d1244939f62b091e29cf7158c90843b98772459a46cc39911b121be3db886e9b5b33446d64e7386be0e3a737c2bf057a259a734c2bd121105960b283789ccb005400b8ab29cc34b5c11f824d1d693976905827a9cb71bfc9324e538be617d43d04e4d8126023c87c4e3f808e01f2712c7431c4938de03383e49c4f06d40d681949c4b059c24285630a61388e31c85dd0b89387612d80829c3315d42b1848e9c2f17ec1f34e118f3a1e542c3814109ee383603181c6842f085c19b4e0b849637f612892909bf7143c28e89fa9bdf37bc6428517161137be287851d15e137ae0ef80c9038d379e1ab83630441376e07e8ce099830414117822b198124e62c480cd038d24de49b89390b89375e38192bd257d27464e8850713c5324e86b8b0721ae14046494dd58cca02ec43588690ff2223c46491ff01cd374e33985c49b93193c3d386889b830b648ef4dbd83d21f2c2c84daf81260a026d3c7870f1e1dc26cac7b90e41364e2c292569aab1b843934d4f82ba07440be4d4d839e472269dc341067e2c1a69cc86d226d34d672f84391bb1347635182ea9a33063c92a4d0b81fe03f470a4d0180ba01f2675c2e101cd338601e910d03fd337e66f8b489057148c415879299a30fcc55d4b0381fa1a8c87d93048b27161c2c4859295772aec1ff8b02957713346bf8cd101e62aec1488dea99a3160c2c48467099a35fc3cd87890c0e37ac34d843505222aea65fc2931b4d32de0c7925092ff211c0f988b305da18b44bf4cab81e649ca632d0f9044d2d3e6d781fe823f00f408f4b4d917e1942581c5870b1233441f58cbe9577161c2c48cea929309548bf4945887635e2452c09304fd227626f8c8c906f20dc685489980ba4a92446ce5d0a4639b240bc4351a311fc608086a70fcd02fe05f8421102e1fc405f8439051e359a409c81311d9217e3a886be902f015405f8d9707e639423f8c0bf052201543f88d971bd51fc620e83ef1bc902fe3f88291017e1fc421887ff852e380a3f8c0bf00aa1fc43ff83f9085638f23ffc431017d1fc614a8d6c8fbf2d340508a568fbb18fc14045939ac60fac6bf446d8cfe119a05fc0bf080701541ff83f3196e13346a240bf817e11b420187dd0fbe01543c487970e4211bc2c9852307fe0fcc3f5ccdb099a39223efc46d017e100c3ee846f00aa1c2c2c185870b0a39c4291851b0a12322a3eec05507fe0fcc3ecccd5099a3912005c523077a1e4c44287dd112620640058476880711b405f80550f121e5c39087d91c5a390438587df1b56100c2c9c5830b0e16146468c9d0a0e2c02201c5ef03e21c2c25585cb077a148c71886a508061a742c947df8b0e16241f583f31c511f661fc8054888f011412a8d048807160c2c38589080631b46328507088d1a962c385851a0112f602f917688eb179487a446d9b220a446fb44378c7e1982061c4951a9902fe1878d2d052234d202ac05508da38da02ac42f018601542618e69017e133c6aa814b19c2133472684df099239cc2c18587036606ec68e819502ee14745a840c380aa11b471b85e7097a01542368e370bce02fc0a583d519c101560618055085e38da061c0551c6e10dc68e80c30fb211d420e8e5a88eb11d42158e7288eb02242668e4d0776011c1e080bf0b0e16142918e69224a11bc70c8d5503e603f401b8177029a048471287fd0ffe1f3c3f5805100ae02946d680db04aa01ea061c0c31cb6015420e8e368187338402a8e37018639cc05f87d90296148c6aa846f1cd1030e02a80c2886f39fc21b84b31aa910de73f846f093239a202ace7f00aa124c21b405580aa01046ca40559cfe175c1e588751186015435086c51cfe015435280bf0d42175c1e58871112203fc28684748d4b39fc6aa86a50e1e0c2c71246a59cfe015435085d7234a0f2a02ac7d91cfe175c1e58875118621c44238879017e32ac2c385790b0a39a41e391251c321a8c02a8d5519e613043628e731cfe1a8c05f850d0a3e)) (q (ReplayFast.packedGroup 6 0x1e1c9819266a1ef113c17c90f726c64dac03b91ff242a48928ffcfd30b52169c12f91b7055e47fc113837122360fa41f9933ea6d74d8c22782f921ee3f4c522867b055e4dac12f5225a44a4cfa9b1c2f901e6499c17c534d85b20b6c520534585b20b6c52352cf85123f2a8b1c16921c943de17c844f0f0e43dc9a287f117ae032c8b185df1fa6483c07b933922ee0204008920b24af0dc418851638f0e1e548db936d242a495c2f3872320361c3495350f785f2113c3c390f7008644f49819163115d43de17c80f30fe108ce12682331f890be622785a90b4e1e1c3ca82f921ee44f40d692cf04ba3f4c15791ff04fe0dc400c8335044d4cce5f782c114cd4b3e9a690f6a523288c16d8bbca1ef169c948825d04ce181c2f0910126764cfc1f890f726654a463f88bd7259e4a447e9920f11ba4db49b18344a6db4b2c7f953638bbe4d463c387950e494a463f89361259d292694882951d1a3d641fe8f5485f3113c2d485a70f0e0be48c49303269a097413385e108ce4cec33d8a48a69b1e1c9819343a3124cbe92388f685f3113c2d485a705f2097413385e126764cbc524c8a514914cbe2d3933b0bc20abc5244a45948a0b6416d82c31451447e1a78ad89727019411242f9889e0be45c987950bc22f5c3f885a926864a749a08332972717842ef8bd70fe2169c07a93431c22447c9978b93266a4c1654b8b8f067e2de25c9c78f0f0e4c145c953438b4e483c99d8a49a6a229241f8936ca66b092c1198ea685f3113c9b187f117ae4d0c2d685a9269a012c1a280f5266a0be29b1cbd70fe2169c7568ff1266a0fdc7f780f51c214d363ca85e9269a0d1499a830706654d1e80b93471d6d4d367f68ead07fa3fc2956c5090a2a2b9a953d26505a20b5462a5291a52242ba5c9c2d905aa193c5c952258c0e48927e9d34d1fa5113e953844f26c6096c95652a7889e4d8c953825b17ae19ec9b5c607258a4cfc912d22507da43de14a90f6a54f113c9b1825b17ae4a9c3f842f9a6524a7417c8daea54f096c9535363889e4dac90a9362a6d7113c079936aa57b044495e8b04a6df0f342f4536ba6d6113a524ca491ffd4db67e78289200d4dae90a926726c545560489154a6d336bc1be8084a6cf299c16b8c54a6cb4d647ff5267a232010c8aa91190f3a1e6c02188af24cd4d8e99f83f3236d495e99f91b707de495c9acc2951e214cfe78992bf852a401a517ca971746144c5db48f7945e0b6c16182d514211fc695f88f705b21fc2953c0cb01e2010c682933e94930a247e6444f94924a9c22753578ac21dc25ebcbd705b20b0c16a8b64a54f17842d485a7254e4d5c33e48399072233a953c5e10c0e169c953933d052a4cec70880f526b14d4e5db851d152d2926227935314914d2e9a58b0b190e144c65153538b52169c9a99228a6bb0fdc78953538b4e4d4c130530d82e20de2524c44f0b52169c9868a490cfa2f5c1d8935d259d2926227801f089e032c99a929d265216b43ce879b0f0e1e5452485e70e424d8496781c70126012c09d8366a6c303d49afd1b707fe44029aec8a508964b325ebcbd7171e0afc5b6535b80d2088a9aacea7046e3ad29a3c3fd1ffd4c36227934707624c349675347861a17a423082d905aa4d1c5c68b15085e0f3421591b7170e1a042a39012a61b10bc524c30d0bd1113e524844f26aa095c1af85e10c0e169c522867b254e4cf414a91751c22003c9869359a2020fec87b53558bc2113c2d392bf145e0ec4314933d06b643ac7084a4994920d7c5248261089e291433d8213055e385c9664a49889e4afc1d89355149236f29aac44f248e28ba524ca2f0b4e4cd42159358889f0b0c16d82d90b52169c9aa844f0bc2095c52483b126ae19f49acce1126794d5e225933c9493177c514867b254e119c327930b14914d5616a82c305b60b6450b8a110cf6113c23392a71b7a15b43278a24a6a74cec15792cca66b169c907933b259b4d4499a82891fa20fdc7e7444f85860b6c2d485a70f3a1e6c9ab83b126a60d941ac826126764d5433e82271462113c99a800f0032019430492cd22aa071a7e9cfd3050e3c729a9c5a726ae0b5416182db0b5228449a98e11266a1a04144864f259a3f44512837f1b5d4d4e2d3920f26764d4a9abc2d505860b6c16c8a171452098499d9355855e4d4e99a868105123f4298dc0cf26354d4675b934f85123aa29a6c29505123c2a9a5d34b160a1444576534b8a3e14646405329836e4ca41594a2fa696288415e8a2ea6970b041698b6ca4d328041608aaa85f30be40de926885f31e743cd8795038e0be419c4e21989e0afc5f44a459c42291415f8a2e97af0b4415e8bd6a57f4afc47b8a20a693156c23d84d09baf375c641530b8f1e1e1c9854e118cf638429a3c1df01624b3a9a2d30301054d0e3c387950dbe1c8a45cc6ed026e22e206ec00f01b94cbe7f6932f1d59495e80b9257200d4d061b88daea2ab061c05a511fa2aa3adc1f890070f3a1e6c33d91750032034c033920b223e0aca708ce1707c600640698e1124160dd4159533f81024ce63ce879b0032460499c929ca44b48948aa533da67a3abc1f68eb0a67b0fd41fd8ff6a54f4a9c8aa533b889601a41f3533986ea482a99ad01724363ada999cfff04ba3adc1f89007089601a48ba532f87e23fba996c7870f2a1b7c30e8722a657) (q (ReplayFast.packedGroup 6 0xb6c4fc520f8a424d12419c4611065472609e848e9067014c2ee85e30f2a1e1c16c88331c222b5c89cc52118a120ce02985dd0bc61e1c3ca8e1110653dee108835504bd20ce16c851d0a362b6a0b4c169106538461b187229b2707448e4486f8f6e44e44374d1fa67a0a1414893689627416c1428ffc9197147462842f98a42146c56b420d87fa0fdc7fb416985860b6428e8bd480a708342d782f905220a4c2d3805326ea19ec91f8f6b02d20fcc7bd420d80a616bc07988ca82d3014c2d788cb041a4dd417c8291050a0a4c12d816891bf0d7c981443d887a20ce16182d9154110f656c82bf1555014e2d782f9041a0a4c4198b130522232c2e38d1f087a036c1148f2b1d2e483c02988df00e910f658985af11960be41068d1f04c2178414982290b4e03d470882a10b8e10f268fc293050a347c12b8d92a6c7141c63b503780820f2a419c5a726c619ec2d782f9041a232c1498285052220cc81b9371247e096c079936d1ef54dc69b882611b270abc6c953718c3a1474230936f8a42328a9b1d0370b5e08341af85af119616a42d3867d1066116c28e8e20962716bc17c8291050a0a4c10685a90b4e2c4c1308d93114a4cec8ff4d938b4e364c7684b138b52169c33e85af05f20a4414282930bc216a458988a51d2e4d8c7b15037906616bc17c8291050a0a4c465820d0a3a40dc3c385af11964c0c2d485a70cfa116c710521586220bd41c750379a3e05a49b7825e82d3169c33d8d1f247e0a8411485c70bc2096490a8d1f04b24a742ef8077019616bc2d685a90f3a1e6c078931b1b5e44d48728169038e042c1884d1f84ce09742f082af0b4e347a419c5af041a20cc1b188330b5e08341af851d05b216bc81b88ca9b274cec6c950378a424dea21ed03720723bbc77880410879312e057813a906716bc106932d0f0e16bc465930305b20b0c17c8291050a0a4c10685a70a3a20cc133825f26f219ec157923f1896415a419c787260614742d385e110664dc433d923f1896429c1f690a8989714743c38795029a148462885170a16079c2c88c43189603cc27884c11e0d4de63c3930305b20b0c9bc537b88c231429b8c78726064de290acf2b1ed64dc421e48338f0e4c0c12e820126f219ec10982af106648529bcc5a90b4e19f422d8bd4a6df0abc07990de8dd31ba49b75377821e071a793cf27063a3d729bac5a90b4e16bc91488ca87bf17c41ef537382e205a42475371808200e47b148cb85f2232c2d493710cf6437c5098a44a6e30be410688cb045216a42e385a70cfa0a8414990df05220abc79593710bc23d8c0209373247e3dac21ec31d087a07fa9b9d3710bc23d8c1fd9100a6e3169c8db8261247e4db61f98f6aa6d7050c19b53699d123cdc1fb8f38a6c7112c1f88f6aa6a70d7c1335339808207fa933c01b00f9483e01980391d2d47fe7bd8e9707ee3daa465c20d05f2232c2d485a724ce0a4c142920f0cfa2294768844b23fd485676882af1d852c4e2258b12a41f19ec23390c586be462282ecef7217a0fc486248cb841a0be49079267148a19ec14282931196099c12e85e1055e084c7688833a0ba385c41948cb850a0a4c522842f1196098430e9367242a0b5c2908a00a42b148456c520f948a0be41428293041a0b6416d92670b4e10bc907825d055e347a907c42f1196098430e8a470a4227e2465c257055e418c76883fd20b90c762f888ca841b0c7496c820c94270dec13e4445839e23ba106c44505f2284c1064897912e2192106c2f917ae0a4c222831d05f208345c2c46126a50f7628e8bb6841b437c907829101960b649b1867b170a3cac06582a10b8e485407b8f6b26720f742f8820d10522074040802d03fd4d8e07c81e7264b2a3428e8b8c888b111418e92d98b52169c00f9228a3ff41841fb83f120c6178482e48eb82ba23ac9364445863a118422250b3a0723bc41f68eeea0730fec1fa90b2a06f40dc81c8ec29b2741841fb9062888b0be41428293063a1114115824101e63b449078ec2888b0be418e8bd7088a47fc1428293164203d45db80cb0b5a1e743cd80a9015e364c99481c721de445e5d58507152d364e05780a9013a16b43ce878f0f361e1c88b8e6900ba04ec01581c71b2605a45d9862b1705445e2179116a3ff0a1414982d905aa2e3407a80cb0b5a1e743cd80a9015e47fc1009329038e43bc912ca8d0a0e2e228ffc0f30b4e10bc88b8ec31c2240dc81cc3f12071445e2d3920f1a3f4cec589ced120ba20ce1f89060888b02c418e4181888a445c205417f82fe065c0c048138af6204c419431d85f247fc18e8a1384560a4c86f8291241e3caa18ec7f10f0e0c748c4913d039207843f8837b07124894503829305220b6c50a8a1f144a1ecc589431da64a23dc33d87f10cc60d841a9837b07120bfc18e8b9b16422efc5de8b7917060a142c087a524460e5437692d8863b198c5038293050a437c14882db2522348468f920f1ea6289450a8a130f5a3cac18e922325b31cd496c534382b61cd445c5325870e1fc2912cbbf17062c845db8293244948b68c48466a44b1cd42a491eea3ff1fc49a1830d0fe20d4c47b91ff00960d8431485e8940f0b5416d8a06a3ff16a42d3838726d202d400c80cf264943de1f380d30565113e9ad806924590be62d48787089e0be487b930323fe3f4c88c8a8aa3ff) (ReplayFast.packedGroup 6 0x28b433788bb26060d7c9a18bba917719bc16082bd072e03843c386630f2a2994490891f14a2287c3d28ab30b020e1c1af837b141644f451e81ad053a1cd49d68857146e1bb445d4a2d8a3e0d6415e816914d21e1c9c188df176d0d661c48358930b28ac1698b6891733dfc1448f8a86b31e1c1ac930302d229a40708b2b05fe147c4c18985156614645ef93bd0a1a2f9a1acc16914d20d6419d83470f0e44f40d680e1165622e428f8bc691731e549e493ad1566147c4c2435982d229a41ac851f070e2ca21acc3590cc6072c595866f06f6147c5168bed17ba2f1c5e787a50e6a160405d839511710d663c38e6506b20e1c5b74e6582ea2cac5b7c0e10f0e1e541bd8353248e44f49e481ad275a39945598025016a3cca595c51f17d10d6659588f703c20d6489e416994d244e416182d50f0e05a45b788df24fd491e320827c82d305a45348461227105a653481690f0e44e498182c305aa146c1af8b6aa27319fc47b8a4526fe147c86292a694d319c49238a6922724b2c56c8b0505ae118450052cba27229a492382d905b62b5c23089f8a5230064069920aa41f313c16b8a60a273483c2308671227229a49b3520fa272491c338936ea273483c23082d914d2491c89c520fa41e29a600f8a69248e19c49488b0514024624169835f152d4a46534924705b64e4c86289fe94d319c492385212522328c8c4801f06be29a2948c01f05b61484923867114c643149484f0785260a4478352478ce21474923851b16164b1e16c8adaa48f007c338858b248d237615788dc9f374b2c9634a0d85260a147cd49b185fe099a4b7c96f12460b5c4d7496f85b20b6c489496992d226c4168896e92d30b5416c8968940f281c5064a69a5224e1227cc795028629a427c83c322da07d40fc833894d319d433c8795078e4ec48b681f50671289653482d505b628929edc36123114f662fd933aa7af17cc31253d583ea09729e9c5b30b7219f2368c6d127a31e3c3c3865d25dd4f3e23e84f4a20706d488153cd8b7619f21dfc1f3077d4f2e31c8660a79307d40fc8332a78f190445253c58be618829e1c6e10e49374e33b8dd29f6f1e549db4fb19f6e125c7d853c183d212029dfc171071d0bce1aa821105e54ef63c7879508fa1b5435d53bb8d5a1c929dcc04902650bce1798332a7571e1c3ca836327554ede23e93b589ea13c40a083e6a7670f1c1e184f0a76307e41e386b90b89493e1ac924f275f084446e53ad85e60cd29d5c6cf0e454ea680283f11ff94e9e35c84d6a74b07dc0fa929ca74743bc27b4e619cc2092c96b53a1a7120b045ea539f8ac214ca9ced39d05a60af4518539d96de0b0451151c989ee4724278539b812a09fa9a1c39717322ee42c087a5070e0d4c1bd8b1f16ee4d0c5c05399848608ac76040e181c2118c0295343818a072c9a148b982b622e29cbc24f046a09047e250df850a3b42070c05308be03827e9c27d1423437c7e940e19422014c33880e12712014c3388a1101c21474708538994864cb615f8a2c9c2327cc15f89f881c3284402980e10ce20b5c1608aa117aa384428f8bd89c230d8c9964b6586aa1eba588c1670ac614ca2b2c56523d1201e403815494530dc413e4a1180a6038430d86710b4e1e1c3ca835f227a099c12f81ad00ba089c19a83071421285e3fc885c9423196c71f85e881c3014c33880e1106720cc50882d1057a28a2508c83314220afc50b483385a60b5c1608b6481c3014c33880e116220af44f980530ce220cc5188b678a3e117c5164b1181c227c402988331446117c28f8a1e8f5f0bbc88d40e180a60e1c337867105820b4c5438b671622074c03780bb014203843fb88ab0ce20e1c58883890f5e39fc22f8b6a96e3050c19c48338c321b7c9c747af96e20b045124053a72e384441980530bba178c3c3938f16161ebc981801f06be204e55582bd152d1ebe3318a0124d20b4c54b835f2712462455f837b07120e1c58283950dda2b2c5868a810f5e056c39a80a110254e5e708883300a617742f185ab0f0e4e5c9c9835f04ce097c02e807d06f6004c022831105860b6c17e8f7b13e54e5e981801f06be4e5616a82c3150d4e4e16a82db13e14e4698d920a941b28345904a69977e0b4c534538f8f0e1e549c6c3610e454e2e03582609ff73fec2c6538986b2084412f4fd59faa0a1c78f4a0d85a628329c3c2d314c14a4616a92909c2320cc70881e900a61e1c9b65385977a0b4c53352d985fa0c42708c0530bba20cc70892d90bc64e049b84f33a70a3c3c1428f32a70b0a441438fcaa70729841608be8a65f0a1c7884e119066014c3c38e1103d24db2708ce1125b34cbc96c88329c2320cc02985dd0bc638442909381218a491c9bf53818f0e1e541b28722a6ff0b0c16d8a30944f0b0c16d8a26a54f0b6c1618a2c9c231e1c46f8833a6fe3844953883305a22a5a9bfd2a710662b62953ce1100a617742f187950f0e1c8429092a6a6f306ac2984e1180a617742f187870f2a38449bc883326fe4df69be8ad8a6ff20cc9bc846126f54df616b8a00a6f72c2c28d8b04a6f3014c9bc85dd0bc61e543c38e10a6f320cc9b8846126cf14849b353758a42145c64353718a3a4dba60bc34d067e305a9b6c4310b2120ce16c88330fe20b5454682d50a3a11845c6483385b2014c2ee85e30f0e1e543908833241e))))) (q (q (q (ReplayFast.packedGroup 6 0x502e2f994098bba1892a03cc4f05922f52a02cbb7059a2daa978d2f11dbe3b641f78ed6a5e34bc41fb83fd20f934be3d98d2e9027204c284851b1751500e1b382ff16e14ffe9ff94018a36147454c53ff952a14845dc53d38db63652012c02527a64ff69f593fb88c24f9a744ce89051a3a1255ac3411569221e74b88871d6d4fe61578a3ca7a71e1c3ca93d2a7ef1e1c3ca9394a2c707e48b153f59c2e2f3c00d848ea7e73f7414b8f44a08b3f6c7a1828b20894fc61478f408d733c441f88f1282271ae40894ea3807a3a8a9f7c5d503fd4fb63b68310a003174c80053eb8f1e1e1c977c6e725dd4fa6837907107e23b5294dd29b21094f469e8908b07da420a9e8c3f307f241f29c1cedf07f6420a9b7cfe5209e0a348505367a08a0a347ed50479fba0a348234b6fa6ce2dba561c78f0f0e2b0a5fcc7b51a4a477a599c34717f129c65388b3290b7216c4208d5a96df41845b74a71869a29c269dc26b1ab5304e304868a979f1e542fd93b519052cb60ee81d512752ca69b393830f62439a518cd3b18260d3455e402588c22ca433c867b274a032c5968079247e28c40128bcf27a2096495dc38324152f3e0128795259928c659493a50cbe1e1c3ca916d0da628c41b1872489473ed42518fae94631e1c32f8b29274a45b41c6879505e619ec33c846111be0be40b4865d0c96198c3ca8111276a11f45e792bb14624dbc5834bcfa6ce0e9c43488c9229e4d2a596cb29019610d4210865d08c21e1c3ca924117a22f3c59693d386c64e529bbc2af04b92f3e9e88261055e026c1c1867b0f2a482c5e793e296530e3432e84610f0e237c31c864b0f3a1e3c3cd845727a62ca4831867d192645f49e8825f02d20d549bb82f8a7cf4aec5188aeb0a2a2c1a9f2c7b5075d4f8e27b8110a7c33d343868f50a29f1ed43444fa1a29e3e829efcc11067e2c129e8c7870f2a0d8c9d142f985f24f429eec3f11ed14f464658adaa70b28c495d8ad6a6ef4d9c9e8866327064e1443487b711921a249bb53d1a6de146c33193850f620ebc43488c90d124f369b88b04a7631e1c3ca93a38db61c8a9cac6db0e494e4e3da86852713470c8ee538597d6328c8a38b5a989702a46254d7b86aa4f246bd4d6f86aa4f240a1936b275a35ba9b7c34d06824dba9c1d36724fa47746515377a6e22c2a9b7c51b15794d9e83081d5039e29fa293c73302ba150c2934b3396660cfc54148b19cfe22c49114c139a76304a5fbcacd067e2fda9a1c55d0ee14c2e03e826080af015c107417b8a9605ea984c1ad0b2147a62ac91e8a59b2eb408852cb859e2f7a8b1d1630055291e0c681ea8227044c2474a3b8aae1dc21efc05707bd28ce021807c93eb28ec4fa834d068e28ca51dca4714060cfc51d52c18d1e2cb2956c51b13fd4a9e2ad849109ad49fe28f8bd4946314845184ac582121342538ca75068229c2558cac506822ac28b1c79d0f36042c9bb513982da458a874c9e30a3a250286fc1f9021e4392831c5b70b7a19f260bc7b107552afe55f834115b12ffe60b8bfe88ff11fc27a506183ba07440eb8a7498f304fc9694af995f2142c290851718f12be69568aef09fa2be27bfc64105053b462a08c4c9ccb396c0884e118bbe4f126ebc5e12789320e2fd83e297df079c2c84bd1835a4c225e7c0691c2d044608892c085f704fc17d4bada7664e8a5b7cad703962ce227fc4ff16cf4aec6eb4b2d8bba4f12595c79d0f1e1e6c3c38e53278a16a433e4b298b6a4f321acc79d0f1e1e6c3c383589543024404781c694d7012c05a4985930a0b0450c4a69801e004406c406380c60f9a51fd0df1d6d28f6320827e921b08d47e382891f7922ee96682850526418c83083f71da1204e5dc85031759144604b81c686b345f4113416994d205a445d8359272a204a1acca6902d222ec3c3851111be10f20b4c51114d205a448682bd117628f45eb8359177928f645d890d057e1e1c28888df02d231542308a378a3e313a518c51d0a2e320a507c021026527de0fb81f913564c344cb49798ab6106a486c8bb02d229a45f7851108c22caa1acc46106b122ee231851194d2144445d8389121a144416082c3140229a445d8a05070e27bc4bc845f13fd25e6288890d0582280c3d28a69117624541bd89f6922b152414e8a3110ba0a544088d92921b29a428888bb13e60b4c543890d218a2aa2486c9f311760e24557890d070e29ba486c0a10a9239fc454880d1b260dec54f48bb9c220b0416b8aa08a2329a448688bb273a4314534890d117624541608511070e283a288c51114d2243445d8915058225e45354a31853a43a43ab49798582298c73f88a710aa0a741bd8a3e922b29a4288890d11764e7451890c514d22fc45f58915070e2cb248ac0a10a9239fc454837b101a364c5e8490d948a248448682c1057e147c22f8a42921b29144908b67148a0b5c486845f17a9243628f89208a2329a40708389148a2484288890d05ae245428f93a0922b25dc4bc8a36921b1444534838912422914070890d0a3e4e22486c90b121a28da288ca690712248452282c1057e144452180e11226245451bcab30da619749854a2d80320f9a288c0e1057e0b044898a45122a2acc369851127a22902490c92114620b5c5ec492185820afc52348bb86b24624534845f06be23da1acc38906b20af43c386630a3e) (ReplayFast.packedGroup 6 0x427c2549086889f4e0c123c3ff07f23b5a11dd051089e091c11d8fbea8a70f8c64194518bfe1e82155c0c50555513e7298620a89b50f4314544ba0ea41e43a8907aa893492415c867b1905511e917802b2332017415c5031845608fc818544583ea0aeaa21c1d9269551060ec90e6a87f07643da8dd521cd0aae333868910760aaa609c7ad182516762f1859d0cc150f612e85f90c4150ee2d98620a69b50ec16b934ca87750ec5204a6785ae299aa1dc2d914a94d369a68c40a8734d1462a51eba3d603a2a1bc5b300c55086a109081213e12ec7d154358b4e16c43305051a0ee41447ec5433a10242542528fa2a85f073405088eaa81b18ec33051bb85be46eaa05c5691b794a1630c86132281065e15f826b0f6a199c0cb82a90332067c9424197907a451442b886306de065c8ee53fd9ab646744478842a7ef185430d9140a3eb334402a41238f6a47d41d4411d8246000c08e53cf8bee18929d6c217035e14b28ead1d51e994dae1a4833d1579088e157822298af1ecc3d48c56966f151c29c8b36a373314c2a18c4c9d4f46e4753535b8c1a1a1a827cf4d0516413a66ec1dd19b946fe16191be8d83190436045cd8bb61732800c64b2001482e37b93cea40b1be49d642f38df20bca86bc6692409159639f85649eb31bfc9b54f578c064d6a3f3c74721ad07ce0f987e69eab3d647ab83ef1ea913e683b920b20dd009627c93f7004a4ff26a6c2971a994ec67cd902da0f23f6414b8f40889f40b41168fe480a717f4227402588c213e40128053071210b49e993b102d21e54a05940d068a4dac088540d8bfa113c9e8540b8f1e1e6c3c38fd920ee04449ff8231204e39a42fe844f1cb550163b58310a7a71a3ca05520b87de41c2828c231204d2c0e1a4834b15dd2746387871121452506009801b010113e623184f88da71b4c4e889408da71b4c49d850d13951b4e28f8505126d13e65818053004a0e2436d86e715f21b6c36986e506ce050c27c822328092ca62f985e10c492c0e5818b2927a60e240128bd7281a4142581c02500a61e3c3c38b290706032ca17867505fe0c2c3cd92970502482c5088e6906260d5c31490dd160550be0218d052721506ea0d84af09623ea2581cfa7214241b458190a4a85b005400e8080a857017c952541780be385a8cac5f30cf9441e88391950962125c7dc5255a4aa320261ecc3f166a14f461e422380ba088a8c3c1b50a6122862a68873914221ca7d0d4171f42461aa10d4211f5212d47cf5421897212dc8435415858a0b7c5f05089a13642241f7908095872b0c870405380a619c4a06869127a6501e5089051a1ba4142a02c79527eb0bfc19c5355819603e281dd42126aa0924117903aa7d717f41104c498a0e312292ad25515da4d8e27d8af6a4ab144c9b151b9a80e0b1416f8be89f971ecc8dc86889f8b3f14a0a4ea7a80a2e326feca97151a0b3454349698a022ea2341c7b30d061632360c5fd24a9014e23080530d824fdc4b44ac39f960a3c787496980a6009431481691bf91b0602993f7004a4ffa029c025281a3a9c56186c112d217cc31280530bc216ac9f584570ac24fd4a12d33d052e3a2c1fd8f4292d33a9c1c186c1158650344b4864127a60a0433d80191c2e10aca1292f092d33a9c360940d14224372360c3891d4e5034360896905a2440416a919f80e62b624b4cea7285a1b6c18582ff0e061d3c77090a520da3e9c35180fd233d1b06a068ea7285a1b6c18590cf07061c0c56180250e9e50bca1580e117ae28448808969054219d433c867b274a0a04312916d003246dc215869d1c2e08342e786c0a85750ac77085f30c4a1784a18c3fb210950be2fe8de7055e2844828542d9d4e2b0c012862902d250ae77090a108560ff48425429a8563fcca148eb6a85750aca14822d1d8550ae775822f206550a612282391f8d43867f98f5b0516415a86ed0dd051a4382828cf4f1fce0a2c8285425a2020a4c14a9424a7a70e0c923533b9dc209247f34e899d120a3c14b8ea89d4f2ca43ca802528164f4c0b487870ede2fbc99d8ea727fd2ca62308795004a502c9e9838d071210b40b4864b0ede1dac18584db16514e1626d93e6a67710b4012940b0bfa4cec978534ba8524772863d07720de0ff476a4f27896a0f2a414ce9107de3a52360c29103fe2074411882911863c9c36083fd07e2431a594c66326964e145949429a386453a8cfc4b321da467c3615427893612b48644fb5896612ac24c8fb4a84b3c441fe8f1aa8433afc75982311de550767868f8102ee3f8a9cccf1b045e3ca281ac245045e40d2743ce8704623a5211ecf1b047a3c229aad011047a3f0a805d00b1f12129c80a4fc5a72e4e649aa4ee996d22e1c1668ba2939f24fc4e7850713bd3b061228eba9d4f3f147608eb51d4e08ec7564ec19dd2091c1168ec09dd350747744fc5a842094411c82451f89508e11c8fbea84350847e0823d1fe15086124822f206117362e985cd202d42f62e785d50bb642f2111c5fd0445507e85284bb1f4d50761188ebca2b345642ec85db210d506e84384b31f3d50568c68edf282a3aaa8c6d41b231a3efaa0dc249045e40b26fed2d71bfa506676f82471d55505e8c384a7097641faa0ac24904623aeaa09c6a10d8d5046770940f9d560a34762540d886a1e3c3c3846127d610cc3b886db27cd)) (q (ReplayFast.packedGroup 6 0x9de13b867523b142f62898c9088ff1bcc23f4fff8f2a1e1c39445cda17a17347ff85c91ff91b5e36586d70b8950e67269272a68b1f14a5c4a67a8724d14533503f94aa2e8c16e8c4085c30b841718b86a02f3ecc2558fae9f8f405c11b82431f8d405e80b822b207d53362b984daa82b1bcc27a42c9a82a2f4c1648c40a9970ae429694c981c24f2aa62c63f2989531e11b8f1aa54f2b447e082371fe140c695384da95a3090c818419d833a2b42a62c7dd04fa025415c54c39eae43ac8d9911b07d545868b0811ca983032c15c548583a214f42c653818c7e36ba8aec65d0f76468a342d15d0d092dc637f8b708ad315a43de8590a5ef1864a3252c7912a018487c4007800e046a8f5c1d9014247aa475c54311d5450e25a91129617450c58592c705b6280a963d1431616007c96352318b0e48c28a1d14315b60b5c2318a02a2870e248a152238b6616ac3135143a2862b6c91182d71405488e91184631615488e9639143a286007c5015143a4462c1c8a183871505450e58781751cfe450c5878a830a92036c8b58d9306f62b32943c6b305f9488e2308a0305b6117c58551fb85c64d2a7e5c64f1f952b1e35080ff25ed0dce1b982fc92672ffc5854815808a5212071c0e3033203a21cac395026e205241fc4ad09563ea241dc105197208d46b448398f5605742a18bf48ef302ec91d41a5a3be056c943419d833a27ec3bc8a9105a60e1c53c80a1107e2bac0e6807101d21fdc4558e7f03491de641d8aed10722bbc3bc86b7086a2b1a3bcc19d13f624d4499883915de20ec5768779154a0b041c38a790142187c41f8aeb0cde4e0456f927715e21b5c3658ab2958f06744fd8935126620e4577883b15da1de455282c1070e29e4050883f15d61adc32e843115e215247a54779890206cc1b2861f0f8a0e6433891a3275a196c32a821528ca1714a38872286db1de41b6483f83d220e496f8aee907706744fd838714f2028441c8aef039a0e24578864f24062bac0f4848123f62a4241cc8390e064f9a41cc19d13f620e457682db070e29e405081cd08a62b7c05d866501ca1fec60948398e061e9622f93e68c170b0405c80e4833b007c0ce8aa504d60dec5634511a86a45ba153c1e525bd06760f2819d227e0e2457882a7033a0e1c53c8aef0f4a0d4c1bd8ac72446215447087570c9e2bb41dbc7c926050c9614c88390d0906760ce81a587122bc20cec19d15da0694161801f15490a9e1c3832514f1069655b819d15da0694548864f0f4e079496f801f15de2a9430582030cce0a9c41d8684864b15242308aea834b193c1c38a790f4e007c46f8aa50f96199c575837b0a920694563419d8f92237c19287c926060cec55b81e515224b7c1bd801f15de2b1c55286ed04060672192c7c9003e237c55282bd1521067639a826b033a067c0d1836f076e0c92152c27b012a14420cec26b0e6a0a9441f883d10a2215c0ce8324a97f0d4c7ac54bd845a08bc76a4ec19d82409aa5dc6db0e4d52e61ad86f50e5148360e6920c9b230b146c854b78c2e18742e254b58b6e16bc310511f8696447aa59cb0b06923152a58c5b10b52188aa57c5b70b5e188aa22c5b10b52188285bc1f7288938e672d8f571eb137861cf87c70ce21e826e2c61f0f820d743944d758dea0cd2683cab30d35333e6ba8e391bc20a541448ccf1a0d35d66f092f91b8a0a146ba4fb188924b1224dcfb10962126c85b54ad83aa07644ff4d91867a080c8134817902e364273bc5870b1248f26fbc2591131205e73b8df70522205a5a7c5d9169e504a73bce77052637daa55c79b0f1210b434d54638f560b643279463024552a636c8d94a94f1a8423b54a58f921a6aa51c1ad2279528637984f08dbb1b7436685c4a7bf0e7c33c87a0a4a70c1c88d523d8bee0f8a0b7c56124b505ae0b7816a8833527c2e284190a6539ae73584a51c751bde2fb9310890b4f7c627417b8a96494c0bd416b82d600aa209d49f090a1714209841a890b121437b93b492f3104c4bc4c598ace31621d5d23d075548060b89200a93f1d0c3a385c4a93b00540138132941f0044507549b8bea1bdc2e25499809a525e26290f4a92352446bb5495808a48aa31bc04b21e902362c0857d011a18dc206549385223802a43c405290e523aa2dc7c128b552461488de2a91b16042be948ca91f15f42bd87510a9910162c0857d0c5e1012a46c089080d522e0bb854ea913101ca43c853113d5216084802aa75318bc205486f83ba21ba86ac39d0dea1e8282dc2d7288124e627589389d6301a475850598c32184c2e24fd58de61c8a764cfd505220a1479e4eb5a1aa089a757d05920b60fdc764420d9d5e08349d44eb18c060f9a757ceb51d5e0fbc75854838df613da937c37724dd5206338852d28ef51dc15a547f8b6216a4313547d87da3b62a3dc2b521f2034c11254798032033c112852c8d6b1ad435887a0a8ef033c1405475a2ea17dc03180690a5951ce2fc8224a8e31aac35487a0a8df095c5b9546d839a02840be51e585ba07648f2546b824a04ac8cc51b1818a46c2a34c669040623c2a33c5dd0c41519637886ef0b89518e3bd8752a8c31f141b09182a8bf19943444a8983b22a22a2ec3571eb1516e379872095132a2407354598f8a4c0aa2bc7b90ee1515637984f6a707169c2d593b52392123c00d83e6a0a3) (q (ReplayFast.packedGroup 6 0x25341b689770eb620344328dc108c6261a3adc015004603a405a84611306253421a809d1a9e260439f81710ac225d46c9854712fa1b9c3ad877081d30e341b689770162242c16b818f086a02744b1898b0f56416c43587f912e6260c295897b08aa0db44bb87ab1216416c43488c910d61fe416b81f903ea261c32791311f4e3f9c817906d01d21a1c117814b239525ce4b1836d12ee117c229898712f6193c014496386da25dc0ea892a91d7262c4c08023002a23ac327898712c6118c05a496393020db44bb80b108be242c4c182d70a76473a475c36d12ee1eac21a809d003a0054475894d0162242c16b892b00fa498a403c46112150db6495836d12c6201c4c4835f0a3e46244c1480786da258c241890b03ea34944c393b312e607e42d780230b7a0054403838928c2262c330894d016a193c0508f2b062a3d4a403c1f506da258c692898709060d942d780230b7a07dc00a838928c2262c33080b529ed0db649593b312e604dc1b6837b12ea07d41a18e8929460e24a30898b129a3fd47c893a3206a04548fd88069f234ecc4b9892b06863fd4a30894d0712262c09b837b12ea07d418786e112fa045c2a58f91045e201a7fad461129a24ac1b68ff5061e1b847c1811712f9528e1b08e88a7670d4c0fc81f506660cc43c294a2a31f1e9c327875286db0db41c3894c86db463c1c4898a86470db4191518f82ea0dec4ba81f9003a008c0fa80151d1224ac0e593b3022a0d8423c897323f6463c40888e92662261c69283b712c6242c05a807b068602840368e8ca7671af41b093a383f20c42998c7a729f53a26744892aa3f714dc2a48dbd13053a262908988900f072c403918e82e305c4744475b88c2260c3dc89890a3e24aa1d4c7ab05a20ea23acc75b0ee61d628c1c365010543462fc825922fd42e632288a4a16b4cc4079911500b60164890505f907e3e8a81fc7950f0e1c827d7c6f10c093cce023807e9e5f005c3a2874920b1126625784992169125625584a9092a42e2760c5410a96151c64f4e8983f207dc3a5837885c3073c0e6891285bf40fc17082df143134de3da8d369a4b0d9430f825e93cb02e416080e693a721a41d349cd84b218924e2c45108cd26fe30392f092af349487349438f724e8a49ec0a1126f09ac7974935a97a3b02443ce89110d16fe1fe905e8b771bd419b45b590e244421e3cf33078d16b68218fd9051a41e21e3d0431fb20a2c7a043c38f92460a00bc3c3078e271400b93b309e61e140d6859112790f063e18590805319948fd4017938a16fc2d685bb0b6a279449a8937139a005c58b94f913a614644df4017938a0f041e3801709a20c3c2694017926a255c2dd85b50b5a16fc49b89c500520f0400b83c7137e04cc08b90d11f5e12547d64935938a250ca7a89349287142c284894293cb16fc2d685bb0b6a140ca8449c98c3e098a4e2c9c50a0627144f2950a819b033422849c5938a159c4f29507139927164e295010b7e16b42dd85b5139253c4a8689be9393272428a89e513a52716a7789c4aa270f6486b551184fe501aa87c7b5059a1a2aa80c567126b142c27e893493cb24f44f285672a1e24d24f2d4f10ace543ca80493da9e224f428e852113c924f6a78893d0a36250aa87c51729e214544a1550d8a2e24daa85c5bf0b5a16ec2da95098a3a24daa83c50b127927264e4852112695416117822b1da5540e16b80a117e9540629089c8a673176c99c44798dea0cca206c57f0afa11e2006c00d11121032a7fc36304b9371637a8dc4a72b1e343c187248b331ee49ca40578be2015a18ec599063947ae16b91eaa1bb0a5404e823b8c964372119c233047553f605a940699d7074c675539986520892675c06d19d508f611e82492731203e4078d4ea9f7193c3ab54f987820f1c09784d2a9ef193c87054f587820f1c37084d0a4ef028493b54f387121982a78c6f3276553be2878517127953b613594eb8a56481c6ad54e981ae20baa73c35b0dea0cd40d6913ea9cb169c2d986131a0d5356a6a8a1ea9c71f241d9913ca9c3115475847af86ae1ebaa6fc51d153547be02f8b6b1c2f465c70b82b89f8f178ca684f2983ca44fa5b5c4571d6108de11b8eb108ae020a568c1d703ba2b62534c6df0e4d08de11b805f232e385c15c80cb010508de11b80828c1f1ad4247445d889a29a219cc2ef067108de22e858b15a24ffc02f92970e5647bc7ab82371e5111962ff86ff262108de1488287052a08dc7e3445d80be4a5c39591ef15a23d5c22e8f2908ae0f9c2d8827f08c20af4148828717d6183c7e8445d88ca116c22e8b6a88cb11942318b6a88cb4a5c02f83e70b6209fc2d38ad10e563d5c23294d307125376330940696d72edc1618b6a9ff7074429e8ffaa3df2b44314845d25892b465688ea788ae4b12568c0f725be2b426fec54903a247ba568cad108c611846fe8ea6a9b7115c67354d9a86a531e22b923ea54f17fc3799310850719141bb828295a303cc7ab94c71e5108ce5688233254d531e1488287052a3f1c94b8237a5023ef411b8fd09e533ca411594c69e533ca41218f089bfb14746fe54d78c7218ec3d054d3a9a62f5aa6ac2d71719534e3f8816929810b7e16f8a40a9a345b42e2863f21f1204e95e82d51025533e31c863f23b152e616882d9176d0ece93783b30f41312656c8c49189d) (ReplayFast.packedGroup 6 0x49f48e7886b0a6e151429d888f138e27648ce8167080214bc23d89ce933f03a41c58385135e267c93e826b1a9144ee07489230bb6277c4dd913b24ee27aca3489af294749f443587f9111e226ca35c3f521ad51a6074837f133e47e605094eca277248c50bc2c101d1176e07485db08be248c8fc82c113d6248c4ae81cd01d244ec4ec8171133e1cd40ad80a1242e285c305513b9246257407480b902ba1ccc2a1913b135e1eaca28513b81d20dec4cf80a1242e44ec42e51f988be248c2ed895d039a26ec07482c10142182c3f991451ab609ac1c1899e92570fb47b445db88be248c4dd8387135e24ac04e85da925703a422f8923058224fc00e85af0b7a07dc00a94070cc20e144cf807d04d601bc7624123813a03a4091892313760b042ed89af06fa267c1358d5b10861fe449f81d30c15176e07480b9058247e416587ab0fe627ac8a283851ab609ac4cf4123813a03a4161946b02460e142ed91990f6a23148919145122e34ec48845db870a03a416189a5132e51a4135856508024ff2091c0e9013a51ac161818f032616bc2de81750cc210bc09180b9247626944da87a71255048e0748667058607e40fa89271226193c091906d213a42148178fa71fce03f425b85db045a3382a35c0e906fa0e2ca358927293f46fc488546b87160df490481d328d5526e8df899ca8d703a44a391bf12594826074860b24121fe44d188cd21c551a6074891313563a244cb51858ac6059c8c24e0d8bba1982033c0671c1950be2a1942ea8cb0b649a5545181420b5c8fc544783be02c42ba943fa46e0652a13c0990c8e09fa5cac453172946160ef9184a7ef2dcc29651ad840245f42fc91f4a20716142b0910916f61e822aec47b24e21574881444582ba46b444b8444a76f29d459c851f16794ece34d93a38f2a1e1c391448d89821232479c5c511e618829cfc5530b2206b493853978bf207d42ef8719221251c49bfc6450b8927362fc89cc8bf717eca284017802e53427e3c0171f8d1b5e00b86d6a687005ca72525f802e497a97bc01725ed205600b8814a667005ca5b46dd802e1b72209c0170825106600b8418a617005ca4f52d3802e526a683c0171a0d05ae00b816aa533005ca2340ad802e02b291bc017246d4a1600b93f6a4c7005c9425245802e519291cc01728d5416600b9058a2c7005c8b14c4b802e312a6bdc0171af535be00b8d6ea273005c89c522f802e48e263cc01718f1437e00b90de9ba7005c6e94c93802e324a600c0171801486600b92d282c3005c0b05135802e44d28b6c01722d947ee00b9244a23b005c88e4ab3802e2aca894c0172251454e00b9152a293005c8a45141802e450209dc017027543be00b90eea1cb005c872402b802e00aa2e2c0170b89214690c87588647219c431885110aa0c8a80dd37f26653df67be901aa3e70abc5084f6385220a4c7b14f7d85220a4c7be490183ea47cc7e248ff83f207d41ab847883e703f435181f291f723ec47f883912012b0e0fb8ac2927324e48ba51f3845250b2420c22910814796171943ea3971eaca204499895612628ccc6672a1d463611594bca29f1cfc9a15143817647927e4c2c728d10bee2e082fa99831bbc7e4483b998220ea1b9c10f06e544c639f939ea16f175c8a1505b83ba52b26f0c5831bc1315e3db8c569c47388c0744e6f9cde03a281ac09324dd3fd600b82a101d24662538c3a114e10bee37c82fa9f6f16cc7db4fc98b664eda48ac7a912293e4625994269ea74e5c8c64f25926a3efc7ec82391d553c3e09781949d1b1974a0349a99f9226a480e4e8982be47ca743c1f71f91370600e81f5002a4c2a420c01d03ea005403d8fc48f03199c69b431f908621040d4831f0f0134964cb815b12a12cb607482bf0582244a544c4550cc1270e544854913852a264ac853b12b5270e2a189d6931b26344e089a091e31cb4399873513ed0c86431914510d60e5c05c81d911e20c840d449c183f207d41ae8478935308bc4c5c07b1d8926267eb807b2a09261e59689ad03ae24ba342c7a70d09260e22c89ea858b0b140e7921c8d0b1a14936497d929e0284488436d8b5e16dc31240e981d207d40fb929d06d91b4e2e081f90b5e16f40fa85b716e225f41ab86d292fb07e40fa8b710b8216bc2de85b708f21b4a403c02303ee0054a7e44e589ca246a1b6c0e9100e0db44be846693030d54198497d83ea07dc897497b8f56416a4bbc92f0a0e26a24bac0bb151125562a491ce82cb07e40fb81648a8325544eb895b0a82270a4aac97512b214e44aa49758a7a151c4e0497383aa0d2469b494d80e201cc482492b8cca1de44da892f0c9e4a6211ec23d1d0e3a12485cf251e1e08bc746402983b200a2403c0d70cf642da1b6c0e9245e07d40fb82b3035e1e1c1b685908eb716bc2de866086db10cc0fb8431280d03a6074875b129a201c1b6897708c6117c22a890b130625ec05087b7017647e2074c75b129a201c074836d12ee07dc4c38dc110d22324495897b0cca453c4b1c64b280d24ae1b689770eb625344c3880701d224ac22b890a9257370443488c90f6a07dc8f583ff280e192c343475b871a1d6a475c25b0c49201e3ad80e906da25dc0fb82d9142219744c3475b8eb6260c28e892a8eb7262c4b9880681d3258c1b680e90eb623ac0b8838e8eb7005401180e9016a)))) (q (q (ReplayFast.packedGroup 6 0x47721b5c0e9017214ac1b5857b0efa279c8af898286d703a41cb81f903ea06a409a836b13022652295c0e904d6210c42e852585521dec90b436b826e251a101c54104062cb400e81f5002a0d7c42c420380ae03a422a845306d6248c48f866704060774327934a86d71d3c29281db03b207341b5852a8a4b03a405c874f0b5e16f40fb855713be1ea433085c112ba0e1c4d785252245170605090f28aaf16bc2de874f0cc21e9c07481f70c9e14948fe454180ae03a448480b91c46155c4b8892903a6150407387f908aa2334871896c8aaf388c48480e9004607dc00a8383071a259405a893d129515064a6890900de24a2295c1d3125d139639f935688db1bcc39244458cc2201a1c5c1f504c21c7412e416582ca03a21b5c38b13bd0c863d9868a8247150c22240578246015c2c5846c859f11ec279420381d2244c27289071cfe22ac46490e282cb21ac43487f91192226c1ff919882470dac0b280e90642015c16782030cce048c4a889610c9e510a091c16501d20c8402b82cf0cfe00742d785bd0b6e07dc00a8661280e048c217807d07ce26fa1b5c1650406015c1b5838b81d2279c4ad837d29350dae0b2805706d60df40f48057003a005403e867f01d216bc2db838b0c4a21044b891bf12c90e2e2d781f50b6e0984240862086d719fc2d780230b7a07dc00a80b529b90596074832100ae080c0b2838b06fe256c4a78e8906d625620b2c0e9064202e402b82cf0cce07dc0b289a52886437491d4525813a501a0b2c32100ae080c0b291e512a105963a780e900ae0b3c8f281648643080c02b867f01d2241c48b891f0642249c1c5838512de0594488826b032e4ff43968739080247a448e43218cfe13944b7832089cb03a41be949e864303a433389130c9e4d2c0ea89048407015c1018321122e247c488815b01d20b0c8df826b124e356c41e914510ae218c1b791df0e72244c48e836b8aae36f2190c20300ae073419080a124110c8602b820306420dac3df801d0b6e0f9c1cc81cd01d202e416782a10cfe418c33385c101424834305899d13321fcc3fc8583111623348e38c1313362684a0586f30f421cfc8e4436b81d248344cb432181d202e43da94508407015c101832101d202e4050923b07060dec4da432182ea19fc074802303ee0054493837f016a25bc489823b228d080e0b88057040603a402b8667059e02e492c42038f4e03a448e87330a86193c8d590e280af03a419080b90406015c4cf85db09ca14940ed836b12a62544160927d10d61fe4447946b01cd0dae0ed80e906d60b04050860b0fee22ac4348e7f24fa26d44cb874113ed149607480b9133a256c4d680a102e20734a28860b13ae1e8c3d587b10fea05744f389e3101a1d040be865d0a6e150436c877089cb0c8410180570bb603a4272899d12b602840b8837f039a182c4eb89e70fea05744e184e7901a51b2272c02300ae005405a80e90642080c0fb81db09ca253c160817106fe25644b0823b23c513960ed80e906d6028430587f7115639fc2728389134513960b8837f13b50dae0ed80e90142203c30543218406015c2ed8907123e24440b8891d0a7a0dec59691cf1225080e02b899f004607dc00a80b50406388c50886951b81080e0118057002a02d42ed80e909ca0dac190820312b60a76135885b0539080e074826b01d2356c101884289cb015c2ed80e9120e245c48f81d102b609ac9fe8d5b0802210c41e88ad111e443442b90d7242e1dcc39687390b1a247429b854709ce106c48c847b12350dae02b85db01d20dac4dc895b04d607340508d5b240e182a1b5c0e90172008c02b8015016a0dac2728953134a1edca2844e581d209aca758d5b014245148eb895086d703a41c4832123f22582190c0e903ee24f44a94057870e015a101c0e903b61fe4447946b22b5015e4dd899f0bb603a402b8917123e244c2c086690f6e49f48e7886b10c614dc447919d21ae100410189270a8a14ec48c891d02ce05c4297891108f61394959420381d20e142b2891119ba247202bc0e900ae059410189e713720e144ce826b27fa356c200883d0aca215c94689d6840703a40fb87b7224602741018e8d1379080ea5180e882cb03a44d289b5070a265c13593fd1ab6100441e856510ae4a344d5405783f207d40b2820300ae263c5b8897680af1ea407481f903ea49f48e7912310d6218c29d87f9111e451444d805713222dc44988507136d015e04e80e903ea07dc8ce90d71ab646c498788890fc2015c7a9831f8d2a501a101c0e903f207d44d689b913261eac5b89441139621ac447951282cb03a41cb8203135a26e43d585810cd2448ca20886b10c621943fc888f228a234c44d919d1ab63f24035896b063e26740b281710e5a275c14788b724da1494190431f83ea4acc37689e30c3e0982101c0e9040649f443587f9111e226ca35851d1261080e0ed80e9134a080c4cb81711356213c8f188a7115645143fb8d5b051e14aa101c0e90cd223c43d481db0af602e41cb81f903ea07dc42289b3134e259c1018fc9203a40941b5831e908b03a433488f10f5215ec1cb86ed11da211469d49a78f52076c0fc861f138e16342a289a7025e0d8c3708310938f07d445587f72716456a4ddc3871659267e2ed80e9124644ec4ae82c1133e0e1c4d7499f93be26ec4cf89eb01d2) (ReplayFast.packedGroup 6 0xba40ca80b30f121e5c381872104e234b46ae85d909560bb436288d510ee40dc97a8d3e84e31e243cb87210e0605d42568303062a367c01e8121100221d418b82711c810c5e3c487970e4214dc0dd81b305d2065405992f4862b0c0c2568537037606cc174819502ea0bb418a812121da00fc01e8cbd25a235e218ac801100621d446a91110d8a217c2ec89451b350c0e2c3858501f6122c68542ed8d3a1a8435184891c290bae2c1858709fd0b9e3c485830b0e1e5c17342e98f12160c2c3879706160c3c173c72509fd0b861c880bb12f6076440542cb859a4d2a163cced1be10b166c285231b150aa60ee94648537136c35284d084db161c2c285231139083e2e585cf1b3d08162b986d916f5080e2b78b1683db1e543c386770ce6068e08c872482fb0c3492941718caa196c2e241658b0a009436d87b90e7e1dc43d081578cae197c9224135808646f208cc6df0d9e1712060cf571cb502f60c6808480f7097c04140578bae12d43a884bf11c900360ab807b018200341bd892c801b02f402b85af0b7a07dc006809d1512501a006c1a301d209b403d8157001a04d416380bd02ca05c408c817c834700340748135058e08a40fc801d03ea00544c4902482fb01ec0ab800d01d204d4163802303ea07dc00a817d016a0e04496417d9e1a3c8c77e822d06160f1a0b8c07b02ae00340748135058e008c0fa81f7002a24b41c080b51e1a3c8c7a8822d061a0f1a08cc0fd001a03a409a82c7004607b40fa80150d460bb4425884d100605c405a819302ea046408e81fb09723f8a0b8cf0d1e4607f4102881a82cb23f44818171070223ea03dc157001a03a409a82c7045207e400e81f503ee0054036807b1d8a3b4c7558ebb04da24d40fe828d05160814186830b1dc23a2c7718e9f085207cc1de8eda82af00340748135058e08a400e81f7002a055c135898a82af03a416381f702ae08bc8d4415781d207d40fb826b203904d606080bd124e00341148e2301d2008c0fb801504d624440b8838106f6247448380b512261ccc2a1823b0589030600682291c4600740fa81f7002a26a205ec00d0452388c05e800d045203a400e81f503ee00541c1838d026a253a05ec00d0452008c0fa801502ea0e241c18e23016a0b8405e815b1a4a24444be80c124f63c8c3fb822d13a502f6006822901d200740fa81f7002a0e0c71180bd122204d613589a8817b0e241c180bd0ff2008c0ba8015016a00341148e2301d207dc49e80c181d202e40118175002a02d400682291c4607d44be927b158208bc79140bd804605d400a80b5001a08a471180e903ea21ac05e80b924f602842958f23132e08b41d340bd90d6217400682291c4603a448980bd12210036074820302ae249c1c48383071a244c4888907039e056c596800d10ba21ac05ed1c5242d00360ab8203124e0e0c48881f903ea204405e800d05ce243c5b888ff123624142868924817b055c101892707122cb40748383122209ac0fc81f7208100360f681570406249c1c6890703ee07e447c8023002a02d41c48913039e03a41c1891104d6056c09a80c1017a00340b280a30fb6212c41687cf103a07d40be81a3263a07fc2cb82eb041e438418a9022841f055c101892707122cb40748383122209ac0fb876b20a5068e0ab8203124e0e2459680e9070624441358e8682fb07d40fb864b052e3ef456183150606083a0b2cf0b1e6205e408a803d01fa50143e78f3b103a4fba006c0e9026a02f406081a302ae080c4938389165a0e3448383831222056c1358913039e008c00a80b511f215040f681f706760c341aa83a7121e2194191883505ce0ba40068f0b02fa05e479e829b007a1f5c866400d82ae080c493838312220e34483815b01d20e2448981cf165a0cec1d3886310aa485c39b928d123a15041aa890f026a068c19182e7017a030413588f900ae11040f681f7014600342079048826b055c101892707122cb41c68907070624440ad80e904d6244c0e78541072e14ac09a833b06aa0e9c482890f10c604dc8a281a90efe0aa209ac1570406249c1c68907070624440ad8389165a14ac074826b1226073c1cb81f903ea07dc09a890f02ca407c6df9055063206a20b2c0e9072e07d40fb816503520c6c18b902082cb07d40fb8da3062a370a09ac1570406249c1c68907070624440ad8389165a14ac48981cf01d20e5c0fc81f516e20cc448d81350afe06a20abca1701d202e42a08057004600540b2838907060e3405a84450596253c135836b2882218c8a2885505524a343bd8959242e055c73e436b871a1ed43d8895d12be0d8c30f94ba859715040b2838907060e340118015016a11141b58a1708b2155c165886a8aaf51041d387b1131a0cfc49642cb814203a43fc82ca88b302840b2838d0046005405a8a1701d207dc49b444586d6285c07480b9072e07e40fa81f71a4a25444cb80a104d614ac67c8f311e4206a418d81351302263a1b5c1d9039a25420b2c20302ca07640e689b5070e25820b2c203142e150402b85af0b7a05944d1817107020dec22289db12c20574050857d136a03a405c839706d62b04035845910d620440d48179028e251a22cc1f528820e9c3d8833b139227b21b5c9db12c202843fa880d1a9e11644f341658406285c2a0805706d6056c4b0838708aa26d450b89eb02ca)) (q (ReplayFast.packedGroup 6 0xd5c868842d07ea33a43a88ce4838b021c06185370f221e243cb830d0616136c1e682890ee219740e28d9506c6081e2fc8624838b0c2c29b80c3061a136c1e6808728de0fcc02a41b3838a081c6bc8d9f085a366c3a881c5040e35e404381b31a5a030c29b84d51b3a35c407e8d9f041e0f3c3c887890ee2366c10490cd06c62354682880321da32f2103c08704020fb42c941c5810e047e100879f0f221e2408f41b3810e08042c9844707ea32f208fd1ad23ea177c38e9294810f047c0e284cd1afe021c1f68d78810f047c0e284cd1afe021c2708d8b07e6015420e871d036636120e2c11f010e160c2c38cbd02221c741ff8054823f047c02a80870e3a06ee2c18587022106ce2c185870b0a137c291826d0a36322a08fc087038a047c27083f307fe081c3f581b3083a1f620d9c42d085e148c0d984cd1ca20a5c68741b38a6e06ec08a81b3032a1614658817714f9081e2c185870b0a14742858c8b040e3924291841d1c89081e2668d970296081a08fccd10462173c06184930c22047a0e2c607010e030c20184cf07f2047e1f985870b1238a41ff8ce7199902fe29d8b1c810f02fc043811f058a17740618537053616cc21a81c50366118c47580f8858b0b142c1858908cd0b160438695017d081e66d852319a9047e2168087817e161c2c482c5010e48f472a4087858a047c04387890f2214dc3b880bf0186124c2ec82eb05da39dc6a28e5108de1d4472486a1040e1afc468885311220c04722852306074ea400494a6860310e42138dcb051e343a176c5870b1248f471442eb858a02fc2c3858905d61d4491e8e5085d7047c2ec80c3092640dc43a88c307920b1405f853705d213442c385891b3a48f470942e98bb21dd2162c11f010e0b1417582e90776030c29b829b0d3a0bb42f88db31b56010402b42ed8bb207bc061849305da40dc71e86c711a222cc31786311c5a10e46e342ed8bb212fa174c087023e0b141dd81ef0186124c29b8db51d0239042f89001206e21c414d869d05d10bae04382eb06163572175c0870ea20c2c6ac42e9916618bc3188d34858b0b146ac846f1cda137c174841d11190b163c487910a6e1dc41628d5d08de39c426f82e90a46107472f42e98b06161c2c282c79916147457942c58ea20a262c185870512325428e8afa8513160c2c4850307b231ba104c2070b06161c64c8503194d081e28d85830b0e142464a411f810e1e243c885370ee202fc2c385851b3e366c6968751023e39dc6bf83ed1af211bc6c582c509be323a08fcd9b0872359c1448d6c810f021c6cf8d631b3617440f8811f041e081c6c284391ace365c6bf83bb0be2206443b828f222233c42138d78840f367c10781f11b360824103420f8d421a8c1818d8a8413161c2c485eb0be20f8c6bf4207877a047c6cf85d111664c9a08fc62f0c62361421c8d66810f021c2ea85d91d01021e0438e8105263822043c115018614dc043846909a9021e0438cbf1b65021e08a80c30a6e136c3c487910a6e1dc405f820f0456380c04390cd0d460a5c2178d151b3a340a043c22b022a030c29b808709aa36746ee4087807a0a3446a880311a2211c3a881ef0186124c07e86a31a3a047c104820705d21f3c04382c685d3160c2c389d50a0e27a2163c5850b1222cc4bf862d0c5e0f146e7420f81860f3401e849303fe208c41088c3117e0b1c3a8820f01fa1a8c9768d130d890b1e06184930f36071436386c90b421a8c381820f0ca20a4c146867f0c4216c415c8ddd145236ea107c5870b0a386c6768e6c817f01541078dad018614dc3cd81c505720bac16382e905da0c046bc8cf1017e045447184d9060736746b84301852220da176c0550186124c18042e99b5a07143cd82b905d60b1c02a820f0186124c17682e9060335b46f282310c210bb63cd878925f90ba66d68055038a1e6c15c82eb058e0ba41fc8d7885d336b40e2879b05720bac1638055086a160c2c4846701e60a4c1748ce4858f10bc02a820f0186124c2c3858505da35b467f8231017e05dc67080fd01fe0b1c6ee42eda956015429b81b303760bb405f8177022a0654148842d0a6e1e443c487711b361a043a88b6085db14dc3c881c50f12160c2c381b30b1210b423387711a4603e43408751099a325c63883d91a1d0bae7048d9f05220a146938dd905264a0c74042e987fa38f2138c3012671030e13880c30db60baa138c7890f2214dc06182e90ee1030e06182ed04e211aa176c5830b0a3b0417685390a7e2d72176c5850b063b045ab854516a50ba6174831505da33cc2558d5d096e0c0a18ac49f093a0c0e2168e4085db39c425a842d1c610ba632580c30b0616142c4827108d619741748b49167e2d2c33282a9071230f2174c2e90a7a16142c382ec85d3192c061827108d6160c32e8c810b12160c62d8665071230fc16c91f684e3030c2c1858504e22d1c5a442718b0616142a4854318f907062818b44827302ec332864f22c9030e174827119ea04e425680c28273160c2c38585038204e463e82ed98e6141c57441c1871a160c2c38c85229631ea09cc271038206cc1868797060e0cd41c083870a6e06ec17481950162160c2c385790b1214ec5298c3f183a316c63a8c0715d6074c1c887ab05ae51040af80bb0272202a173c5d7234a40da138c2e705fe0bac29b81bb0366) (q (ReplayFast.packedGroup 6 0x10bc2f086210b62284ca0347d99e324a8c7f147d783e20cec916453182d614c23e7c761084d1ec601283188f5351641db86288f43025c86f479f9b4a0c423cdca71276d1e5e5ff8abf12650b3616693928e7330e419f8c0483e307c4399c25b0ced1b16823908c89bf3f8c826828d213911c62178f9a8477176489241f1885e10b49d84039807208ec33b825b085e10b47cd4039885a4b4439984cf047600e42178f7c807310b426f81f125a21ccc26284cb047619dc1148493258a00e414885d9052610bc7b884710e1e1a8446d44718b2a3dc42918470807300e421785f185263daa01cc5d9007207fc41188c30e1e1b1436486a121821d4486144df83e208ec20e842d052210bc1498f6c88e31a8426f84708b2b0a447bb41f183e210bc11d842d083a3c5414a900883e310bc9688733098a132c33b825909264b1439c85951e323c2478b8f1303e217c4181842d1e391656399873925a21314265823b09264b1421692a30b2a401c801870f0c5e1a8442f887b0f2516562ca82952019165635085230e1e137c2ca88db08e11ce696884cf047610b47be4733847610bc21686739e0e3bec14a8f8a8b2b148c2ca85970f26212423843bda1de13ca163c10b038d08ee33b823b04b2096c96292d1085e10ac216841d08c2118c39c87370926178426287330c2e4e5420d8773077a19cc84b908d2126427426f8523058d19ce3398791852e3d423c4c7990f161c921decfdd1f7e17c41de4673852e3d1c7a28f231e9617c433947738de64ed2399c621022217d4278423b8e66117c11d4733a5a24b1433b841d085a10ac217825908ce187c39b84cf09261ccc7df8f81098a0ef42f88fdc8e67011c39984c50ee51dd67a8829721491dce03e811100b613ca11dc677258a011c03e805b22321bac968800d04b2096c11d842d083a10bc2f087730c2e515436e81ef8c5a16e437085670b2206ac00d8493272a14cc24881ef0eea4fcc2f88fbf052e3c8a3bad02f0be242320f7c3bd03de425c8529093213a3d3c35085d9001507be0f7829721b23d1c7a483031e951b7636e82888ee7178431085b12a2108ee023807d00b64464375825b25a2159c2f087850f061f0c27b86210b6210bc216841d0e721cdc262841b0476425c852908d212641e484e84df0e1e148c646423b84fe08ea39cc4cf0e6f3e04399cefd0ddb0a5c7d346eb801a096412d92d1008e01f488c801b00b24a6415987950be6375c32086dd18451afe296805900f91ad6012838e83733c3c1c7401d8372006c00e8019070605940b946438a1632521e2c64307891ace10283188cef19dc04146aba61614ca354c39b1e5e0c020d9c0ff02ee00dc0d987fd02411a9656b8abd152a364455446818a1614745f38c0f175236446234677a54a011c2318b290bc21894216842f003a017400d925f0b620064a88467383de0c0c2d2c2971e910ef67f48fdf1fce3efc7f18fe103e20c0e2e8862f077a148c35088b50b4a220c44983028cd317843348047083a115c22880d500fd19a633793d68ca315cc96846318f82187c8d1460f81a2031c233460b88f625e22fdc5dd279d176e2c3824104863be22e5c7bd0ada16422dec06500c2071a251c183038d1276251849d1f7212d47d6449d893a127c7d944a389463eea2d0c6d51f8d164e1cc8329064e0ecc2c4c097038d161e7f490a304923b8a2c2c35518f1160e07a83d88af30abc7bf456f8732539c21c840326fd155e2ab815302963e0a2abcead029a3a6a033c6eb00ce1aa435586930d320c02033d43b0dd5015602a8066826b015409a454180aa4e5a295c0550bf5143602a88f28a13015485a450580aa535a27fc0550c1d0ece02a83b289c30154a7142a580aa0a92266c055250d12fe02a93de89170154a27448980aa2a82237c0550d6911ae02a947088b30154a29444780aa3ad2222c055237910e602a90d4885301546f5442780aa394a201c0550d650fae02a928a87b3015489a410d80aa04321d5c05523f50e5e02a918086d70154890432380aa39a218dc05522a10c6602a9152862f0154884431580aa44ca081c05502050c0602a87a0838f01540e342ed8676382c730941885d7073c1d5919085d3015435a92ea858b2b5c27d8ad285370a6c1628ba10a0e2e7a162c51312d10a6e5488a9309f62a52144d2450e4909b602a806707cd08c602a81f50eba1d9432b917d0b8907161b882ef18c9015602a81c5046209b4691829319e109b611881c505220a546cd4231838a01546b687ff19fd083e2d985ab0c4908260ae8ffa80ab01542198816838b01542188816837727fc4fe8505140506ce42988911055047e0a98cb28187118c04140558f12015406185830b0e1e5c9e18110810f187c0884055810e08040dd8abb00aa095c2fc811f038a189434a81b30376161c2c4808707d6047c72a85d904022aec02a82090e06030c24985851ca21d4410788c111861afc17486a11c2633b4724420f841e06ec2c38589010e0fac08f8e551ca21d441008abb00aa17e412b81c50c4a19fc0d985d90ca20c043178e44841f06ec2c38589010e0fac728811f1caa06cc06185371c520a6c020869d00ad071606185370b560712104c08704ae047c061853716e6488c0e2c5e1053506ee0dd80c30dc214dc0e2830b09b507160e280c30dc2021c3c487970e42) (ReplayFast.packedGroup 6 0x3e641438f0491973bfc1438f968e2312c425984ad21751bf621881948df314ac1f343d986f20e0ca0641b98dfa1be42e240f1854203a41cf81b901e20f64465825f04ce462410a821311da28cc8db8a1123e6119c38887c5223201f4937804506024a9c47f882e8e233e6c03e80450ce61c440a68b0a83774af416d8a5d0375232e1af83d891734c2c36ac16b0a65116e50688b887b306e436a83d9119646dc22d872707f224142f388fb8dc20f52465c6d501e2232c12f8213146523b606b8466919703c436a804322aa0e7c12a931b114f22bc1cb8a32907b147c16346d584ce116e1b183d981e223c2163d20f05b2229a078c01f01e206e422d88ed07b2097c10a8211236e284415786d501ee032c15080e9073e0b1c91781c7107a09dc08c8726907b032c15080e9073e43941f588fa858f097c1578211042a01dc03c80cb054203a41cf82c7253209dc139809702320e3c0e387b91faa0512163c0cb073e040c163890306221b6c1c746d59f36284403c80cb073e1e5c16c860915b603dc36a929904e6025c0e3883d119623ee2158e2691972b6c0978517188520f616c8adb1f360e3c47d8adb026615a446546d591fa3e6a1ecc25529820d8c0b440f191da116c03b807901960a84074839f01e2241c41e83d901264394163836304be085436a490788b603c4476807700f2032c15080e9073e05a4a6091d91c9a0854108894907b2439416386d5854203a418885e721ea02c437386d5071e09d42e248ed837223b448287a187f246da163c7a1058d24167b19364907b0a84074883d23b1240e15080e906e209d408c831091ff191c2e1811924ad23f608188fb829a19ca476c0f308b5160e8d98eb11175116e22d81b9085e4d7a22dc2670372160c1b1845a8b0746dc88083fd1ec64d649a3445b84c206e442c8eb104ce23e4109845b01960e7c2c1830d10552166106829310b120ae2199384904710cc26d47158e16052c58544cd8e2a1c6c18041b9854203a447681b9099a23ec12f882b042608548c4882311b523ee1af81b8899b007c0dcc4cd037223ec12f8213042a0a84074882b11da208c15080e9105643e40d788db0f864db2411c2a101d218fc1568823117f446403e87dd008a495a266c8fb03720a84074882b04be085406594cf10461c9a0e2c1c505223d520e2cfed1fe20fbc7f741b991e210b447d825f042a23b403c8213042206e415080e910561d9c1cf876106021dbc8ec889b0196533c4118383071a1f7401084cd062204cc07b81c7117e13b426841b9854203a447d882b23b2226c12f82150196533c41188ed04260e7c0e2846111fa0e3c0ef843103724f9a47ec39f11da0a8407488fb1056097c10a80cb299e208c8ec827306e2439418880f7020523ee1b188ed04aa05a4a6088f091db099c1af826706c623b247cd1b31d62083414285be91e70ffc1f98e9091db10b447688f194ce148442148ed82d20a840748261042a032ca67882304ce0c2c21a80cb01f2079c218938491d718fc2e248dba366119a460c12f288d0716078938107b2071418848bf873e0ab444d87dd038e22de0108144916b053477d48159fa20a1c78d479f902a1e7a453c2db1485227625c8f5e911b0a84074839f050243bc446489b86ea025c3ee488d86ea071a445c7610ece0c02441c0b5003211541f3487b868e2b5a42fc0252795212e2828661004a212a42ed0e51802026a42dcbcb067e2ab23c5c78b0f3a1a6a420c841087904866c3812090b341749838eef07de3bc22dfceaf10b216fc765485987de0fc47674857a48a1c8a427c14b1dd5181630291408123024405a482b8cf220aa426c6012731212e40386609087210c16c937c908b3eac25690ac908727e416d8ad8865b08040828403065a14142e248418f2e0b6420b82c3108120f6070883c90830d1c5e1483d82d24eac8b6483780364a62416c78d0f061c8a40cc09310324942415c7950f0e03840b4863927961b5c391481b80be3ac470b41ef83de206c8cb4823873e178c7e387ff0cc1203e2ee863f101d206e12c8039046e19a240cc09306d6062403283d8902f05140e3480f8cc2202e1cf82af0bf21884403d24506311ffe3b2846a8feb11ac2e247eb808e48aa3ebd11924e51bae8d682268ca3017c519441797b20b0c62a42f5953a1c9c2f1924483e344641334107820e00aa09fc3f31e8900e6968813f0dc210bc33b813f03de120c03b8617085a07c419d8039022a4b44023831103f2511c328838f06e20bd417b9139180200ac9998417013519462f086510f721afe8a08770878b19945fc41ef885e4b4433b813f258a011c03e805b28aa003430b861f085a07c419d8df70bc2107423391890f861bac36e8a4503dd0cc698583c4827f10bc09f42fb87360bd4244802a827f37dc3eb8463008e1afc01c81151bee07c433b842d0fae118c006861506764b1496885e1008e107434c8693223201f402d813f2a22501c2dc827b062a1c0492b84c309e504fe02d813f06620bec3c685c50c920bbc13d47758eea3fa23ebc7eb1bae37dca60842f0fae10b423085e10c4216c4a03827d0fe70e6c1c183770f9a109a3f5c42f0bc218842d8842d0cee4464a8886eb08cd06ce7ef8fe31fc206cc78647e1a13a424c7a781b3212d1f6e2ea829725da03fc7a447d79bae10b46fb87d72982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc338857924ea01fc25f8455052a3ac41f383e5057216c45b880cf103d15e6078807f065e468c3e084bf0af10a568db829522011806231832e897f0cbc03f867101e2350425f9275085e115442c83e707ca3ac42d8934116e112fe078832f00fe468c3e083670f8e11c673093fe870b046481f433387d220ba14ac29507ee47fc1498f12865f0cbc07887f1019601fc1998385016215dc2e19211087e4a9402e9290866703c43f8832f08c2032c03f8269054203a423885c3004a0ae419992750c02115c758862b097e4a9448793e6897f1fc42309241052a44c425f462b8dea0d5c4a1429585220a548db921b220118063f880250b861184134809d206a02bc19a84bf02d644c225fc4bf05b20b545be8b15171618ac23a44bf897e0b4462a8a3715b10cce07887f101960cbc2388025057201fc94f833326bd15e61b383451f350cce87583330fe112fe491847488e30e0c19743358f7210e2197c0f10fe2032c197838f0162484411b9297128239742bc9299008e1682197c0f10fe2032c197878705721e141ba827306e20a84074839f08e249d410e8327066a48646258bd1008a118448187cc864f0d5c19387cd03ce071a238c0f10fe20cbc0658787057243ac03f8333236e16841ff889922010cce21780f310b10cbe1bb837504ea0dc403f82a101d20e7c197847103720c040b482af06ae0cca238c07f04ea0dd41bb832f054203a42389245097e0464390447181e21fc4065839f02d2534c1b383450c020c8c2de847112210cbe07887f101960e7c07083010572247c21c86ff065e071c0f3881292472a5c28f8bbc923f03c43f880cb01c20ae41cf85a7044a0c8c2de80f126c21fc2488c7f101ea2922300c2a101d20e7c18082b90372180411248bf886236f241bc9f105b62a5a37ec671054203a41cf87c1248a0c0223ad4b9171907168d6822480ff03c40e2801f06f61f74008801900fe10b40e2838906f61f7406794cb00324e0400f826901e211d41c3837b071250d45038a25044a0d4c8c48e610cba22c450a82db1705197650f82db176d071631f80f1054203a41cf81c507061d9c32e87610cbe1f743f8885f0032531418091ad037208920e2c4350c7e03c415080e9073e20dc21686fd232e532c06580cf01a60ac43f8926f0cb61a5c18086f9037249141a281c4913b3d747b083f71d1d20de31f80f1054203a41cf86fd2996032c06782b10fe249bc32d8697060206e492283668dfb10b421a80f10dfa1fc423ac45508e91bf622b84759d621682174d32f1f9905c678982871f9d03c6078817105d246d40d7835f042d05c6078817105d244bc8da806108ea3324508447581e205c41748583225d05c6078865d02e10bee9b48285102a4d7474242f78616099a0b8c2a101d203c417491b502e20e3c91c81af036e10d437e417181e20ba489791b500c206f40d781b7054203a40b891a30f060de417b8a1100860bea17bc0f105d246d40db817123461e0c4d8837882e320dc07882e9225e084410a894923a246d403081b7054203a403e804508ea0bdc0b8489b948227ec19f8a3488eb0de418885e308e920de07882e9225e08548da81b7054203a413382ff06f21d140b844758c760ede3a285c485d303c48ae82e901e219c423a924f294a18fc41b94810fba08541db9118906f0dec23a46fb801e20da1dbd19312920eda2e6d2310df6171223ac0f108ea247c174889b236e173429680d300fa011c1fc89048b9b03c48d187c70ce21adc9f38493236e0ba4114821300fa011c2e6890507de184622a86111d624cfa44dc671073e3324a1c8909031a0e5a23ac91f08ea248a2d0c89d052224447ae83f31ec111d607882e922321f741c0889b1ef60e7c22f81eb072e01f402280470b42097c18684748b430a84074821512920ab42d088be9247247c17480f10ce20e7c88c87dd24de24943e083630602097c378821324d6240a488c3f91255227644e8ff707e63ff244ec3f907da401228ac5170a290b16162819d1876141c61f42c5858a144c2808c468a2b1454585487b8702021238acbfd10f6314223ac43109b50ba6133830b06c60c3423a82e9085e1c52174c26706160c34174889d08ea0d8c26d81930e2b46dc33991010e2a3df244ec0f108ea468c3e382670b1f0d8c9f34475885a0ba41c0938104ce0c2c44d8261055a0d7c1b1830d0fba00440109319242203c4338839f08ea4f9c3e381e3032a156427f91070b1e0b5c62185e98a4206722c7c9fb0a42295a24ec1d713f10f4e7fc849d0522244444e8f6485d3099c186836306be0bfc13082ad0426084410a80f1054203a41cf891f05d2468c3c287830f8e1eec0f58e7304ea09cc1ba81c70b1e248c2e285e907a6223408849238d76043423e81448b1f468c3e393e685d310b41338923086a226c48f830d06160984156821301e219c41cf804f124e24b43e38de109b6135c2a9858f05d213b40e3492d861a0d7c18582a101d20e7c0f584db09ae1dbc0868e7304e600aa493c26706c624963d280f092471d841bb8e72923f118c078491da3b21e1c981491b8dae4e8a3a4c7490b8924662e1843e922f054c0a68ea492273c1474183fd1dfd244625284bb1ee520f6421883d14cd1da63b48300921f15cc21f490986ea061c1c7490798822bb419f8c0891ff3a4c1438ecc91fb) (ReplayFast.packedGroup 6 0x192496945a1825200aa1ecc3fb12090bee48283f10bfa24141f885f10d71036634a805381b20bec04180d901e6036417d808307b20bec06c8053252e284413d846306f62f5a1ecc2fb01b208dc02992972502168217dc0d905f622741ec87d90f161ada453c09d22321adc65b808a8fb310d41ec46b78086455488c88a6896f491439043d9913a0bec06c805307b212dc35b87d9142112de44e82fb00a612da1ecc89d01b2014c88c842d25020f623ecd11914790a1e97c82868b2b1f641498594850f22ec1428287195922ee6b2829119ed1686508842d0b41227623182fa90b3140c56942fb85f603640298859148a460c1cc87c5268a45a412f805d0dd5216617d80530906204e21e846101591a5e2828660882f142c64842bf81d20b0c15f40ad8a3a388416c82c317a9029e05380ac85f7014c20b80d922321a5c17d8a4514221f5e1bd827a882f1a5c17d87d7082e0e640f2837b2312204c088481595022b2c5558b05122a2c32409c0531422097c98981430549105e029843d0d2e0bec20b91b68faf1a5c17d805306be46dc21e8417882e148494447c78c8a227220bc2d90c12105a3b1d37126f51a5e06c80f301b2010c0298a4522aa44645198399115e0e5a26ccda509b10afe07482bf135d1a463a5930c85f7014c17d8465a036148417b435d948a0e1c3eb42fb885a0d7434887670ec20bec06c807704be080408284648b43205434b82e888cb05a418080d900a6097c8d6822708ca168234bc3ef02e11a4617d842d286a036422b923f0b410d76029835d05f60e0c910842d07b320541fc82e882e305c414282911e6d0d761af875b01b20bec18582ff06ba48bc218859286bb1d6c17d80d9071e44e41ae85e508ae44142d0435d886e0f6217dc0f301b10a5614a9057050a3fca14ac293259d04d602191550269083632f86570371036610682fb0f161d8c00680530d221f049a1869b0cde0d744198295142222ec913800f0032455444181e101b10a5602982fb278e28f414a8019244d0d7610682fb0f821a6c335878f0ec600349a1805304c20d749ec801904fe22ea348c0530ec6083417d84b782d2529434d87c708e3204c28d892086bb0984133835d044d0bee42c876300a623742f1883308e208343e48399001a19549228691086a10b4218869706023f1444e82e9102a0ff447f876300a60c3c37082fb096e261246ec0530ec621644198471041a1f24006865b0caa49149c648b7803222da238c0530ec6216441988dd061a462423848dd90b2014c3b1939d086a237410680530ec6216441986551425237640a870b1d91232e88d924885d30ba414282911e6922761bb827c90b3083432d8858913311bc8bc4815902a0a141488f3890b3098421a842d0d2f08343488697040204143b1800d00a6195422a8eb11a3e4a0413e801906ee46b418081b9044d20de1bc838e90274e8416b932c8ed31f049d941b18362070c07c476388c608322dfca270b7d0bde93482db058627ca106c053041a0bdc47b47238f8a10e22dfca3905822f2221dd1850e99083622b820c85f716fc48982871d39083621d820d03ca03e45e8843b041a0e64029838906f60a9450882fb286a018a21dc42f0875036602a83e901b2452221dc20d00a610ec9a988f68cf3003c8aa85bc8877014c05484350cf209ec21d85828cf30dec106443b87fe0fec58942f7a6a60836106805317ae0d54133420d80a610ec5eb843d041a0bdc2169101029619ca2fec291257d08360298bd7087608322dfc8cb07fa23f22c9c1df032908360298261262a08341488592887717f40298bd704c2099c1aa8053262a16fc21d88bb01260e0c13d45bf80a6083442c8285250616fa2fec05317ae099c1aa8053148a2f5c13084350402041413393151176229448485b1088e079c21e836326e20b64161927f082d0d76100810506520d740b483008b0728fc149934e81e31d8c3b4407f81ea03b40e3405381e201fc029858323a2020a2c1c0f100a601fc2fe8583010517f6078805300fe0a8407487f123b24a743ca87870f1e05a433c86750e460c8a2c1d1d9253a079448e81690cf244fc4a440538bfa0e2441b807f01e21fc48ec929d00a6204c2c145fd8bfa20de03f912f0b0646cc758881391f210ec17dc2fb05220a1c40a817107ee3aa22fec07f106e204c2c182b50bfa05a22c1c07f0b05204e0788899106e01fc8d9881306a648b244cc01f106f01fc07887f123b24a74a648582905f06e41804829a9aa0b441698a428e470d5c08c87228f7f204c3df8761103f0e7c15a90f900c20712409d435299251ea37cc061044917f615080e925be06bc15990f90bfa19d408c938e8cbb197416a93868c0320dc16982d514010cbe00c86fa80ff03c4197807f003e020a1bec205295101fe1be807e8b27227441483fd27b901fe03f935e8af301bc510437d865e01fc078903506fa15e43e58169294a49d421786f9232e035c300859308e11f2e3e2913f06b6237421c45938762164a300c1e90b2646221bed035065e01fc1be91970af2180406982b1294a10bc37cc32f00fe0e7c23388590f961be2300c37d065e0dec9c8437d865e01fc078839f055a43ac2bc837d009621621bec085017a0df22bcc01f065d0df61be81871b5e071c2d88b92865f03c41978601010512fe9fa8336865f)) (q (ReplayFast.packedGroup 6 0x12e025887a87b3033c05388f086bb029c2334295814e06ec029829504ae465c0678466852b06ec06780a700a60d7414a80cf00a609742fc83d8852b0a541bd81690376033c0538053288a23b46d790f886bb096415f4295819e0a5215fd19708cd0a56053883c8377033c0538a45218a029c0678a4507320a540dd84810f8a44640d786b71422119c3e39427147a114495383008377014c14a825b04b2033c15f8f9b014e406c52282f7068e16fca5f81ba857f033c14a80a706b90a5605380cf148a0d7c14a80a7019e11c417b4295814e033c522835f014e033c17b80a7052632dc049858302a60a52067c45f057e029c029859503de187c30a825904b64eb439589051f36465c2968063019e06bc9948169065e0034732851502c24f9a28ac169065e08a4053807d0f3627d43f28515008a028413888b48e57029c1cf86b68b2b117c395835f00a61cac15f88131f36440410b81af236a06b40d583c30c3e186c30a815327ce029c006811107f6482c482917108561aac2ca83891965204e029861f057e1cac30a83c302d2393437e472b8e560afc029861f102644043f2814b061619ca409c72b057e014c30f87e508e311c488047e5814e2c2c28d8ad705ae27fa395c053057e1cac12b91970c2a14b403187d88e57014c30f8615057e09740538a4702d2393437e8187085e13be1cf80530f1651d4924869901ae46cc0e3903509de0c0237ec0a7016a012c17dc0a700a60b543c542bf85f61bf450882bf014e44643eb46fd85f64404029861f08be10f605386fd087a146c50182c1155910f6053843c8dfb1484037851d14c5144637f811088e3054c7cd443d93fe0b0455442fb814e0bec194c42f114d0bee15f838700a6029c30a87d905ab1154441800f22e90afe029861f08be029c23840eb857e0972053c053014e118c07585dd036208dc5eb839f05a908de2ee839928b21f1438b8505046e198216ad4cf0cc21d9c11bc761084e18920d8c5dd0a22462c3b394d3073211d2075c43d014e06c402982fb0196118c07082b90bf245fc79480eb142208dc94b926f08721f0c16a42fb81d6014c508843d08c6029c5eb87c707320ca4a2c41b181d606c40658463014e014c07082b90bf218942f08b6b05f506c607581b1087a118c053805317ae0794a2c80f90e2e031c5088a3d076510f623180a7087911d63958510864f090448642d9848208d47e140eb80a6029c07586fd064e118c3f280e110250b5672d82d905a20b5462442d985b211d2409c39f23b240d418d47e582d252c48ec8e4d0fc90c9e37e801f08c61bf40538053064e03848ec432781d6029c37e8463064e014c1cf90350653038418d42d9a44a0b6488b432781960e7c0b494d306ce4764194903512120c9c18047498732024c3a447cf8ec24f4c18047a38bba1a5a3a4d3c707651cae3e7916e8dfb029c2318bd701d60d8421ec62900a503ae02980eb014e1ea2075c8dd014e39bc02980eb01961774a6793d3057247645b990350dfa203a075c8dd08c6014c05380cb01c20ae42fc86250bc202bc68284571025038607093d6815b1cac44e40a7887a02b40f2821700a6120c0b480a70f460e64029944511f21d22053c0a7061602a402980ad0906079410b94b507324c0c3c29189014e007c075825d060a0124088911b102903ae075810321c9205698a8bac8f4744b412c94c0814f02b4029848308c6029c1cc88f9288a007c3a4c37b1fa51d161bc87450e91029e053843d86be02b2053c0ad003e029a161c7111f75029e056918903ca085c241839900a6205403b80eb022252d40538053015a120c0f28217288a22941cc88f908b610f48c4829526061e8c1c4809d029a0b0a40ac0b1015a4c0c3d191890712079410b809d087a4bcc1618435113910f61bd80ac8587205421e82c315522abc54f81d10a92193c8a6443d902a0b0c53742fb85f6440215fc5f9088d0a1e235846f09ad02b60298463087a177415f8259015a217ca6040ad88c610f44208287086202b43e18bee850f014c47c842d050d0afe4208053087a177423182bf03622374a6786610ece1d84213884b091523e62ee9467286a1d9c3b0848a909749144254841886a10f2149c5570526245c95a48139d621e2a35dc2ef071d1ae63798598887b118c15f80530d72187421e825904b6204ca6087950f0e45b43678724887b21040298463057e10f435c845711ba032c90891011422185c1f181b105f610aca7f825723e615049ca9457071e187430b827506e2240c9229333009a525c35d48dd88c2118c05648bb818e0582420c0f3108122762c182950292116a420c43d08c6204c06594490fb310bc3c5d33d052642ca35cc43d0c931184088443d887a02c422b8463057e014c324825904b61e2c962861d0de6080c27880ad298245b43c393ba887b1ae437980530c2e10f423182bf0c92096403c8a1108ae118491f8bad015a530413986b48c931ae421e8bd10c911ae621e86b90f1705a4231805304b2096c7ac94c110823e6a35cc46300a62f441db83d98c4217841ec9100887b03cc23182bf015e02a4877843d0c93515422b8eb129fd17f66d38318887b02bc054846100a6118c15f90ef076e18842d4816901ea03b4056888d23b102b6056843c876f17dca41431587360c0418a83b6837f1e640df84f68be3) (q (ReplayFast.packedGroup 6 0x3aca191d29706461d043ee4595824a04ac01545838f1a17c211cc1050b0608e41168cb88b070414663822f1ae514be08291ac818303045b8416b82d614ba2b7d2db163104ee0da809b027510a621488ba8a732ba4575853b15e114561ff8ed889df2a545c6833f16ed13865c3833f16e911c60818132872f0e5c40b44658a8e151459242ed85da4b5a21dc43b071d116e37f8143279248142e2416d813648dc0b6838e887b3d447f4828b20a50fc6025904487b3063c1e943798a722d5a177c38f05de0de21e9c305106d0ece1a7834916790dfe1c782ff0d210b5602582d486cb191413e435d8c8a0c021adc66b02310bde3e087210f320bda1a9c27b116e0a9217bc7c10e42516c17b4339a84a4a6a199c04b19f637fc14b8d68864f0e6c1b8831706360c4217dc081252e0e5c1ba827a85ef1e3422c42e9822239947588b7085af0ff477042d583764212169c04b28210b4602586c5253606ec1f8940e858f13b426b42c182861bfc19c42bd809636dc6ff828d1ad10a56a3c827c852709f413d85b114590a167a68f4307de3d120f7cfe51fba0fbc7ed41b383663e0206cd2f901b106ee02593668363012c2d640e1a906089a06cc04b1b6e4a3c67d40cf8096410c9f89078814f00fc7c040539e7e0a5c836404b80a6029c02580cf01b223dc3f881b101c206ec1ad93d30f7d06ee07080d9014e033c029804b03621fc447b87c5227a06bc9e990f881c3036405380cf00a6012c0d887f10f8a23dc1cf85dd001a18fc21b92450f9d036602980a70096033c06c81bb01c207bc1cf825904b6003488c86b7050a493415a82b311b653240d780d3278215a43b5876f269a49ac1c1879f07a50a1605380d900a6012c06791190bba10dc0f6c3830fb906ee02980d904b6029c0678a4523120e6402585dd03da1f1424081af03760e24a648661281a0c0431e92a708a107b606780a708c905c60e98a0a81c30e7c47c40d9819e014c02580d901c20e6447c8481035e05c487c8389299105c602980cf009603841cc88f906ca097424081af278203640dd8053019e012c2ee80a7001a05c41c4830503da1984a73863d262a11420ddc0cf06b905c606780a705ee155c1428ec7029a054c74e40e181b2033c029804b014e29140708257056a0acca6481af0b96236a070c0cf014e291406c91b304ba3ac40704135941e32da070c04b086a05c41f6842d05d10366067805300961774053800d25f218fc21b88f901b2202ca7f40d9a4420dfc52240cf81b2012a05ec1bd21fe0ae2056c0972645012e06780a7001a014c02580ad017a04d41498a1103761c5c1ad80e1073e0ecc0088019004251cc92f41bb817a033c14991890376029c28e8600852702f409a87c5015a0e7c02580cf014e0034029845f0ce218643098083142244042b7947924de0c6c1808f9b0de6054c1258169a55e2a5209ac0cf00a618a40258a11017a02b4067805328fe04d41bd835302d104d602580ad017a117c02993e70926033c053808322023e6c10b8135049606bc2e385e10a5a24141f886108377029c32e4169850252042fc9478826b085c0d793f6817b033c16880a7019e1fc428e845f105102b602580cf014e02b40419101019e029c47b807300de147422f8a1e815b029c0b482d3057a27ca025c0cf014e014c02581bb073e02b418580bd08b60a4c1d8835b026a160c0a58601236a44bc06994728527033c02581bb015a02f405387f10ce246d48978083085e06dc0d784ee817b029c029839f206a0c6c33883610fe102b614980cf014e014c02581bb052a1f1489e80bd0c0206bc1cf801901264c6c05682b7060a539a149c0cf014e014c02581bb052a1f1489e80bd0c020e7c65b82d7052502f60d787c5001a18643098671236a14b42b780bd001e51ca14ac1bb019e029c3f882d10ce2020c7268cb7052506ee0258053019e029c419808303761c5c185835b0e92116c44a8583064e052c0b4419380de288a0b4c0a7150e0b044f8404b82d2033c053829500960e641d881350326393465b82c70c020b542c1814b08b50b5602994b106f636ba163c1930096117c0b48e4d052a0ec41cc8053019e029c163867928e6213427091b328ea3992163c053019e51fc025819306f652020c9c053052a012c05380cf11ee10bc1cc83b1026a51fc452878b0b0617dc16a843d032636f2025c0a7019e20cc1cf81691c9a0b5c3f88053058e029c067805328fe20cc1cf81691c9a0b5c3f89197225e5204a3a804b0f150b5e457813485a30b4416b82d315190b4605389f905a227c214ac0cf014e020c029862902d206ec7268295058f17e45b986fd0bc206340c384ee852b029c067808300a618a40dd919728ea1f620ddc053019e029c47b88330f9244f40f08083085e0bec2fb878a819f0a541b183d91422014c14a861d0c2e06ec1cf80cf014e0b1c8c484810f8a119c0d7867b232e084c2a087250dde1bcc8b88332858f0f647cd8053052a187430b81bb019e029c00688430a3a054c0a68517058e4404339934d0f86446402286dd00fa19d437d43d9852a0f6421787c52312029c0dd839f0d6e0974029829503760e7c06780a70f16119c9ec924923661bcc2a0872487b3029c067884300a60a5405381bb073e1adc30e8617001a0a4c65b818f1c9a283c3c386750db90a5614a90c507b1) (ReplayFast.packedGroup 6 0x1b8454d872511ee1f144678d3915192486303804b152a2edc28b850b17422ea437086f30e4a16643e28bbb171a07549f2891f90d2232447b491d8262168248ace39112923fe47f916e922716f48f649118ef63602486c04b226e21944699462920b43ac5c9945492070bb49ff48ff8bf217c247ec86d075923ee11c85df0e321c4c9eb8625060217e4457942891ef012c327868691e317849e748ef8756177433086250bea222a1bccec10a8a0de246ecc450a922cd2388c8dd0a710b0e161871091bb141c46e48b58b7222d2302cda70c0923b63278c5291c72d442808a7e8247048c5d847b38f661e9c64248dd98f614ec639401d9a82007246dc33b0b7612f223ad4b10bba11d43b3866091771b8426d410f831a061c0e3410b8216043a457c5e30a0a1d7433043998732495242bcba70a262a6a41ed1d521351fee8ad87fb28bd20be1b8940690371d7c17d47bf887207123cfd3e31cca1e143c681c4899b191432084cc873b0e7437a85048d4b1f847d346818ef6487227dc7b910ad11fe9228598837f06fc2e6443b873a20ba061d1b30b8653a2029c6f5107900ee020803a803b0074a15847f00a6030c3938a6911f50dce27d84bc84674a4c88f94b28187020c00e8047285611fc0298d0504650076061801d01064a5c00f837b04f6501a061c0c300a60dcc457804b1ffe236a1d5c5b10b5218921b9c04b06e60074061929701060eac2ef8625139a16c4a6095108757030c00e805301060dcc31493b108764a5ca16879f08c21e2404180f712824a5ca16881b008a0eac6829299036a16ec34086a50f7e216240dd41b10360b1414d834915ce140c575481b86224e9c818479fa72a1bcc72d9455175a13c402d80450f3e0c9ca03443b9d4e020a1b9c05311b61c9c370843b27a2236c95387290f86020c07784571176206c75883730979236e04180ef08760d1422b93d11177017c40d8e3907c922be9eb86290dbe4d4241fc5df0c4913ee162829b26d60d2419e84fb15711aee35d831087330e649b18b048733140485e42838602530414142c985923ba2029c04b00a502060bb8fa680a7020ca16894100a6011c6008d0501024a5c00e805b280e0ccc72e83750cb9030614b908c80a70304381801d07321c7417f830b2836456439b87751052444443a88c325ba014c7eb439981821c0c00e830d05fe0c2c1cc47d780be489a1ccd41b115e0fe441442fb8f1a1e0c39042238e6e12cc3ba40c18182011c041883f003a03dc111839905f6501a111c08306ce118411140c1a52e20fc18582ff061a0074a0387d70182044457c856709b51f5e3eb8366914f509ca03483f85fe020c00f836701061dbe230845705d113862a48a78897b13843cd8bfb068606721b9c50f0a2e1a92118c23120a10c8e8e0907a846312bc2559080838307045a4420d907e417c259909e803b012c10680c3003a1774041885f0c4a1bc4a1a802d81b2222a00ec20d0106250407b80ef005a229c36d862b0f72250c7ea87990dde0e5c1b991770ede0e3400e402d81064a5c216820d0e060d5c453874f0db61ee4012915904625304940904506463ebc02f8431097a0204a10802d079621d446186c908790c8e21693d1298e020a118c083064608c2453c083085a030c45348b58b561982457cfe52106428c83582e78d460b9a106c0c30c52012c061820d01060e2421688a7a9b24f42369c9d120ee1c2c83d45b3a2da0ae201dc03b1e1914467f48f0d11c63f5a106c0c30c5210b4106443ba0de0fe483b4231a586017495c80cb056d0836041820d087608c4119c23308c24ffa118c0c3258645fc2d98d0508c201149f3843109b608c4a1a443b81060834061843b1eb2534ca6d93d08877020c0258b6b27a1083610684610105088ea158e64841b020c1b386d3073a0bfc1858223041a0094445422386ce144406187cd06ce0e742828661022216ac1b3839d1cb6500c06088a704460c041bb843a914f47648d9941690334cdc40c46a98f821aa23bacf7d0ee9137e02584de8463197c11842e18b020b8200bc87b002d2296025936e90bf118c42f48418f6a210244ec6ff1add220e0258dc88cd321ec894429980960a62305c7470c1511fe3348038827b04f423f487ba74a00321d6c04b0759196632c865308c600342e2452f840214ba192c04b064905ee0e5817a909b202c96642db85b64962425c4a7158d210e02591a6908318348dd483da792486241bd3bf05dd20ce7c08f9305163bf2414cfdb210a0a5c7a1473780961cda161c4a905851c463889016902f0c446d284d6858712bc161455f89ae136c2af849086e70dcc1884815869a2c5229acba5170e0d34548448d8a6a1234355481388de13d2405d0e90a42146c49d471594621c523f2cb09067e30523ecc33f180d19e633c896a8f9f1b5c392410f821e071a270c4e115211efe2818aa71526364455c41a38c261f0497b81a28f370d2419e8ab68f174ef455947498f563684477472b9dc60fec84346fd95ae142c62346fb94fe142c5a846c594fe145c5a446b7a1de13d216cc2d91dba40ac1178fe28cf31474494424184824042339cab30601197607b80ef038d17362e683008c23498c18d46018f824d0a2f8c23f1fb23ab411a8fc08b7f508c755423f926a4634120823f1d7916b6188838305f90b6616c8ebf0456)))) (q (q (ReplayFast.packedGroup 6 0x7062318135276104a601d87c10e4a1bcc0b481c1025105a60b4851d0a162ea2094c7c10e4a1bbc9a893950872118c00687270346184c3c48129062207ec1bd88171b4a10ac26a41fb862204c4a3985f08263006c0fd838105f904a63e084390c2604a4097813103f617c403fc7c108721864309807f0442447400b93b083f70e3c2f88463038a088406e8275078d07063e087250dde1c9c3098659040900ee01d81fa80cb29cc8df8a6e807718a40e082e50096141c2fc883f00960b940e0803b0a0e4e549a8806500ff1f14a3084390b7d01969a8804b05ca070401d85070bf207d4129823900ca0c4403f818d030e16f448982251c9a0bc4059802a80ff4d449ca807f071e1aec19e9257258d01fe2fc83350c4624141b94065a72a012c28385f903ea08e41828049031e0eb4094911d0c460f6431285e10d86024c484802b00ca01fa361c04b0a0e530c16843d9809220648aa83d88c4715cca2b45bfa8e6225400f80dc8b430dec00f92f28b2f0fec1f686250bee3b6223fc153029a3a7a01dc47f03ee070417282390096141c2fc803b0aaf0c8c08c403b80960b940e0850708fe1c0c1298239272a4d443ba85011052456401d84af079621e443a8805118612f496e874f0756155c18283710e6e0a040a6811d003205d419e4557809620a41fd8ed28a0f08fc2df45018bc2081a277c7190dc213bc18b84270c820462277c5e124de004487a447f84a6501a23ac82907f60e6677083279d560a5c745425385ca08e423a832704a50cae01a803f1d410c9e2ef87130e321b6c34b42e78c520eac23f8e0c838307040fd421b9daa07f61fd906e83830b9c0e082e50472012c1cc821b206a024c27787030be23b547ce8fd927f200c40fe8541064e0c4483d92f321b6212c8398da5066a1f2c195810f0d7513bea588daf06f6495c3f9849b8bbe188a10dc21b03610cf63df833d28e50e6610d93b086471904322831685cf07ec314870300960c3c182839920de0c8c83d8fd905ce41921ccc42f27620b9411c830f04a74d4447741c18a3a070210dc25304350cf63e286ba84a7094c2ee85990de218920e0c1fb038218a2175c0490b410b1608193b8843723fc17241c1838207ee17682e483830b9411c804b0c0e07040fd8b051612193c175833d15d60b1410783a909fa2bd434388cf10da13bc24d839928c22b5c9b591dd1eb2396c88d8e390392416c10d893902ce044a277c04b0c0e193c34388cf10da2bac49d823907325184095812515ae4dac8ee9429221e38e40a181c920b617e410d911d22ae23d48a443998096193c34388c711a61e9c53f854b0eae0e641bd8ac8875b283c099801b00a608921cccad716de1a049c9433d85d607040fd8b09160a193c30382e500961b841628399075222ec29b8687118e234c9988ac907020dec19e43a98bc2081ca1443998dc24d449ca8b050c9e181c0258115025e29fca1485f90c4a178434388cd119e20443fc886d23be2b5c3e2843921d6225481c801f108627fa19ecad70d764daa175c1c103f62c24582864f058a3bac1fd83f5214e23c485442c58382094e1d58e0c83f7070417281fb075637bc70682eb0c9e0cf41a4834304a623ec162433d83f607046f783ab1c1a0b94175864f0d850bae28b8c80858b1bcc9ca93510e4a0eb43e28c4f17fa193c88d8305122d094e1a1834905d6245c187939526a20b143e2843904a50bae1cc864f190a140464a41c185ca166436d878d0de21bcc37a81c1160a2bd455e86250bba178427e9457071a0e0c1c48aeb0a6e29fc5648ad7102e0cf43da811505d507062cc86f50de61bc43c686db009607ec1cc86250bba515c1c68383071214dc5b786c506e60b143da93e5038221ac08a811710224ad42ab8d4d1839094e6038501181d070612981c105d63072129c50111c60bac61041fb85ca1b849ca93510a0e07ec1a4834309de1b849ca935103f60d241a183ad02a60eac706864f00963b820fdc6e107563834303804b03f6105c65280730de63bb477587250ea21f147738c4f0aea156c1d48b591936219c41c8831052e094a0fdc7030dc20eac706849303f6165c95a864f00e63bb47728ea1097a00fc3644597875617842ab86250bf250a414b828d12163b1c92b8dae83f71c0c37083ab1c1a124c02585970d86193c0398fd91dda3b940fd84bd0d93468447246c380e63baa2cbc5e1098a18942fc85f72852528432786428a0f1b849ca85990f721bc4371862489df313c3918c10897b1b242cb86c2875b314c3918c1485cb4ffc48684ef05ca141c39386bd0dc21b6c14d88570de6193c39487c5097a2a44546854510a20eb225ec6e10a2605f425e4507921a13bc17286070a06141c549850f0de62a442cc86e115361c9447b87c5119e23f454645078a3a13ba172ca2f152e1b84283939526a21e245d586f30b320c045df87c5260a2e3c3d7924b22360eb45c18c2517660b94431815f225513be48689270e4e1b8414d86f30e521f140be84ee924f243454a814d02a62edc1d585170a162e845d486e10de616643928bbb1c1a1f143278ea509de04bc492c7af071d248e32787a7285d248602590e6921b248439386bd0dc21b6c14d8a2f0de61ca43e2892310ae24345468513170d248e54a85171741248602586071242140c28e8a971526143c3798a910b32) (ReplayFast.packedGroup 6 0x1c522cdc57b0afe1604630446588ca19645dd424184823bca2abc72328a904ee09d85ba899f012c4194477809620a2199c8510e7104e63d381388607012c2e0405386ae014a158c87b0b6507e63e1855681b31eac490406b81b20cca002c5b70c01000e32082b0800300cc01780351e2201ac8678f1b0262133c78f84c51e2e1a842498003083a3c542658f190a4611dc4498001000a10b478e83030b362214205410783f2041a44ac1f711d52236006846313bd21e60068463127d2176006846312d905b600c816c8fb7012c3ed4237890608da42dc88d04fd216603c885c8b071ee4881453f8f2a160a181c49f06050cb60fc832c80cf177c03341658ac2059214fc04b053d0de666f83790a7d215e46184bc866f0cdc5ad8b630a762d52428c34d1665212e42d8bd8908719945ee4723836a06f439144a79e063de42538f6e825b50d445a8016824f04b4093802a866f0cdc2a4853d194120fe31e8e0c8673075c19c42b185624e6a418c2111eb11aee3c286ba84430bb48c58220837306e46bd416382c6026a410c05d1e65018687594e900c1207e35086a320d1206684a8fa3094e427a40bc25b0039204e00992668d6f283c34f86b6900b0d8c00e46c98f0a1b2492147fb8cd24c523f9c7f307f651f23f9ced707ea41f23f2c4b504e11f4e12b82068f7f13443df84908cd346cc33440d3a892034c06b83e48cd319a475885a721ed1f2e85f8ed6868706241a147bf958a136a3dbc5db20321f4c75c446588ca15ba19bc337194d1ebe12782431d6512de3e184b68f3f00d401f8e9a8f171e2c7ab4799a492443c98a4669a3663ac4334943705651e2e1aa93148f133fd487c46fb9fc6426c1248edc843f1bec28e850314f501867ab821f27d601842284757961e15245414723813643ba37ec42722dd12665a58b35141200a459f4495892a1262362c6c527c915be2b78ba08de31e143644499893242ec24b90c88a7f2d7429f8b528dc710844e246c98f1a1e542e646c5a3861a1a361c7a70ff51aee3c687950f3217321a5c34b15051ace5a480a114a519662a58b1e8b83076c2e046378fce38942e242098f6e0822311c44d04d917c63e3940681a301540e3826d01a200aa2dfc38f060a1a422c4c0950b11165e5a688208abf004c97f45578de61ca21a3c34717e514d6605833f1885141e1a3834d17f513be9429126891b1f94629447fa84e10fa1d6c04b07590f66231800d0f150eb67d38f93051e3bf21aed2fb06ba36ba1b9c0a106d729c45978a75068e2cf209dc1bd02750d0e093818300aa00aa19ec1cd13fd0ce60ed81d113dd0cde2a18c9c817f152405f42f184ba00ea173c6fd0a3a2162172c3b70b8a4b4c40942bd8a6a2c0c0ce834f188508e622a9174846b11540e042179dd640cc11a907882631784972403b807610b4025844f00761a542ee836d05cd00ee01d8131085e081602583368263071401dc03b057a04c42f0842f280e0ccc1028c230de2117c3124131809611d417282bd00760bc461186f10c4a16bc37993950f120eac11c91890f86012c101846108a610cc06e83e30b2208c43df81ad0262236c10b82d085e30b942ef86250bf2012c11082f10b2e20a2178c09d0076462415e804b0406118422986e1026a0bac54b8a8d13e21de454742eb88fe3e5215ec2bd085a0bc215ec04b057a0bac19bd1b707fe0e62178c2eb0389070675881c0857b00ec178804b05790bc622f862885d718a4172c45f00750af6217844e855b17dc228429b8c9e1a12129c1f70aad08fe1388eaa84734d442ef93d6844b4e54a2b42219e4a17c411f9334842f024c6d782eb24ad08160fb84ee83f7109c2e241c58096113a0e0cf5907c638dc2ff8336831719ec06b82ba80ff15d409784da807700ec03f8902830b012c10d403b830a00ec2ef807f16e5061603f804b1e4a4ffa01dc07f0222062c0c2807f0076012c9ff947f0a0e17e448a917b280e0704a708e6483830d14a3c8a8a8347054c1cc418b830a01fc01d804b0222118c9ff947f0472141c2fc89150ce2062c6d782ad1032495a0c5d0f9236606f403080630f3d061603f803b08c606149ff947f0be204c42ee8b72826304c40d8418580761a549d841319b5e024c65b925680ff01fc370803b026200ec231800d00fe1b7c37081a3030a18dc34a818b25f60af20c5c32305a60fec16a41858e261f040c2940706660c8a0c2c0d90a0901fe01d87270f821c9437981690dde4d449ca84390c261e2403f804b03160dcc3e08507038a06141bd801b25b1062e01d87270f821c9437981690dde4d449ca843908c6184c3c4807f0096062c28381c51726006400d806101ba0dac217855e831700ec39387c10e4a1bcc0b486ef26a24e5421c8463001a068c30c86130f1201fc0258507038a0884875801b00c2207c00b917104ea0bf418886b3025e0e3c10b81ab091a062c094842b0671062e659851d0686142c60741299fc6091476e407f807601fc370812902632a7437982ed053504a601d8463001a01fc0258ddf0f821c4c0d18505064606c203fc12900761c9c3e087250de605a43779351272a10e4231800d0346184c3c481c103160c442f887c10872184c0e2800f003601fc098418b82d2184c3e085f1030b071400783ad030a062c2de41c188c619641c681c10b5a004c01080b52761)) (q (ReplayFast.packedGroup 6 0xe7ca6083970cc6012c35a8fb70aee315c2c686cf11560c444648da506423e84620429b9cba00840fb933305fa01ac1918310826700740fb9139073601fc30b845704a604ca0ebc4610332007403f848304b2096c7ac82e68393181c00e825908c201fc30b861d0276066424181c901de26b494e80f3265211dca60804b08ae026420f82690f2a45b41cf8463189e30dc33282290f621b3c62981330c9e1e9c72e8191064a507c13841c9803a120c22b8c37135a118c62780f317aa0b9c379804b280e01ac13487b11ab6314c8a288c521c506660a8801d08c209643038463059a06640e48b0483330b340eb846108c6105c1668151003a118412c860704f20a6c0cc833188ae210a166c1d702a2007412c86070a3a07242318484813301dc03c843f013245c421290e50662121c29842798cce06620ebc45700fe007412c825b1eb2054409d827901e6120c2308607258a075c114804b08ee0fb428782711fb90a6ea6086630331075e18e81c9067e300c3328198839311e40ccc7b50096255a0a8c13b04f203cc00e807f0c3a120c30b846104b2181c2318199130e2dbc22b81c902a207541d183a5160a2b8423c868b119a223c8e391e715ea100431b843f15fa14dc2bb829b161105460e48461003a01fc241827902a22b5a0e4c461003a01fc241825908c62b440ee81d708f20b9c0eb81dd16de261c00e861d0c2e096c30386f30c6e2b542cc8add0096193c29d8684827703cc00e807f0c3a120c230813b130e2dbc9178431084207249178463071a049421b88588277192c00e807f0c3a120c30b846104b2181c09d86cb0daa11e434182cd0a6e03dc07780f3003a01fc30e861708c201dc03c825b08c6115c21092c511721bbc659922f086e155c0b1850f02c21c42377c7b902ae195c3e746d58c9603cc00e807700f2118c43c8431084222e457f86d502ae01ac3d846d588c6478c58646cb8a3a04ea242c50315ed11e633186670cca530422b8aa2827711e400e825904b601fc4e080f300f21084242813a88f3192c13c80f3003a01fc30e84830c2e118403c860708ae1084962831d059a11e40258601a7121a1a242c01d00fe187430b825b08c6225431f86ef0b32383223cc2e715ae1dcc2ab8517112a11f461f431d88c6121213cc01d04b6096403f86170c3a0c720c8c43f03220e3c4878a0e826707dc07b80ef00fe007412c807904b60e6c1c0837124ae11e4081839721ca04cc13c8cc126650c76079801d0452118c02583c7276201ac21b906f204e3d040fb88950c7e055c365880708ae10c4419907b0fae41d41509071063a42da2d9c4bb04e10b362d982cd111a147443c42cd81d2199c16645b3935a1474497407f8c02115c962803901e6118c230801d04b2096c30385b32982198c3c3804b1c224c0c23193b127ce399417c87150f2e01fc5fc92b68b67115c96284610c0200e40798463288a007412d804b280e4ec4453827d087e399429b837b0b660be2300c463288a3834a3385f5258203cc016456f8daa123a232c4650add02fe05f8b1f17762ea423d8600817f02fc2a4853d175e11ec5da40bf96362c9423d80be91d7020c01d48e38bba201ca3348db8e3e1a6431448af8aa611ec9cf85910f1a4de23f8c43500d610b445786951c3a236c2fd862906c21fc43f948db915e1a541b188f8915f0c3443d8701085a10c4402830b270922160bb90888a2309c42888fe290f7114c22f8701085a21ec380808304aa44642e581af25761c0421688bf08be291432f800d08a64f443eb85c119cd21eea1a923f1057012c9e8482988aa14523c5d06b1da609247eb476f85163b12391cf0d1d1609247a64701885a0712375cbd101f2032c15246e985fe1dbc066836703ca007c1bd86e917a20a94a0346e9819a0d9c21785a1110910a67f1909d052e3d2a066c30b01990ede5e8924103be10a490842d785ae4212066c363019a0edc21a8bd108c651143758e0c876f0334374846117a208a423193e70222124c1db804b0c42178423b823f87f608fa375c46108c64f9c08894cd076e178431046e9885e118441545c18ece1d842e045a5966e20a2066c0cd08ae10b413085159d6209d602592f0819b0d7c1308b6b009621ec06641e78e460fcc28a41bf8de63652066c26106c603349aa8213042a079ca0392b102224f9c15780cb24222f440fa93e30f0a1e3497786e9071e09d40df4337969e1692066c46104c21e2c1b1835503ea0cec23188af07020e0c5b787cd0096501c8db8775114e09a43e386eb0a5e003c00c827f27f216e406683010e020ef49f382f90e1611ec1d3833710c6473c8a28c6d1ab62faa457d313280d224e6598521066d1fd626a842b09ad1ebe89894350d551c6e3d78f9e8c0b1dc45bd86048d6313a42ff86b10e0113362f3871b099a1fd2075c0eb04cd221616a82d307fa229243dc42f25e121462a48b30906719f44454745860e1d12414ced116711ebe7d283fd1d3d0aee02587f28317492415d818b19051ce63c68783115d09063d782408e473b7c1fa908a8cb343f42e182810e8e106a2a8c1770aa1127682d849c8bb7416c2ed81d3148518062a1854917610cf60e5833c8bb7416c24e8ad68b9b413c7f245c18cae17320e4c1c9032a2dba24ec1db09390ad68da86f9056916ee2ed8f1e8b6f2ad456745b3a39e) (q (ReplayFast.packedGroup 6 0x1ac15b418d80d606321d2c06b0749066603581988c4701ac31140cd80d6033243dc06b10f50b1603582c48dd701ac37543b780d60eda075c06b01d5133603584cc86a701ac1a946fd80d61bf21a1c06b06850b9603582e481a301ac068488d80d62262129c06b04a50c8e0358322821701ac085469780d61a5a39cc06b0e71043e035810e850701ac141461180d61842445c06b11151976035865c81e301ac078428780d60a1a43cc06b11f1201e03588068b7b01ac2de426d80d609b22c1c06b0b050596035816480ab01ac02a452b80d614aa286c06b0a191416035850489ff01ac27f42a580d60a92245c06b09151226035848888d701ac235445980d61162223c06b088d109e0358426880701ac20143eb80d60faa086c06b02190c6e035831a863301ac18c431780d60c5a081c06b02050c060358300838f01ac0e344fd89fa145c2858c7489fb2bd427e8aea90df49c423d918680cf099c035803b03ee21bc03580668a8301ac157854090df0c8c367933286f30de487d8ec118fe152463e485fa866179223fd2f308fd21660e9921290af51dc158480fa2da47623e7c06b0f9d1eee78f8e99045e3cb23b3c34d182d1d86231867b0d824ddc03f825e8dbb1ca430e86dc8e93152443747458de649c2377c33f0e91172e2e586d90e7e1cec3df40fd8ea203f236bc229003a3f1236ac06b0bba1c6438986170a0a1b5c34b45b78e8a0e3a268c3cd09a1127e035849e8a6b028459045078e3a38421a0c3f721190cce1998507156e0d040ce43338a6a2bba137c5d50b9e4282092d2b704de29fa045c3330b6e2b8a035c04b1ad201ac216842f1bfe0a5c67d406b824a022c04e806a824b1b540354027804e006c092943e8dd301fc03e46739dea0ffc86545fda482164a259c4630c521ba2237c4b3029600c407e442587ea3d9a124c43f08aa1092106c8830c9e1e9c8d54207a9be2eea0ebc2290ce61bbc1148d3108563e8c1248fa51f023e3c12281f50bf22dcc1038f9d0e2e118c34a871d0bfa3e9c3d1820d0ea2075c26a807114b1075e114871d0f8217e40fa8de706ae19c415a831b08de19140eb424984923e02377c5e11f0209247d246c986c61c9a124c229049219ce00e8e9e8bb72dec6ca42f58096420a07ec0fd0d46363214ec69505e9070e025829c8007070c001418b81ae062a284c6d50a1116263de8588893b176c2c5849c867b074419e40ad88c602b2082c463001a080408287bb0ce5128e02480b503121b54251416d802205b211bc463046d088611482208d6f527435b434380920d0a016c02d280d160e39f85828b971b64a2b45c186aa070472d45898e7e28ea029c201020a111c2de8052894f1fc434d449f8b1209fa156c5e10f6200e420e82ac887709f414080bd0b110aee25382bb0f4612847b942bb893e12e478041fba01607ec7c684a1201d07ee24f84b91f0d07b60fd81af03da1ef422982bb087607dc40792f9015a1fc492e865f0916109c377443ba5f218fc0fb9221232a1d0421388e2857702b43f881c883f7172c0f6c113086d02b615d81fb086e07b401287670ec218fc05692f903ee170421d88b70cb90aee97c81f703f610dc42f83830fba006421686c9057520ee21a80f8906750f4133481584d2069233ec6390cf917fe27a84f30bfe0f9a3ffc35f00391f9603d82648faf0c4492b8da48d93197c32b86c911151f3e18d803a8f63115401c47a380963ea23cec35f03d5179684082711fc50cb688d832d1eb10ade8da82b70bca089a156d3c5055a1882070d31501c11e5e5548b09237e2b2238acc0d067e3112388d2cb19011bc640a8b228dab10cc04e842f199e0c3c36a8cad009638143f28df28dab08a400e883a8d97012c214468f94661a1602e83968d071e743c387950d1e1e8a32dc4b109523e8a001c0950005098e131803a85531994154465387120d9a311c6f109e1179630a82668b1b444442b88748a63095400e449584ae1402243c5d9006609140ff448584b2007223cc07f01051116885811c831b0634311810e882f1cd46fe40df83b2037a0c5c18b29d10e9602180f308890e8e3b883350e7a1cec999439f88a610921cdc87307950e5e12f801c866b20b43b84003a4de000c18043258452007417643218bb24c040ff42fd8f92468a0ebd05905f5044e0fd87f1086217740e482fd04be01740fd926b0cbe17742f185e50cb6075c0fd83212312136c18881c9071e1084229868d220a044c24a934d27a10c8617e81fb086217740e4825f00ba17740e485e30e4e179403e804527090bf601d81fb01050b360e680a1235d07ee02585dd0bca113c2f285dd08ae0b320ebc1d70bba17940fd845703920b36882882a83f7075c21a843103be16bc0fd829b861606520fdd241245e00720ebc7f1070e075a0edc1db13c904ae095804e83af196c2f285e30bba192c218804b0e4e0724369823103ae136c022801d1a02097a0ebca571886321c0148c5f08a64f9a0e4c267007506663dd85df0eba194c34787ff03f50646937945682a3465ca3a41218d4603f4090413b866a1cec39e93330c5504ce00e803a81330cec46c407f80fe115c01c407f827603cca03801d00fe185c30e80f30276115c0fb8099083e14dc0eb81c90332054407b80ef0906096412d860708c604cc72e81910042025c14d85b904fa) (ReplayFast.packedGroup 6 0xfac15c808d06e639d46c7804107be12fa1b9c3eb011a07f425a803f0736338c04681fd007e0e6c1b984b71cf212146d8804309c6393c1c387d10b69138e1b9922a896f010c0fe803f073602341f7922b1c9d12d61b983eb096a02340fe8d991a5632eca47926b1a1a227c02f8d610fa20e1c6be44b5811a07f4020839b1aae1424671443b845a09c21f5c1fd05720af468b84b508760104677437386e60fac25b84e181e613360258cc2896f0af4657807f07f2346a1b9c2b9054e07f425b84cd096a0dca266c03503fa10ec1ef839b097f108c72b439b8bae0e6a25bc08d0917012c700443b83fa175c15e808d1a42345c1cdc39b291d0fae15e8d0901e6332a1efc4e308090ae615e808d0866107c6908d091a2210144298871057212bc0fe43d18b0215ec2cd847b18b50e1e2c0857f07bd0dce0258df48667193c5ac42c9852e362215ec2c905790b7e14b8d2a85930a5c0258d6a842b02242c0857d2912085215ec08d1b320234a4942bb87da393c7d883fb19c50ac61858e1e854f012c6f1428b809633f2046c28b085a10d40fe811308620ac42eb84af054e345c1fc8d1b0d2a023415cc2a319dd0ac6a488d08851710b4210843503fa3444715828b0862395a145c2b11b061d3c08983f91cb21a5421b828b1b9908562be857b29150236438887510a6228c046821519f21d3c21b42b18afa15ec85b84b511410a9ea46887f22250a6e35d92a084e71f0c23642158afa15ec2a641fd8096381a0eec51d0a062b9a04cc2c905be0a84013405d80962a9402e8215067602645e9833f178a1bd40ee859917c907760fe860703ba2f840138a2b01322f4c48f897a83fb02645e981dd17c21ed410a8aa5067e2f140138a2b03a601743158be512f6193c0fe886526961af448841fd80ba085419d872683bb02645e9805d154a085419f8bc5069237145b440998712085404c8be5067646240ee8bde8133085404c81fc842b07f41398bd3042a0e245f24215842a009c51580bb154a216422f8be10f4e48d2139c02714562a940e983a710d61fe40fe806f22b608562298bda83fb2a9428e8bde83f34ccc8b441e78096473a0eecbe1004e28ac1c39203164d01765f185211549009e013805d08c22e8428e8a9082c719948fb405d88c6118402e810b95da019e28e8c8080bb0174230810b00ce0cec3cd8b03069218340a28af1123e03620a2c6f50b31042e0ee81d515d5019e02e804b27ca21a4464810b08ae019a085c05d00964f9443488c908c21474420845718b5019e4208ade804f017407482a70216012c033802708c6051476a82bd042a099c2ef86210a8219a41fa9070828b118c0a2816329823844130416384ae2dac0f341458e3a079c227866904c2085415784cc80cf019c065853100ee385c971807f27a1019e01392e300fe032c8f784f8804f009c0f8833b07420ccc36786df0db6019c407402786760e8403f92e303e20ccc01381f901a64f42013c0f303fa01e403b80cb0742118c15c833302c6473c36786df0db648bc28e85370562071c29c8027042a18dc0a241fd8676118c0ef93af02c71af41d082b9120e0ccc93e86db10ca0aec46991731bdd042e153805d01d2118408580cb0742058c066807f00f214c407b94c105661e543c386750d6a09cc42d872116cd058e0b193e70e4e4d44025807f23b23b5405693b1085e07f20b1c3a103e20ccc15c9351272a012c8ec91cf015a14dca2b82ba82170e04065810b00964e449488e172652484403f816303be0a6c15e416388564f42085c0cb255208440ef80cb00fe14c4079816321ca0fac085831082c7032c1b980ad0842058a1b9d3b107421c9c19943379236201a15ec0cb29821d8415942bb87420aec19f88510e290aee2708af085731f6457542a7854e147455242a788c22f7a10ec46300fe0334314405d8bd20174153819d08c2147461f41fb80963f2a0f8c0cb04220d547bd94c1056601fc9bb41d786760af4418833280bb310c00f8be2805b2c645d08b870e922e9a001c45f005a0c342308003008e114c03e80830072017412f4003805a000c3de875f00761b6c245826683673e447da87a282430dcc4fa402d8ada1ef421687710e7a10bc0d98121000611840068389096e00b43298345276100b600686bf1b4e2dec3b881d7042a00b20ebc00d04c21fac30241b38f7a15b40018461001a10bc216877116f6369c35f83830e7a1cec2fc8857005b1f1c01641218ada000c217842d0f7a1dc45bd8461001a1afc2b687bd261212fc10e85f08007197c2b687bd0bce0f342d4857108c2000c3b88741141e0a0421d40038096197c2b685e70bc2117c3de87710e82369c27283cd0b8e15c41c484610e9e000c217872d0242501c937802109fe06ca090c12117462dfc58c8b87102a501a090c1d70dae208486782ed0e46161c37d82ff02ee04843c540038cbe15b42f385e116f60f44230800d00060d540f88584836720640fd86ed0575000e2d385ab0bc2197c2f383cd0096000c2b68da707a211842b894070abe03743c4822714660982001c2290ada1ef43b887411b4e2dec272874f206a1f1c93780030b863dec01082b909fe16b412a90cf0eea1cdc40c87e1066e06ca40cc819094212e484c48958f461c347d2443b941e29aca03406b80d610ea259c06b096511c60358470856f))))) (q (q (q (ReplayFast.packedGroup 6 0x96434a861508c6003402593b1011e04c497384cb0eea117c36584ef0e1e04440d18091960e2c3c3ab853b0c6e2c02047c04b08e90126093809108c60034024891d0545012602492490d2a0964217809305a1012630f861b28de096404781ad035e035c0248093056e08d472d40498092118c006802b021211542ff40d7824e024623180dc811f049c024861f0c3651bc12c861508c602440248463001a16f406b808f012612240a182b681af16f487781070056071c88d8109088e035c2ff41278312060c2de8463001a02ac09382a38262096402594e10fe50a2e025847704e23c3210ac5d71e4d07f6049927283c7177c213862481d30a84074916c83331d743b281990df9002600488bc835300241ca41a7801206a2053c1a7014e3f6a0d3c041007a3e7a0d0c7b90745063621f85c3280d061e025843c82f71c9c9f341678bda40a2080c60b0d7503ee0c3818c81cf17dc3b9923c811b232c3fd4009801203ec266400981ce108c08080e700120234258803f07f239641ef84351cf10406073804300fe48ac0d0804b1bd103ee1fd808d82f60a9a004c0e70012059c004808d01f64b9c04680e70092062c71783090202383a0c5c4c70d3d0406080818a81f7063c073400981ce023400480fb0092131c35740fb81ce069c07d81a11a86194407340098342039c0048d4303c6194400480fa83c7002407381a781e603ee1fd8cb48013078c1fc83fb034e07f407384e1001201040738423086a334c1ef8ce2801300340738049222a068407385810afa15fc21182a310e2214c4488473001203ec203802b00be390a0fec1a11c8e3364733807f2929078e0f183fb1975078e0d080e701e652546be41a781ce125c25484331cc506861f681a102f60fcc71a41a182f60fb40c5888110fa0e1c6d483f5090a332a0cdcc930bbe519c0fe85c48317039c21a8423080a38ea0bdc42f01cd059e2178d3c81cf059c20f80e71b7a05ec1f582b90efe1604229846108be062c0f181a105622cfc6188a4b033631720d0c3eb01ce062c0f1845f08c2114c6de82b90efe16042bf8b411866318c526819b85c60dca0c5c0e708be1184229818b1b7a059c15c877f0b0215f41cf8c3518d2293c171837302f60ae414583b910ea228c2be857b0a9e0a3c6e8418b82ce062c21082b907f239e20c5c1670572108415d417b87d6062c15c416787d60ae40b3817b031712c4245417b8516059c0bd948d10a621c41f582b9054608520bdc16707d60ae4145857d0af6395c6a3817b02ee153c45188750546360a0b3c0e70aaa059c07385810afa114c62c417b87d60ae42588d4682cf124c07383eb0572023420684971a96114c356848f07f20fb400d8d5322ea350a073c57d0af6039c0b38b530b02319c14584570142297a073c2b9011a1af43be85810342066c0d387770af605ec29b841f0ab615840c59201057a316c6428c1d08ae11545298c810eaa23a447088e70ff22154464836f04d246cc02e871123b60ff407342bd87d60af40258d32857b062c0bd843105720f241458e6b094a0b220c5c17b0ac2156c21881670b0215ec0c58b4316922d7424384550665062e0bd855b02ce0a2c2bd818b07a2115c359418b82f610c41f5828b057a16042bd811715c20a2c0bd85610a6e1dfc3be857b08ae11540508a65041a29820bdc17b08c6059c14585810af611545a180a114a105ee0b382b9079202340bd91e1081e115c21f800d0bc61ce43d7925b083606dc3ee86ad1ba611440f0818b08f613a42ce86970f8a0e3a0c5c77d034215fc2bd8c2114b632440c5915f17cd07862f187650cae14ac2e2417b8096059c14585810af62d0c570817b084210540f0828f05be0f4432c8db882f716042bd816716862b8415c83c9011a1af43be81a10eee10fc39c876b083631bc0bd83d085bf012c1f581171a65085610a8d2a83c30fac1458d5702ee39d20b3c08d03c2115c22a800d05be178c21084310736059c3d7439b811a0b7c3b5864b03c2115435e877f0efa15f43bb857b1936327c3a988e71192220a16fc1e108aa0ae42be857b05be158c2bb85751936327c63e84b107d6193c6ab42df83c20fac15c83c90afa15ec713843f0892103c16f94550735121e1f582b90962355a0f0c1e10afa15ec2c08c670b360fac15c83c9083e121c23d84d2890f15ec2c083eb03c2107c15c8c5b090e122e2548d50890f15ec2c08c5b081b12c415c41e18afa15ec2c08c6702ce166c1f582b90792023435e877d033615946378563087e06543258ae103c205f461b86ef18050fae187808c82032124080439ba5923272158c8af0f0a0ac21b9c3f917f10b7e2be857f0af6166c2078c8a857b0b7c6ab42159b1e08546c142b9854e1074153828b0572012c6f642b9811a10ac973842d09160a5c6958d8f095a0852158c78310dd078e2ac816703c60652080c6a7020210320fec63b062d02361b982b1057a023415c8d2103fa10ac20e8d17290e34421b9c2b1057a0ae40fe842b0956345a15cc42f05630af404681fd05720dcc1cd83eb1a1238ec71984b91a7a35dc25a881d090e0ac225ac853084610162028e2a87370e6c1f5c3fb06e50e6e15c82bd011a07f46848e3b07d638ca1b9c2b9057a02340fe83731a1238ec719839b07d7521c2118e2a87370dcc15c8e33095607f21b9c1fd095e) (ReplayFast.packedGroup 6 0x18a431085f900a504660958118827f492412e40b3836a19c4231800d027e0c6c3098049046a0ad432287170d5202ca11ac357027f04fc0dac7c10ce2468c32a8463001a1f040da414189ea13c40a0917484332c3c55691bf1599084e0258f9c83c74bcc37541b5894e0a720d1d303245905ce7ac82190659054625d908282572ac41a6834682332fdc60d4103825e4b9207ac84b1c96357a075c15b04d61492057c65f0cae0cda054c0ad23b1026e0258eab01ae3a2c056876e809f0124130401988ae3ac41cb400f8096026c07a846300fe00640278053075603b400785f3015219ec159931b015e1fcc42d83e28153118c03f8019009e014c075409b809e00642f9807f08c6014ca04800f00fe023a029c0cd04b9013e012878f0f0e01fc0fa811911be014c09580cb055e084c027809b24820f4a04dc0f5015e02a4081802a809f04ac08c8213019601fc00c80cd0622013c07a80af0152458a027c12b0232084c15780cb00a61e1c46f807f00320334012800f2482013c0a8809b0842501a0a8c1f5242a00aa095c45700fe4f64231800f0be61b0433e82d080a701fc231800f08c217cc0ef92ab08ae4aa459580b1036e183c09580528233118c2f9940927b2003c03f8119055e0b4208cc46301d70eac2f99228803317cc3c7878700fe118c2ef850703c6384400c81190dc203ac07a80ed01620b1208cc461003219042dc84630f1e1e1c0f182290a0e4c0c03f8e110716177c00785f30db61b8407584330162012c2db83070d6a1a449b9837910bd03ae36d86750c821e1c981838b248216dc5e8924103be0c1c6ba80ea820302c41db401980fe118c3c7878703c638441c585f30231003e2f9807f08c6375c59480190716046423180190a0e01fc5948dd725ce10ac21792410906178432086750db61b8487a825d001e164c3c782ee801f003c1ac40198f2a1e1c2318dd700fe2ca40668724800b00640808004803304042178019086a1da41b1804b08c6020c97841018f82118c00680490d260544080912f0a5a06dc0d783a505e21f3c38b8f2f06b9040621a8613009200743e7878d02021be41ab803a82a310d4349842f003204fc18d90b9100a0b4209fc04908c623aa08dc04908f10016231800d086a00143e0835b0d3504063e08463001a19c48d190f90d520d7200dc65b095a3e7a00cc13f003211542318eb1086a1f0400681010036046a09fc4551d62118c32882f080331154219842f0f82118c006801880371c7496282f080330bdc30986190d2645d491e831b0e2e06d403193b52616006400d84ff0946136a08dc6df1a0d040623586ad0cde2f3a07dc13f1e9903464798f6907ea3a52059c2950501024e1ff8f7481233d341ff8e8a810b0c2c411405580b21142024c05508be012202ac04b0c3e1e9430f845f0222021430d86150d2a118c006867f0452024c12d86990d26501c18683550fea11f405985c500aa10ac316864506021ac439b80d70eea1b2c04881a28167187c22f81110d2a185430d80850126096c349869908c6003414385c5280e191418086ff0d621fca049c61f08be044424980850c36185434a8463001a08a434c8693046a1714305902d01260f0c09280b301a23c347c0814d01424ab48b540d1852e3bf40a682711e8610ac1c48cb31e9502ce7f38fa71e9e09c40bb9085015710ac84e409384521a5422a849301263f9c13890850f6209747708eb10345024e1148695010a186c30a8463001a187c34c845f0d2608d42e2902d08aa044424980931dfa3c340a682711e861704a0387db09861f5a049c61f08be044430580850d2a118c14b8055280e0924322857506021bfc09040858c3e1e9430f845f0222024c30a861b085e118c00686990d2610cc14384d30b8a191418084ed0dfe1ac421784630fe628cc02c8043021e024c23180848127187c34a86150c3610bc231800d04521a6434987a509260a1c2e2845f0866108c088853f0c1614342f28893022202ac05990ef01f62132048c5d504761d442cb408784e2421202ac7b100923e0434a8fe70c36187c30a8463001a3aac018814b27ce044402a80871fd202442158fe28123044404887510a362c22043c4dd092613242618fe31fc203fc0438cb302ea046c3fe889125d20c1c7eb408788c6003422a841280ab187c9f380491f020e342b981251fc610bc0bb8f0c8093021c0498049003208e2024c09302a2012430d861f0d2a1854231800d036a034408484e9293208e402f825d27ce482c23d84c1156610fc1a18699062a05cc3ce805481a3187c9f380930c2a1a540a881b509ea11541f3801b001e0124962861b08c6003429f8101025e0974231879d08c60034068837502e506d60da81ad08aa09b2049c04901260504231926b06160972049c1510c36187c34a8463001a13dc279853f29320a9c04982a2854f13dc30d84f30212118c00687950f0a18541538637025e13fa153c463001a1a5430f815109e613dc30d94990a7e4f9c16784c124a20922151c43f09824f9a0a8c42300921a541518151114d0a8e30d861f0c2a118c006831f22e2191c311847d27cd08d6201846b0621071e77081a387ea42320c4c14d109d060e02590a5051a414a019c0331d45050e1388476824f41bc7ec907b0b663e72083d1610771035e02583988093012430f861b28de)) (q (ReplayFast.packedGroup 6 0x38c52a80a1009601bc1c18c8912f621ac3fc80de828f0734576828906c6042c0a38c890db609cc15541cd82164f0414441659902019c5a580e302ca29520a3c0e314aa31044bd886b0ff220440338b4b0142012c0e6815b02f2037c229814705c23172033caed053a019a155c50b18ed0a7610181d98a42321a071caed08c2019a036c06701c62d2c14e806c81c729541a482dd03b215c464487ab075e21ac3fc914308a63172036c34914aa0b740ec806d0fee274a036ca5500da0b74071429d8142295206fcc4101be114c1674289a6ea2bb2140c3090a4e148c66b42418502147432142058fe202b41028229086210d4216830d00960fc418582ff099e0b0c288420b861a0332102c1a70fe107ee12086fa834f118c0d341e989b60b0c01341cf803a4bc20d3c42d008d05c619e833902e105162f082aa811b18343c0407d80fa01cc03889fa80fb28640378a9080f70bbc1fc83f0808f012c00e81c50bf61fca00bc01701361fc200bc389039e069c22a8133039e051498b8cc5002e044c0d388bf116a4f2c33084370c7a46cc22b8055008e06bc0e9807b2622089c1da832c808f04cc00b81cf034e044c9e586610c7a015422b84372366051498b8cc5086222fc89e878524d601ec03e8047011a06f422e93e2811b115c21b88b503a602341839384839f073c09941d39ba61b8a0e7d43500961a5422a842d04be3ac49e841a7826610b40258145262e005c91f93d0828b05142f1861d0e4d051624081af28b200343e28017117e051431e86390caa141495389c4802f08d40d3842d002e1f24419418f831e04d20d3c42d0f8a005e89e81af260608d49ea88bf002e051431c86550c7e0e7437187fb04b9005e89e81af260608d445f81a70b6216e431c8655052a141400b86e304c601a41f484e90f31069e11a94f30d2a115428a82f0828b069c0768144834f1f1418841458f8a0a2200dc65b00364202076c76b009203b4a1a93170d9e066a076c0ed001a04fe03f93d4822f1bdc09f40ed80921c7419940e594ea0d2c53640bb81ca051402580ed170a288454b80e517462e3c289897b176e21ac3fc8a97170a28842298b9b01762162076cb8514422a5c0e980e517462efc1c68b21022e069c5c783831706012c29a815b02f2203443282f7074e03b40c941a781ca05165d18145176e144c54b41658a920b22072ca9707ba2a5c0e7816503f62eac2298569035a2a5c2b894551d6251740728b7882cb05945c781e90e0e08120b2cb8502ca2efc1d087ab034e2c842a1829d03f7142c54b41a78742114c5cd8b85144215ac0fd8233009625d20b2c56700962e1400e81fb1db9051698f8ba3152e4f6c28c819281db0cec1c481452609039659083831706056c1c48b8f0722012c0e5885d026e0cfc1d3886b034e039439f820b03261ee436d80ed02ca0c0451080b901762db433d8b9a84171c0c0e7c521032503960728b85144103963fc88ad1642073c5d9820b176e114c5cd80bb0a6a0392105c1cf0a7a082a184c30921a50cde1a68c30866b295c4fd834d14810ae615c829486670a543b58e0c83f323ac3a1874703f10c7e48086788597199c165431588c61d8a188d2450e510a7614e8b8b1766287422991e5172d0a7614e8b8914362eac8f28b948613225c2944151a14605447d2424f860e1362121d33b049e090c75b4041856a00ea01ac03500823aaa0c1c1831fd1096e03f825a8607026c3d442938db20a4a019c04100650bde0ea876682db011c3744023804605b2166c04b059902fe05f846485df012c2e642e38976163216fc7b906690b3e05d8c5c858b03341b34193809650045dc82c507122f0422f846108a62a645de8a23173a074c0c9864f0d850b161629265059d0b46340934a859f2e441628bbd0f6a2a640ea90e717220b145de87b528022ee42308453144637545ce42c9860639fc0cf84e711510b1654c845f0a3a2ee2102d1890c52026c04193ff1b7a21ec219820483f715e454b41d183a2152432781fb0ef637f215ec6f30ab9033e44380cf02920eb215dcfdb1d560ff47f242b98c82191418d42b78a1e13f215ac04904cd0ace64082e3187d0ac64028d54855f104422841578f72055c18042378d0a38fa076c7b902ae1392075d14510aa03aa04dc09b0b420d7c00e809b03ca0dec375409b86be1ffc04d82d306c2118c31488a5280e10bc1fe82d481370d7c3ff81e51076012c076842d01360fc411b87ff0136012c2318629055d08de11b82af87fa1732156c0731409017e2ef81b480ab017c02a42ab8bee06d2153c5f903690a8e020879e807f00fc01e932a853b154c15842958b6216a40da42938f72453a143d1cf155209e4582428195f6140c584426d97a2515212dc463019a23c207dc73301f5025e216801d04b63d3c4b180970fd610747a3862f0e663d3478685cf04aa3c8c2f7805f018e385c22b865d07ca0a4c275836906e23d241df8f3e84b710b420e825b21260a5c7ef425b803a095402f87eb018e385c399842d01ee10ac22b83e5247e44142d885eb07aa124c8db94070d96127c51484eb04b60c2c352425b852e18bc2e48fd71fc21a9c00541958b2a0652124c1df287d078639c876508d6078207ac27901e908e61558bd4846b177413341b58c4e012431040d5808e00e437480d5055904ae2f0846300fe) (q (ReplayFast.packedGroup 6 0x3342594097863a193c246405381c20064133801901c2118c2f088330032115c21780e100a6025c30b842b27aa107492085e10d5610b4007811f014a118402580db0851038600c803a80eb115c0b1400788ae1184003833b00ea053c07080f902c7070473240f98032058a070c075000e0cec21784570032118c0f281a3225a2f4407c8785019205ac27b81c106760384131416b829e19220b1c33b04ce0d120a7c019085a001c19d80750e4e4b9c48b9169085610bc20e8461248214cc2c98673297632ca095c12b028e07543cb41478596210c9a5412b98a62f548df8c18823f185c0d08147100d036e10f8241196615242a1850b191501d6025807508ae48f42168019038d029692081010262164a03ac0a5079e01d42f0800f000e0cec215842f085a118400c8bd1213a3b849ea810101b605140ce812a81b7185c37983190e8a047a04bceb104da025a052c5e1001e10ac217841d085a118400c92f50262005405285f9012e490484e86f3063243c43558378814b01d4003833b0032097203ac07508c618a4478842f003209b203ac07508c205a203ac007067610b400c846304520ea4003842d003201d485082511dc101d6126824b1ded001e03a83ff00ea001c23180a50176036c04d804b0d0e058c467886d1a52053c546416388c602ec23086c526490296216801901de001c217842d0032118c28080a51e3a3a5c1178f2a814b001c2318501085a00640528eb71d8608ac77040a5800e040c2318501085610b40529013045e40f2081c5e1085610bc00c81030bf9029600780db014a087418d872d013610b4230804b02c605ac0398a7515ae065c29e858315a905ae231919e82c711845b786070d8a1184231807315022c140bb8dfd0a8e08242818b0d01c62bfc15e8af681b7001c216801908c6058c8578501042e001c231842d02c642bc47886290bc2118406d9499294205a206dc0db003210b421580a5083a42ac2178f5b1dd600bc0b54163803210b41ff8eea814b10b41868ff3085a10bc7ad829120f101d6217842d0032035a003c42b085e1074216801902c60c34973822901b63bac8558f5b215a084c044802f02ee02943f687e910021f8c4228189000e01d20b5c089215a42c41098177014a1fbc412823b1fe5058e00c842d019a3bac1ff90af02c60fd4854416388ae3ac4029410d847230da07bcbd109ed03ce00c81fa81df090c97040b38c1218340c940978bc20a9a036cb7b29521784036408b84ce064a03fc5f50be6222ca1a40098e0a1c24386800880f3189405981b480a701fc0d2805280ef1fec9e8401982d6007403f86c900ee006400e80f301020f1c2308111062a115c2e094070096192c00b82f902c6022a03bc09700ee11840924077812e4fec04b84611016007403b80791181025e0b5801d00fe1b22040c205280d006602581d908560074040801902d611842c7830b09a9020600e816b03b21074215846103ee01dc03c80ef01ee01fc086808121ea4f9c2d582fb0add0206079801d015a0764215801908c203dc0fb80ef021a439404b80fb00ee01e403f84c504920ac4092941d08520a5c040401983b211840b5807f003207e4393817b1cca13143eb41f980fe0e5c00c81d9085611840fb816b003a01dc03c8727022205ec26883bd0222399431185b104ee089a0ecc0ad01e611dc02581d900fe02b41fc90a1052e3f920ecc0f303b2012c7a1816b01e612bc7a841d9815a007411480f3051505ae186816b03f203cc0ec940683f3076400e80f301ee01e407786e7060e487c1c686e708e24fb41c1891883b31dac0ec807f003a097c2f1807701de118c096943508c20064732822683b31b6c0b5c16b009601fc186801927a105ae00e807700f203cc07b807f25ce179c21590f5083a2f3421684610dc20c34662943f02d6224c365410b8f72042a0e6c29504f904fe186800d027e0db20d2c30d04b905be39f816e833b177c14a92f50986188a06fc0df2869066630b87130e320c340fb83230db9065e56e81d114e905c647b8735118e234c8c74165961a09e4557415f8a8a152428e8a78828f0a5439e8316820b2b840828b0682731cdc0a580d6820b1994082403f807e3e12082c7ad0d15037ea57819880db07d42fc9141036a1f4c87a86110da20412014c029071a051a014c14702723074033806d187e294c1598c850e6a472c43588650ff2223c4698aeb0052067c0af8c7d02e2059406f417186c633ac5d040dfa72a2c4473d8401239a316a014c139183a32140368735187e294c15991cb10c621541b7826900ce037c327805d005246cc62d41658d7a463a0a3c06d02720e3c0368c3f00ce04e460e8a5305662d240ad87b5001a1b6c35995030ef214dc62d814728ae192c0ab91670cf601720a3c0670e5a065c0d2926100b904e60338a5300da30fc3da8aeb00de47ac1c08b4880db4f6ca3081650d662d241b08147074206740b887c500ce01b437984fc80db00342cc87b3190a248c327813918fa47f462d81f900d905961d0851d0339051ea308a0927b6294c1c48a5903a2019a085d3510e4a4e540ab8b7a81bf457c529406d80ba19ec180406795da07640338c410216037c0b2406781c6019c05d806d15d9042e1c48c8881bf019c05d80e315da01b49ed8c4080cf051c60f81cd18822bb408580671696) (ReplayFast.packedGroup 6 0xdec00f81e325be008404381e525be007c1bd809906be027c04e851b185d027e28d8218813b0274135851b17e1027600c8ec502a6410a04cc4631952147c586408788c6019404c8a81010e2b2a04cc4630132147c5af40998132021e04384168133118c28f8c2c810f39fc454880d0a92364c14788b080cb074428e8064804f00540f2837b25be118401392d5185101b61e3843520f1009e010801503ca0d7c96f801f06f600640f1804b005a1184231804d078e410c21a826b004e41e2026c73507261184231804d17d22fac304817106620022026c46108c646fc9e6402d88c200642318b5d17da2c246528ca71856199c60981cb02b609ac46688c51d8a410c40880eb029202dc0bc4015809608a4010846116de0134036802d08c632945ac8c4f0f56001c00a854b0132027421a8087053d0266036846108c600b4652802116b200542a5822916de013462780d910ca20d4003809904d202b40a182988133005429b846100422dbc026806d005a118c6528b59189e036443588610502326c5828019071e00f634684210b7e0dfc067401588c208a40108b6f009a01b40168463194a2d64627845718d6036443588610502326c43288d3106a223c4ee89e1003248743ac872d0ef61cc439786bd019a00f404e809f0146026414c8269106e005204cc5d903fe207442988b308160f6c221403da43a1cc43bd80d910ca234c3ac886b10c20a0444788110f560a7c5fa817f0bb200f40ff819f02b20602016c45708c20084036804d16de001c00c80991672314c61b8ad70f4e199434488cd119e223c052802d17aa0434062919d21ae544c100840107ae311c1608bfd03520574626868d086242ca052c06d08c22b5c026801908c6032c2908c5106c6029411a812c814b0064770815320f10266003846100321ed40a390e7269621a433188c901520b5c343406d809a00842308b6f00da014c22b80978132025c154851d14ed0266154851d15c9025e2a482d080db008404b404d804201b40268097811a024e231851d161901360368021009a014e28e8196809b193c231806d00a600842308b6f0a3a05948e78609009a1d5c30383631aa901b604984570c9e01b2049c46308c2115c029802117d232945ac8c6b189e434c0e1886b10c6309c4479145233a544c6ad8401192209a41478b651072025c64d868d08660dfc1e34053800e118400c81f108ae014c3278093012e026410590c68133001c00c800f2982095c75893e881270084046c51d08c2118c5408b0512aa2b62029c4570042001c00c846300da14745428b0d15ba014c572406d8042001c230801908c62d740098ca518a6014e12383c4809b193c6f7402d88c204aa013c64f17d100861c6802103be006423184350eb648449208431018e03240ca402183be006405883810dd6501a00ac461063a0f1a009cc6b0c9e31ba003c42f0032118c0298007002a008400785e1061a03341d588db00262f44172401380a6026c2308021061a0064066810316de236c00392f5002604c40078607067610ac231888d0366009c07180990cce34dc173402180420c3402940218856014c010804d005a10b417d94570032001c217841d08c2012c92084290b2614cc1bc402d8032033421684b2804300b4010800721ea169c0298019243e0334215841d08ae118417d835700da1bcc9c1890516221adc046903b0a1e145c54a408d895a12ac3d1406d800e008423082b68043001c87a85a700a6009c15080211bce00b600393fa8043001c23093e700a60c2c0298019000e487c066842b085a0beca2b8021085e17f2010c46300a6026c003809901c6009c19d842b08c200645b7802d207637bc0af808d187d005600a85af21e9001e02984610032001c0fa802104c20c7a010c46306da04fc066400780a610ac217801900da001c7498021061a096c212402180da10ac00c842f000e024c7494007814a1b8408080f300da02940298007085e10b422b8461003203343fa802106fa036c26e80bf047a3ac40684021885e040400c80530fea029407c806d0e2e096c07b8019019a118c107871f0e2e1254003842f085a11840b487bb0ea20904149849100420a0c4b141018616014a079c0190201036e12081690ea216ea036c0190202029437080a500a610ac230801908c6033407c806d01e61254091811f00a6006406684630756083c052825b0e2e03e418d83cd079e001c215842f083a115c09e81410536155c72d84c501b60a5c8cd8eb3202a3e247f585d108dd048e0298019019a118c1d5820f014a096c07c831b079a0f3c217841d0e9e048c14d80db0aad048e0298019019a118c24a84610856047e16c816881e7029407c806d00a60064066842b08c20bec08f846901e607ec0b440f3829e0294029809b067610ac23086f310de03cc091851d14da1d245464123963e048c5c6414f814a10b41be8461040e03ce21580f2823f02940298019019a10ac217846100322f440fd941502d103e6007903e81b70ddc3a6406d814a0f341e78053085610bc20e842d08ae118400c846324822f4407c8eb10fa601b4a2a82fb0a66036a07cc019085e2f4402980cd014a10b423080f906fa1b5c0b484dd0de602fc27a40f9a98210bc029800706361f1c4b140a580a6029404d846100320444887830d0589029621680190986)))) (q (q (ReplayFast.packedGroup 6 0x11e0f68008807f0054081402d81a6030a011d4e1009d006605180711535003e00a8739018a003c18b80de801b081401d80ed0391002600480150032383431f803f016246cc2168017116a50d408193170c0e10c4118800d01e6005432580670052017401686870cce1f9c4668d2f018e1fe429c806f03b5003600a84310012006421688b5286a040c26d800d0162113421a8e0d0c7e005c2ee8625107e0814011811707c20382016c0150c96019c014805d20c2199c30088dd1a5d00360048015003202c421688b5286a040c2ee9317001a10c40de806128aa1efc016403f8012005400c8e0d0c7e005c01f808c8033005400480630bc610b43808019286a4c4421b8205008e097c0be87fa80c70814393801900120054a1a8069089a018a034c0190012005403480170f9a081412f801527b2044c09680a480d308140994061802a00340db80ce8033012c03040098032005443c804b0012018621693d08013195c32f82050012097c92480e3002a02c4445820504be01a4924889d0195006600482050f72018412f865f0cae02bc00c80f480c300241028015020210c40854009840a10c4004876b0215002600a804b0cae197c05882050c52002436b8061085a073c924860308b5002600a8629016202ec0c9804b085a10d42108441040a10c400a80b3039e41dc6fc9083213642447a6844b0112049485190b710e2214c20486330c6a0022052c20504be029498a40cb8cf60d62052c20504be05cc9244055802a0bf201fd1b3016100e620e80d525a203dc0b680590bc200e433b8617007e1b34399935100a900fe05280cb055d00ce1518033007d050683f8fa12641001e0038236827f001c15f413d800e063a09dc007066900a60038028801b001c00681d2821700340854137801a055a09ac007055904ae00387de824b00340f04123800e07f2090c0070269047e0038d18815f0034057410d800e0ca2082c0070241040e006819a8203003436a407d800e01f207fc0071c7d03e6003868e81ef001c3f540f5801a13ea079c007093903c600681b881d7001c40940e5800e1262071c00d0d750386006891c81bb001c2af40db800e037206cc007113503460068384819f003420c40cd800e27d2065c00d1ba503260039118818f001c6fd40c5801a324a05fc00d02c102de003916a816b001c05a40b1800e119a056c00703d502a60038a008057003401540a5801a1712051c0071409027e0038a40801b001c006409d9b5e19041ae4099813241ba04dc035042902667ed82451dad025e7f482451dc5024e62f833715bd02360038a44810f22141424083800e49aa03bc75105c501d614a806a80c3108403040738b4a30f2032c08901fe1f543c940539fba0fcc7f2404d861e1cda01ec015236d00b627e82b703b9009e23180830092097ca7084630106012411b80491055009607283b30de10086a048015885a005434a882a803f05dc25c8445047500663ae852e802b081422a8eb105e2115400e8463258a081475887e48027061c38682ee801f0c5c24d4007801e001c36d86e727f5001e0038013034d001e0078013004a001c00c801f002a0c2c25980210e2e1f3c07881e905421f1c26f4021802a006400984b3001e1ee4003881b037e115c22c8274803f004c00c803b001e14dc5bd802108c20e245b78013000e0064231830b0966515c00f84db03d20b0c39f860700ce09e461e401f9b2a003a00ac0e10027004c0078021000e118400a8269003e0be418a812502224f9c02587b523be1b9c435886310d222b442a88c9004e115c01685210c120412016c6e7269232741c191f11851009e28e94850a364d24580401f86c60054056800f03ee1b6c0d085370d72004c23082e703ce15cc27e4015800e006400a801f06c6061200fc015001e001c230801927ce012c37380cd0435005619d800f004a118400f801500e9007e025801906764f54007802523b2001c00f860700ee099200fc33b004211840098b6f001e007c35c82f901ea0c5200fc04b06760084230801316de003c08882e70db6007c29b810a803f118423181e7050e0c7419f8279178d00564e0813a80270e24007c463001e009c2308ca500422d6458281cb0026313c3d580150096439c435886110ce202405d8349000e01cc2858c91003e00b44928c10805b072c09b81550a2e045403386e109ae11a423d85271935007e2308314802711840138463001e2c1400a80bb0096001c00c81e525be328c1a7809b0606431a007c027002a012c01084610032003c0f292df003e026c1bd81e3005a193c036804d17022b241a78c28801f012c230846308ae003c0098665007a1834476897317f229fa01ec64f1775003e22b846116de012c00787b521ce4d2c434866511924d6c5cc400f88c200642318b8d16722b5c3068073001e02b4a1a843128123bcc1c78435007a46e2007c461171a2b5c0398457186e19943068c53167200642318ef7071e003c31487cf0e5a1d2c8dc820c804f009c0298087003e00841bd8064810f014c00a84630176026c181832480a7009c010805303a2012c04640538096118c04380531675021e2308b6f08ae02343278096804f024c00a802729be012c28e8add24fa21a422b88c910822b92013c01f03ca4b7c231851d161a0dec04f4015804e012c00a801903ca) (ReplayFast.packedGroup 6 0xfec169400780963f84146904a800b004c0258009003e1d3c24986e7000e001401280290376137c0c1803511ca015c43a86a3118612f4a66830b060a1c3c8324029823e5332011c0c3004500960028009002600861c1818c800b00240098021000e1b9c5bd842f000a0c2c26285990392051427840058012004c01080070dce012c1c694070eea009400280450086024409c870b016d00161c186e71b4e2dec00281cd028a02f427b400587061b9ca2b836306ae000c00287c6804b0024003801300961b9c02085e1044a016a003c383004a000c011803901ee001c061810d019209ec04040258012004c1c1810d0319008601280210012004c21785cb02210096010800900260e0c37380230222501c016836528ad008600980090dce1ef43b8873b0b12000c3df40138ae615b41c683890a6e012c3b6801300ce15849f38029239e01ca009c42b0866002423b84af0ee900263b58435009610b4004858b040a1d3c023941b0026084c218906f20f641d47a0855110e64442009c047086a00241029189071a012c21880130042009c0298025016620f2010c20501aa01fc010401388620814085865f0862195c21a838d00ea01e444e838300c24884065801280f3002410291890096041406593e080c3002410291890cbe195c1c680d300f20dac10882f30706018203cc04b085a032c043889480eb0024102918908a6012c216941b071a5334095813b00ce024c3bc8c42808f04541c18205086a011c1e380090f7a04cc2188591035a044c025842d23120e3432b810b01e20464066810506d6056c7a183fb0599011e3ee80c9008d01c6038813480df012c0944005800a027a033c00500cd00a6002802880cb001405d405d800a20ca02dc00528990156002822080a700141194049800a02a2022cfe5085e3d3402082050089010600387270da60102022c297003d0106176808a805f3b8c3a88edc80573fa42178790804f00143144023800a02c200fc0231dc2007c842802701ee4232013c0231dc2007c842803907e6428200fc0231dc2007c01590a5004e125c2549097213a1ab408480451c32062a013c005005e41e401590a51fce008c77080270bbe010411689cd205d01061388fe6805f0124015c0231dc200ac83c8817004d00ae015902f095e10ec7f3402b80463b841fc801d04b24282011c3fb210a10bc7a780051fce00bc00f83fb210a4b9c85283ff07ea42848468131083a10ac4788145098a424c84e822901ce425c04485230882101c44488272639007e0118ee128623e9c215909d085e3d3c0bb8fe70082007c01584b900930c34852402b804603bc7f3826f003e00ac7d340419f4e008c770814b015600147d3801f061a429425c85e100463b843e9902f045e08ec4128803023a05dc2178f4e803f00140118ee11f4e41e40a483fb07fe0fd484290a1211a10bc21588f10bee05147a7909d04523f9c00f90a504a6501a01ec24504e1008e7d3801d0046428401e80f707e6423201ecfa7003a008c85083f92109008e11480391fce008c842402b9bb60bfc836402787f24282011c4b104e100561868132800b009c011802b007a0d9c3ff80410056117c0028023002a020406b830d06f60bfc18583b1044601f408883cd07b201d4057404180821ffc3e4803d005600140118015010211dc06b830d06f60c2c1d887750e6e12ec03e80490ce201d402a40498f8e0d4c1529247058e0c02020c02300560d9c01ec02b08be115417f82e8804f009c020402b8f8200ac01e808c80871b6c2ed403d805619b433580d080571a4c01186190c2601e4002811b002a17c43e7402780460072002c023003a117c013800527cd009e020830d085e0212011c023004e010c01e80c90056016c02c80b5021e008a01ec0eb004f008c21780268047008c01e8027809220a413040238046014c0138255225e14b40d78095036e19c4197806f08be02fc9f34053804619c4197803d0092457402a8229002a009c041804b08ee1cdc17f830d071e1dd41b49111097621c4138884724663f5a01ec04900a60174029804b0079014e0118671065e03fa01ec03d00a64fcc1fb832680a700f400a83411dc1008e01e801500a6012c0328ee100460d02032c0a5007a012c029806501720fdc14b8fdc81730a5c75540a58096014c01e8e8b07ee008c7a2406d8bde059a032c05300450176a70826080a7012c02e802701ee012401e801501f6014c1f980c080bb012c01380c9009200f4114801508aa501c23b830b04fe0fbc39b85b1061a48fc84785b303dd002e03284a10b3e168c005403d80ba01b4217803c80db01240258fe500920c2c025806d04520c340a8827080db012417a403d809200f202ec0270569005e216800908a6002407085dd00c606d434180a50f8610e4063800904061f0c102846d018a029400b806900960054325843100da08c41e081ab035e14cc06787bf00ba019c07280d90cce451c05c82db18890386031804b0012114c9e8923f089d037e01c800681ab1b6c16f882d274604da04fc0b1027e43ac0614073966a027c03991d2819f00540964047802a011a065c01510f1003e076800e80ff005403f40c7802a20fa062c015086d02be00a94a4814b0054a06408d802a1a6a037c0150c6101a600a88b480c70054a1a406181d2215a027d22108fd)) (q (ReplayFast.packedGroup 5 0x1c00482290132009c381800b00de01dc04b40098096004c8ac80a7000e007c00185e504e207fc09382d5210e3b5c41287510292200c002811d153600240ba9257049e0e3c927804e800f00042178019002a000418580130096007c0019083102e1f2c00340198002012c00c8229021a08fa00cc04b003e0c2c1e480a711ca21d4461801d038a00741e480130002012c00f872b07f6009c2198703005e12f200ac001085e0fe402583ff021a3b5a009c001021a0004219830f0096007c0018011061a072417882eb0bf2001445d805e802310bc000400ba0f6007c2e9832b079621d421988c3289612f2004d08720ce3b5c84085d1006203f2003c82300090006001800100d2018c2168017007e178c062807a80030004025801f000611dc00393b100123c3400580110e6e053408380a10146193c024401180960024786800108ee007c00583b910ea230c00393b10ba60c3c3ba870f25ba0c147eb400b8002002c23b4009800e000423b8009001712bc258804d0ee9002609982290285001e0008477000e205c3d04007811e0006000842b0096007c186802b000e035c185804b003e1b2c3a885d10e6e11bc17f8fd7052e3cfa003c0f7000200e48db804b0a6201b4a03801f01f60c2c07f80c9052e1cdc02880591fba39741dd8369105e3f5c20e8fdf000e10ac3654007806e012c00f8297007246dc2e4862f001607cc7f08bcd0ee9000606f804b000e01042f086070856007c00194072762035c365877500b600043a8870300e2054c2558af100121cdca4c80030146012c182812f103e2a14190927880132bc408a84d5097a1f5c46b831306a1001e025842b003e000c97385e7280e4ec406b86cb0e6e0524003805b002a06642568004800f000c133832500ca193c00c400595e2193c033400380120c3437286db000e00149718055000601749ff400987060e240038005002600241c68da7085e501c00180ad002200840218007000a000c9f34021857201aa008c04b008200e42f092f50022064402d400780260024010838d01b6332400386e50db60c3402e803a800f0e3400281210026002402594210706001c81a8daf0246515c0118fe9210e09c4114947f0f6d008e00480130706001c5bd809d0f7a4bcc011838d000e001409081230066004c00483831b5e16e42d485b10b8640d4a2b92f30096007ca1080670c9a0e2406e80db0e9e0fa426e81d7004a123c8989329005251bc227402980aa049a012c0250d8e504c40f82ff20e5009646888d5112221dc1e581411f3d001e009804b071a001409080dd0012007c05381bb09be060c02b869d0d42001c247816f1956) (q (ReplayFast.packedGroup 2 0x10cc008801a800b0004219801300960004003801f000a047c0c181b109be10bc387875105aa12f446a8877021a026a002c011009600040038005064a043415d80090e350016000810d0096004c003801f0006002c7c08eab1fb2052426d80048017012c003800b1f3e3a7c01e82128017012c00f80130002) (ReplayFast.packedGroup 1 0x6001400b8005000601a40078205000203e4006400580020014249813d0096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R Z7256 u82 82),(R u1 Z4 1)⟩,⟨Z917,(R Z4748 u76 76),Z917,Z917⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R Z6395 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3663,(R Z7527 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4918 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2115,Z5847,Z2115,Z2115⟩,⟨Z2872,Z6712,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z426 1),Z3955,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),(R Z5049 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2246 44),Z6050,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨(R Z697 u30 30),Z4350,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5254,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7295,(R u65 Z28 65)⟩,⟨Z965,Z4781,Z965,Z965⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5694,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2694 u100 100),Z6458,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u22 Z261 22),Z3745,(R Z7564 u88 88),(R u22 Z261 22)⟩,⟨Z1129,(R Z4955 u76 76),Z1129,Z1129⟩,⟨Z2143,Z5868,Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z6736,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4036,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1361,Z5070,Z1361,Z1361⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6095,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R Z3118 u108 108),Z6917,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4506,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,Z5294,Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6234,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z7089 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R Z7398 u88 88),(R u1 Z45 1)⟩,⟨Z982,Z4852,Z982,Z982⟩,⟨Z1977,Z5735,Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6568,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3814,Z7783,(R u15 Z317 15)⟩,⟨(R u22 Z1185 22),(R Z4989 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2169,(R Z5974 u88 88),Z2169,Z2169⟩,⟨(R Z2987 u26 26),Z6776,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4114 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5166,Z1401,Z1401⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z6947 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4654,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6302,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z7176 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7459,(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4898,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5824,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2801 u86 86),Z6658,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3873,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1201,(R Z5032 u76 76),Z1201,Z1201⟩,⟨(R u44 Z2192 44),Z6020,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u90 Z3007 90),(R Z6804 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4186,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1433 90),Z5191,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u102 Z2382 102),(R Z6171 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3212 94),Z6998,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z787 79),Z4711,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,Z5491,Z1809,Z1809⟩,⟨(R u113 Z2570 113),(R Z6362 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R (R Z7209 u82 82) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7270 u82 82),(R u1 Z12 1)⟩,⟨Z926,Z4761,Z926,Z926⟩,⟨(R Z1894 u38 38),Z5635,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6400 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R Z7535 u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1080 22),(R Z4924 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2130,Z5851,Z2130,Z2130⟩,⟨(R Z2883 u40 40),Z6716,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3982,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),(R Z5053 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6063,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3084,(R Z6901 u82 82),Z3084,Z3084⟩⟩,⟨⟨Z708,Z4362,Z708,Z708⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5262,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7049 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7311 u88 88),(R u65 Z32 65)⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨(R u102 Z1960 102),Z5703,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2698 u100 100),Z6536,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3759,Z7658,(R u102 Z277 102)⟩,⟨Z1153,(R Z4962 u76 76),Z1153,Z1153⟩,⟨(R u44 Z2147 44),Z5872,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2940 113),(R Z6749 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4054 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1376,Z5098,Z1376,Z1376⟩,⟨Z2319,(R Z6102 u82 82),Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6929,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4530,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1628 u30 30),Z5299,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2526 113),Z6255,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7094 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R Z7403 u88 88),(R u65 Z66 65)⟩,⟨Z986,Z4858,Z986,Z986⟩,⟨(R u104 Z2004 104),Z5740,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2750,Z6580,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z331 79),Z3829,Z7839,(R u79 Z331 79)⟩,⟨Z1189,(R Z4998 u76 76),Z1189,Z1189⟩,⟨Z2179,Z5990,Z2179,Z2179⟩,⟨(R Z2991 u26 26),Z6783,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z579,(R Z4119 u76 76),Z579,Z579⟩,⟨Z1411,Z5174,Z1411,Z1411⟩,⟨Z2364,Z6146,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z6953 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6314,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7495 u88 88),(R u65 Z130 65)⟩,⟨Z1023,Z4902,Z1023,Z1023⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6664,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u40 40),Z3878,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1248,(R Z5037 u76 76),Z1248,Z1248⟩,⟨Z2229,Z6028,Z2229,Z2229⟩,⟨(R u90 Z3011 90),Z6826,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4212,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2386,(R (R Z6178 u82 82) u88 88),Z2386,Z2386⟩,⟨(R u94 Z3219 94),Z7006,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z794 79),Z4719,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5503,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2593 u82 82),(R Z6367 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3373,(R (R Z7214 u82 82) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R Z7287 u82 82),(R u65 Z20 65)⟩,⟨Z948,Z4769,Z948,Z948⟩,⟨(R u102 Z1900 102),Z5647,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,Z6414,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3697,(R Z7543 u88 88),(R u65 Z225 65)⟩,⟨(R u22 Z1088 22),(R Z4930 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2135,Z5857,Z2135,Z2135⟩,⟨(R u104 Z2888 104),Z6722,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5058,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2254 44),Z6071,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3091 44),(R Z6907 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u94 Z716 94),Z4438,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5266,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),(R Z6220 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),Z7056,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,Z7340,(R u1 Z37 1)⟩,⟨Z974,Z4811,Z974,Z974⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5725,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2707 49),Z6548,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3764,Z7687,(R u102 Z288 102)⟩,⟨Z1171,(R Z4979 u76 76),Z1171,Z1171⟩,⟨(R u44 Z2151 44),Z5956,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2952 113),(R Z6755 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4090 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1388,Z5120,Z1388,Z1388⟩,⟨Z2344,(R Z6114 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3126 63),Z6933,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4544,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u94 Z1644 94),Z5303,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2530 113),Z6287,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z7135,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7409 u88 88),Z88⟩,⟨Z990,Z4879,Z990,Z990⟩,⟨Z2029,Z5748,Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z6596,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1193 22),(R Z5005 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z2183 u108 108),Z5996,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z6791,Z2997,Z2997⟩⟩,⟨⟨(R u44 Z584 44),Z4146,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1418 u26 26),Z5179,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2374 u38 38),Z6155,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3194,(R Z6958 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),Z4686,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1757 102),Z5452,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2546 49),Z6335,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7199 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3632,(R Z7503 u88 88),(R u36 Z160 36)⟩,⟨(R u22 Z1032 22),(R Z4908 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2104,Z5836,Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨(R u90 Z1264 90),(R Z5041 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),(R Z6036 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z6854,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4250,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1478 94),Z5221,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2390,(R Z6184 u82 82),Z2390,Z2390⟩,⟨Z3224,Z7025,Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5508,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2610 49),(R Z6380 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R Z7235 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7291 u82 82),(R u65 Z24 65)⟩,⟨Z952,Z4777,Z952,Z952⟩,⟨Z1911,Z5659,Z1911,Z1911⟩,⟨Z2684,Z6440,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R Z7556 u88 88),(R u65 Z239 65)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z4935 u76 76),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u44 Z2139 44),Z5862,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u104 Z2902 104),Z6730,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z480 u26 26),Z4022,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1349,Z5066,Z1349,Z1349⟩,⟨(R u44 Z2258 44),Z6088,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3108,(R Z6913 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z728 15),Z4482,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2512 49),(R Z6227 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),Z7079,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,Z7368,(R u1 Z41 1)⟩,⟨Z978,Z4835,Z978,Z978⟩,⟨(R u102 Z1968 102),Z5730,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2727 113),Z6562,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7758,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z4985 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,(R Z5962 u82 82),Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5144,Z1393,Z1393⟩,⟨Z2349,Z6122,Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6943,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6295 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z7162,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7444,(R u65 Z115 65)⟩,⟨Z1006,Z4888,Z1006,Z1006⟩,⟨(R u104 Z2064 104),Z5818,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2790,Z6619,Z2790,Z2790⟩⟩,⟨⟨Z349,Z3854,Z349,Z349⟩,⟨(R u22 Z1197 22),(R Z5009 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2187,Z6007,Z2187,Z2187⟩,⟨Z3003,(R Z6797 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z4170,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1425,Z5187,Z1425,Z1425⟩,⟨Z2378,Z6164,Z2378,Z2378⟩,⟨(R Z3202 u30 30),Z6979,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),Z5462,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2550 49),Z6348,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R Z7203 u82 82) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z179,Z3641,(R Z7510 u88 88),Z179⟩,⟨Z1069,(R Z4914 u76 76),Z1069,Z1069⟩,⟨Z2109,Z5841,Z2109,Z2109⟩,⟨(R u127 Z2850 127),Z6703,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3895,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1273,(R Z5045 u76 76),Z1273,Z1273⟩,⟨Z2241,Z6043,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6882,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4328,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1499,Z5244,Z1499,Z1499⟩,⟨Z2401,(R Z6196 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7033,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5600,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2624 113),(R Z6389 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z7251 u82 82),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R Z7259 u82 82),(R u1 Z5 1)⟩,⟨Z922,(R Z4749 u76 76),Z922,Z922⟩,⟨Z1885,Z5628,Z1885,Z1885⟩,⟨(R u113 Z2636 113),(R Z6396 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3665,(R Z7528 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,(R Z4919 u76 76),Z1075,Z1075⟩,⟨Z2116,Z5848,Z2116,Z2116⟩,⟨(R Z2880 u40 40),Z6713,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3971,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1318 90),(R Z5050 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6052,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3071,Z6897,Z3071,Z3071⟩⟩,⟨⟨Z702,Z4354,Z702,Z702⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5255,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7041 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7305,(R u65 Z29 65)⟩,⟨Z966,Z4782,Z966,Z966⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5698,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2695,Z6482,Z2695,Z2695⟩⟩,⟨⟨(R u22 Z264 22),Z3746,(R Z7565 u88 88),(R u22 Z264 22)⟩,⟨Z1130,(R Z4958 u76 76),Z1130,Z1130⟩,⟨Z2144,Z5869,Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6738,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4038,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1364,Z5071,Z1364,Z1364⟩,⟨Z2300,Z6096,Z2300,Z2300⟩,⟨Z3119,(R Z6918 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z735 15),Z4510,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1623,Z5295,Z1623,Z1623⟩,⟨(R u49 Z2522 49),Z6235,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3264,(R Z7091 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z7399 u88 88),(R u65 Z62 65)⟩,⟨Z983,Z4855,Z983,Z983⟩,⟨(R Z1998 u40 40),Z5736,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3823,Z7785,(R u15 Z318 15)⟩,⟨(R u22 Z1186 22),(R Z4990 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2170,(R Z5975 u88 88),Z2170,Z2170⟩,⟨(R Z2988 u26 26),Z6777,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4116 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,Z5168,Z1402,Z1402⟩,⟨Z2358,Z6135,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6949 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4658,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z6303,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3296 127),(R Z7184 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7486,(R u65 Z127 65)⟩,⟨(R Z1020 u82 82),Z4899,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5825,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2806,Z6659,Z2806,Z2806⟩⟩,⟨⟨(R Z376 u40 40),Z3874,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1202,(R Z5034 u76 76),Z1202,Z1202⟩,⟨(R u44 Z2193 44),Z6023,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3008,(R Z6805 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z646 79),Z4194,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1435 90),Z5192,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2383 102),(R Z6172 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3213 94),Z6999,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z788 79),Z4714,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),Z5492,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2572 113),(R Z6363 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R (R Z7211 u82 82) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R Z7279 u82 82),(R u1 Z15 1)⟩,⟨Z939,Z4764,Z939,Z939⟩,⟨(R Z1896 u38 38),Z5636,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R Z7536 u88 88),(R u1 Z206 1)⟩,⟨(R u22 Z1082 22),(R Z4925 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2131,Z5853,Z2131,Z2131⟩,⟨(R Z2884 u40 40),(R Z6717 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5054 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6064,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u44 Z3085 44),(R Z6902 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u94 Z709 94),Z4366,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1542 94),Z5263,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2454,(R Z6212 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7051 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7316 u88 88),(R u65 Z34 65)⟩,⟨Z971,Z4806,Z971,Z971⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5704,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2699 u100 100),Z6539,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3761,Z7665,(R u102 Z282 102)⟩,⟨Z1154,(R Z4963 u76 76),Z1154,Z1154⟩,⟨(R u44 Z2148 44),Z5942,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2943 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4062 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1381,Z5099,Z1381,Z1381⟩,⟨Z2328,(R Z6103 u82 82),Z2328,Z2328⟩,⟨(R Z3123 u108 108),Z6930,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4534,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1629 u30 30),Z5300,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2527 113),Z6256,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7116,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R Z7405 u88 88),(R u65 Z68 65)⟩,⟨Z987,Z4876,Z987,Z987⟩,⟨(R u104 Z2009 104),Z5741,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2753,Z6586,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z334 79),Z3830,Z7849,(R u79 Z334 79)⟩,⟨Z1190,(R Z4999 u76 76),Z1190,Z1190⟩,⟨Z2180,Z5991,Z2180,Z2180⟩,⟨Z2992,Z6784,Z2992,Z2992⟩⟩,⟨⟨(R u44 Z580 44),Z4122,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1412,Z5175,Z1412,Z1412⟩,⟨Z2367,Z6147,Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6955 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4678,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),Z5441,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R Z7190 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R Z7498 u88 88),Z141⟩,⟨(R u22 Z1025 22),Z4903,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6667,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3879,Z380,Z380⟩,⟨(R Z1259 u26 26),(R Z5038 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3012,Z6827,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z657 79),Z4238,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1464,Z5218,Z1464,Z1464⟩,⟨Z2387,(R (R Z6179 u82 82) u88 88),Z2387,Z2387⟩,⟨(R u94 Z3221 94),Z7007,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z810 u76 76),Z4726,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,Z5504,Z1817,Z1817⟩,⟨Z2594,(R Z6368 u88 88),Z2594,Z2594⟩,⟨Z3375,(R Z7223 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R Z7288 u82 82),(R u65 Z21 65)⟩,⟨Z949,Z4771,Z949,Z949⟩,⟨(R u102 Z1905 102),Z5648,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R Z7544 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1089 22),(R Z4931 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u104 Z2891 104),Z6727,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5061,Z1341,Z1341⟩,⟨(R u44 Z2255 44),Z6078,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3099,(R Z6908 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u94 Z717 94),Z4454,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5267,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6222 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7068 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,Z7341,(R u1 Z38 1)⟩,⟨Z975,Z4827,Z975,Z975⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5726,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2712 49),Z6555,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3765,Z7739,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),(R Z4980 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2953 113),(R Z6760 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4094 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨Z2345,(R Z6115 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3127 63),Z6934,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4546,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u94 Z1645 94),Z5304,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2531 113),Z6288,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z7136,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3587,(R Z7410 u88 88),(R u1 Z91 1)⟩,⟨Z996,Z4885,Z996,Z996⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5749,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2781,Z6598,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1194 22),(R Z5006 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R Z2184 u108 108),Z5999,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z2998 90),(R Z6793 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u44 Z585 44),Z4158,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1421 90),Z5183,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2375,Z6159,Z2375,Z2375⟩,⟨(R Z3199 u30 30),Z6969,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z763 15),Z4688,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1758,Z5457,Z1758,Z1758⟩,⟨(R u49 Z2547 49),Z6338,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7200 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3635,(R Z7506 u88 88),(R u36 Z161 36)⟩,⟨Z1063,(R Z4909 u76 76),Z1063,Z1063⟩,⟨Z2105,Z5838,Z2105,Z2105⟩,⟨(R u127 Z2846 127),Z6692,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3884,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1265 90),(R Z5042 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),Z6038,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z6878,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z4318,Z669,Z669⟩,⟨(R u94 Z1479 94),Z5236,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u102 Z2391 102),(R Z6186 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3232 63),Z7026,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4736 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5587,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2621 113),(R Z6386 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R Z7236 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7292 u82 82),(R u65 Z25 65)⟩,⟨Z960,Z4778,Z960,Z960⟩,⟨Z1923,Z5661,Z1923,Z1923⟩,⟨Z2686,Z6444,Z2686,Z2686⟩⟩,⟨⟨Z244,Z3739,(R Z7561 u88 88),Z244⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4936 u76 76),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u44 Z2140 44),Z5863,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2907 u88 88),(R Z6731 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6091,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3110,(R Z6914 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z730 15),Z4490,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5289,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6228 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7392,(R u1 Z42 1)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨(R u102 Z1969 102),Z5732,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2731 113),Z6563,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7765,(R u15 Z309 15)⟩,⟨Z1181,(R Z4986 u76 76),Z1181,Z1181⟩,⟨Z2156,(R Z5963 u82 82),Z2156,Z2156⟩,⟨Z2961,(R Z6765 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R Z4106 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨Z2351,Z6130,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6944,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5309,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6296 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7169,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,Z7450,(R u65 Z116 65)⟩,⟨Z1016,Z4890,Z1016,Z1016⟩,⟨(R u104 Z2065 104),Z5819,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u102 Z2791 102),Z6620,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨(R u22 Z1198 22),(R Z5010 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2188 u108 108),Z6008,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3004 90),(R Z6798 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4174,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,Z5188,Z1427,Z1427⟩,⟨(R u102 Z2379 102),Z6166,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3203 u30 30),Z6980,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z767 15),Z4706,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1771 36),Z5481,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2551 49),(R Z6350 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z7205 u82 82) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3642,(R Z7511 u88 88),(R Z188 u76 76)⟩,⟨(R Z1070 u86 86),(R Z4915 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2110,Z5842,Z2110,Z2110⟩,⟨(R u127 Z2852 127),Z6704,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3903,Z406,Z406⟩,⟨Z1277,(R Z5046 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2243 44),(R Z6046 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3061 127),(R Z6884 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4338,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5245,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7034,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z876 22),(R Z4744 u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5601,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2632 113),(R Z6390 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z7253 u82 82),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,(R Z7262 u82 82),(R u1 Z6 1)⟩,⟨Z924,(R Z4750 u76 76),Z924,Z924⟩,⟨(R Z1892 u38 38),Z5630,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2645,(R Z6398 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3666,(R Z7529 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),(R Z4920 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2121,Z5849,Z2121,Z2121⟩,⟨Z2881,(R Z6714 u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5051 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2248 44),Z6054,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3075,Z6898,Z3075,Z3075⟩⟩,⟨⟨(R u94 Z703 94),Z4356,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1536 94),Z5260,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7043 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7307 u88 88),(R u65 Z30 65)⟩,⟨Z967,Z4783,Z967,Z967⟩,⟨(R u102 Z1955 102),Z5699,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2696 u100 100),Z6484,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z7566 u88 88),(R Z269 u38 38)⟩,⟨Z1150,(R Z4959 u76 76),Z1150,Z1150⟩,⟨Z2145,Z5870,Z2145,Z2145⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z491 90),Z4042,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,Z5072,Z1366,Z1366⟩,⟨Z2304,Z6098,Z2304,Z2304⟩,⟨(R Z3120 u108 108),Z6920,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z738 15),Z4522,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1625,Z5296,Z1625,Z1625⟩,⟨(R u49 Z2524 49),(R Z6238 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7092 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R Z7401 u88 88),(R u65 Z63 65)⟩,⟨Z984,Z4856,Z984,Z984⟩,⟨(R Z2001 u40 40),Z5737,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,Z7794,(R u15 Z320 15)⟩,⟨Z1187,(R Z4991 u76 76),Z1187,Z1187⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R Z2989 u26 26),(R Z6779 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4117 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,Z5172,Z1403,Z1403⟩,⟨Z2360,Z6136,Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6950 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4660,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6310,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z7185 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7489 u88 88),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),Z4900,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2076 104),Z5826,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2814 63),Z6662,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z377 u40 40),Z3875,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1235,(R Z5035 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2197 44),Z6024,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3009 90),Z6819,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4206,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1438,Z5211,Z1438,Z1438⟩,⟨Z2384,(R Z6174 u82 82),Z2384,Z2384⟩,⟨Z3214,Z7000,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z792 79),Z4716,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5493,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2573 113),(R Z6364 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,(R (R Z7212 u82 82) u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z7281 u82 82),(R u1 Z18 1)⟩,⟨Z940,Z4765,Z940,Z940⟩,⟨Z1897,Z5637,Z1897,Z1897⟩,⟨(R u36 Z2666 36),Z6410,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R Z7537 u88 88),(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),(R Z4926 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2133,Z5855,Z2133,Z2133⟩,⟨(R Z2885 u40 40),Z6719,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3992,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5055 u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u44 Z2252 44),Z6066,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3086,(R (R Z6903 u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u94 Z711 94),Z4422,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5264,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R Z2478 u40 40),(R Z6218 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7052 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z7317 u88 88),Z35⟩,⟨Z972,Z4809,Z972,Z972⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5705,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2700,Z6540,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3762,Z7683,Z284⟩,⟨Z1167,(R Z4964 u76 76),Z1167,Z1167⟩,⟨(R u44 Z2149 44),Z5954,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2946 113),(R Z6752 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,(R Z4074 u76 76),Z503,Z503⟩,⟨Z1382,Z5100,Z1382,Z1382⟩,⟨Z2342,(R Z6104 u82 82),Z2342,Z2342⟩,⟨Z3124,Z6931,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),Z4538,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1630 u30 30),Z5301,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2528 113),Z6284,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7131,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R Z7407 u88 88),(R u65 Z70 65)⟩,⟨Z988,Z4877,Z988,Z988⟩,⟨(R u104 Z2010 104),Z5743,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u22 Z2766 22),Z6592,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1191,(R Z5000 u76 76),Z1191,Z1191⟩,⟨Z2181,Z5992,Z2181,Z2181⟩,⟨Z2994,Z6789,Z2994,Z2994⟩⟩,⟨⟨(R u44 Z581 44),Z4130,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1413,Z5176,Z1413,Z1413⟩,⟨(R Z2369 u38 38),Z6148,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3175,(R Z6956 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1755 102),Z5447,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2544 49),Z6319,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3316,(R Z7192 u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z158,Z3619,(R Z7499 u88 88),Z158⟩,⟨(R u22 Z1027 22),(R Z4904 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2095,Z5833,Z2095,Z2095⟩,⟨(R u127 Z2837 127),Z6668,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3880,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1260 u26 26),(R Z5039 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2231,(R Z6034 u82 82),Z2231,Z2231⟩,⟨(R u63 Z3025 63),Z6828,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4242,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1470 u30 30),Z5219,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u102 Z2388 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u94 Z3222 94),Z7014,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z811,Z4730,Z811,Z811⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5505,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2597 49),(R Z6371 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z7228 u82 82),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7289 u82 82),(R u65 Z22 65)⟩,⟨Z950,Z4772,Z950,Z950⟩,⟨(R u102 Z1906 102),Z5649,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2680,Z6428,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R Z7553 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1092 22),(R Z4933 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2137 44),Z5859,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u104 Z2897 104),Z6728,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6080,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3101,(R Z6909 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z719,Z4466,Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5286,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6224 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7070,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z7342,(R u1 Z39 1)⟩,⟨Z976,Z4831,Z976,Z976⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5727,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2717 49),Z6559,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3769,Z7755,(R Z294 u86 86)⟩,⟨(R Z1177 u88 88),(R Z4983 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2153,Z5959,Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R Z6761 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4096 u76 76),Z512,Z512⟩,⟨Z1390,Z5141,Z1390,Z1390⟩,⟨Z2347,(R Z6116 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6936,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4550,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u94 Z1648 94),Z5306,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2532 113),Z6292,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z7159,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7411,(R u1 Z100 1)⟩,⟨Z1004,Z4886,Z1004,Z1004⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5750,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2782 102),Z6600,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1195 22),(R Z5007 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2185 u108 108),Z6000,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3001 90),(R Z6794 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z586,Z4162,Z586,Z586⟩,⟨(R u90 Z1422 90),Z5185,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u102 Z2376 102),Z6160,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3200 u30 30),Z6972,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z764 15),Z4691,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1762 u100 100),Z5460,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2548 49),Z6342,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,(R Z7201 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z162,Z3637,(R Z7508 u88 88),Z162⟩,⟨Z1064,(R Z4910 u76 76),Z1064,Z1064⟩,⟨Z2107,Z5839,Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6695,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3885,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1267 90),(R Z5043 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6040,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z6879,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u94 Z1481 94),Z5240,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u102 Z2392 102),(R Z6194 u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3234 63),Z7031,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5591,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2622 113),(R Z6387 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R Z7237 u82 82),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7293 u88 88),(R u65 Z26 65)⟩,⟨Z961,Z4779,Z961,Z961⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5689,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2688,Z6454,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3741,(R Z7562 u88 88),Z247⟩,⟨(R (R u22 Z1101 22) u30 30),(R Z4953 u76 76),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨Z2912,Z6733,Z2912,Z2912⟩⟩,⟨⟨(R Z482 u26 26),Z4030,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6092,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3112,(R Z6915 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z731 15),Z4498,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5290,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6230 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7083 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,Z7393,(R u1 Z43 1)⟩,⟨Z980,Z4845,Z980,Z980⟩,⟨(R u102 Z1970 102),Z5733,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2732 113),Z6564,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3794,Z7766,(R u15 Z314 15)⟩,⟨(R u22 Z1183 22),(R Z4987 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2167,(R Z5964 u82 82),Z2167,Z2167⟩,⟨Z2965,Z6767,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z4108 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,Z5146,Z1399,Z1399⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6945,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4646,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6298,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R Z7173 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7451,(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4892,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2066 104),Z5820,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2793 102),Z6624,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z365,Z3866,Z365,Z365⟩,⟨Z1199,(R Z5011 u76 76),Z1199,Z1199⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨Z3005,(R Z6802 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,Z5189,Z1429,Z1429⟩,⟨Z2380,Z6168,Z2380,Z2380⟩,⟨Z3208,Z6992,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z768 15),Z4709,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1772 36),Z5484,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2568 113),(R Z6352 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R (R Z7206 u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3644,(R Z7522 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R Z4916 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2112,Z5843,Z2112,Z2112⟩,⟨Z2855,Z6706,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3927,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6047 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6887 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4342,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1529 94),Z5247,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7036,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4745 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1834 36),Z5604,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2633 113),(R Z6392 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z7254 u82 82),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z7263 u82 82),(R u1 Z9 1)⟩,⟨Z925,Z4751,Z925,Z925⟩,⟨(R Z1893 u38 38),Z5634,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R Z6399 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3668,(R Z7530 u88 88),Z194⟩,⟨(R u22 Z1079 22),(R Z4922 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2128,Z5850,Z2128,Z2128⟩,⟨(R Z2882 u40 40),Z6715,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5052 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u44 Z2249 44),Z6062,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3080,Z6899,Z3080,Z3080⟩⟩,⟨⟨(R u94 Z705 94),Z4358,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5261,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7047 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7308 u88 88),(R u65 Z31 65)⟩,⟨Z969,Z4800,Z969,Z969⟩,⟨(R u102 Z1957 102),Z5702,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2697 u100 100),Z6486,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3758,Z7650,Z275⟩,⟨Z1151,(R Z4960 u76 76),Z1151,Z1151⟩,⟨Z2146,Z5871,Z2146,Z2146⟩,⟨(R u49 Z2932 49),(R Z6748 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z492,Z4046,Z492,Z492⟩,⟨Z1375,Z5095,Z1375,Z1375⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z6922,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z739 15),Z4526,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1627 u30 30),Z5297,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6240 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7093 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7402 u88 88),(R u65 Z65 65)⟩,⟨Z985,Z4857,Z985,Z985⟩,⟨(R Z2002 u40 40),Z5739,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2745 113),Z6579,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3827,Z7795,(R u79 Z328 79)⟩,⟨Z1188,(R Z4995 u76 76),Z1188,Z1188⟩,⟨Z2172,Z5982,Z2172,Z2172⟩,⟨(R Z2990 u26 26),Z6781,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z567,(R Z4118 u76 76),Z567,Z567⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨Z2361,Z6139,Z2361,Z2361⟩,⟨(R u127 Z3164 127),(R Z6951 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4662,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z7186 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7491 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4901,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5828,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z2815 63),Z6663,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z378 u40 40),Z3877,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1247,(R Z5036 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2198 44),Z6026,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3010 90),Z6825,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4210,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1445 u76 76),Z5214,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u102 Z2385 102),(R Z6176 u82 82),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u94 Z3218 94),Z7005,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z793 79),Z4718,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),Z5495,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2575 113),(R Z6366 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z7213 u82 82) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7282 u82 82),(R u65 Z19 65)⟩,⟨Z941,Z4766,Z941,Z941⟩,⟨(R u102 Z1899 102),Z5639,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2667 36),Z6411,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R Z7538 u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1086 22),(R Z4929 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2134,Z5856,Z2134,Z2134⟩,⟨Z2886,Z6721,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5056 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6068,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u44 Z3087 44),(R Z6905 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u94 Z714 94),Z4426,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5265,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u104 Z2495 104),(R Z6219 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3254 127),(R Z7054 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R Z7318 u88 88),(R u1 Z36 1)⟩,⟨Z973,Z4810,Z973,Z973⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5707,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2706 49),Z6547,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3763,Z7685,(R u102 Z286 102)⟩,⟨Z1168,(R Z4965 u76 76),Z1168,Z1168⟩,⟨(R u44 Z2150 44),Z5955,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2947 113),(R Z6754 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4078 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1387,Z5116,Z1387,Z1387⟩,⟨Z2343,Z6110,Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6932 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4542,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1631,Z5302,Z1631,Z1631⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z7133,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3574,(R Z7408 u88 88),(R Z87 u82 82)⟩,⟨Z989,Z4878,Z989,Z989⟩,⟨(R u104 Z2013 104),Z5747,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u22 Z2768 22),Z6595,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R Z5004 u76 76),Z1192,Z1192⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R u90 Z2995 90),Z6790,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u44 Z583 44),Z4142,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1414,Z5177,Z1414,Z1414⟩,⟨(R Z2370 u38 38),Z6154,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3177,(R Z6957 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),Z4682,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1756 102),Z5450,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2545 49),Z6320,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z7193 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3620,(R Z7502 u88 88),(R u36 Z159 36)⟩,⟨(R u22 Z1031 22),(R Z4906 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨(R u127 Z2840 127),Z6670,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3881,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1262 90),(R Z5040 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2235,(R Z6035 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3045 127),Z6846,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4244,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1471 u30 30),Z5220,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2389 102),(R Z6182 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u94 Z3223 94),Z7023,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),Z5506,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R Z6378 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7229 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R Z7290 u82 82),(R u65 Z23 65)⟩,⟨Z951,Z4773,Z951,Z951⟩,⟨(R u102 Z1907 102),Z5650,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2682,Z6438,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7555 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1095 22),(R Z4934 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 Z2138 44),Z5861,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u104 Z2899 104),Z6729,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,⟨Z1344,Z5065,Z1344,Z1344⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6087,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3106,(R Z6911 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z726 15),Z4470,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5287,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6226 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z7072,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,Z7360,(R u1 Z40 1)⟩,⟨Z977,Z4834,Z977,Z977⟩,⟨(R u102 Z1967 102),Z5728,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2719 49),Z6560,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3771,Z7757,Z300⟩,⟨(R Z1179 u88 88),(R Z4984 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z5960,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6762 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4098 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,Z5143,Z1392,Z1392⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨(R u63 Z3139 63),Z6937,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4626,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5307,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2533 113),(R Z6294 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z7161,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7432,(R u1 Z104 1)⟩,⟨Z1005,Z4887,Z1005,Z1005⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5751,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2787 102),Z6615,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3849,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1196 22),(R Z5008 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R Z2186 u108 108),Z6006,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3002,(R Z6796 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u90 Z1424 90),Z5186,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2377,Z6163,Z2377,Z2377⟩,⟨(R Z3201 u30 30),Z6973,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z765 15),Z4694,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6346,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R Z7202 u82 82) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z173,Z3639,(R Z7509 u88 88),Z173⟩,⟨Z1065,(R Z4913 u76 76),Z1065,Z1065⟩,⟨Z2108,Z5840,Z2108,Z2108⟩,⟨(R u127 Z2849 127),Z6696,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3886,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1268 90),(R Z5044 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z6042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z6881,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z689,Z4326,Z689,Z689⟩,⟨(R u94 Z1482 94),Z5243,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u102 Z2394 102),(R Z6195 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z7032,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1828 36),Z5596,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2623 113),(R Z6388 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R Z7248 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7294,(R u65 Z27 65)⟩,⟨Z964,Z4780,Z964,Z964⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5690,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2691,Z6455,Z2691,Z2691⟩⟩,⟨⟨(R u22 Z255 22),Z3742,(R Z7563 u88 88),(R u22 Z255 22)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z4954 u76 76),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2142,Z5865,Z2142,Z2142⟩,⟨(R u49 Z2917 49),(R Z6734 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4034,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1357,Z5069,Z1357,Z1357⟩,⟨(R u44 Z2261 44),Z6093,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3115,(R Z6916 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5292,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),(R Z6232 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3262 127),(R Z7085 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7395,(R u1 Z44 1)⟩,⟨Z981,Z4847,Z981,Z981⟩,⟨(R u102 Z1975 102),Z5734,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2733 113),Z6566,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,Z7768,(R u15 Z315 15)⟩,⟨(R u22 Z1184 22),(R Z4988 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2168,Z5968,Z2168,Z2168⟩,⟨Z2986,Z6775,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R Z4110 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,Z5165,Z1400,Z1400⟩,⟨Z2354,Z6132,Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z6946 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4652,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5311,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6299,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,Z7458,(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4894,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5821,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2796 102),Z6628,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z374,Z3868,Z374,Z374⟩,⟨Z1200,(R Z5029 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2191 44),Z6018,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3006 90),(R Z6803 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4182,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1431 90),Z5190,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2381,(R Z6170 u82 82),Z2381,Z2381⟩,⟨(R u94 Z3210 94),Z6997,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1791,Z5490,Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R Z6354 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R (R Z7207 u82 82) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3661,(R Z7525 u88 88),(R Z190 u100 100)⟩,⟨(R Z1072 u86 86),(R Z4917 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2113,Z5846,Z2113,Z2113⟩,⟨Z2859,Z6708,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3931,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5048 u76 76),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2245 44),(R Z6048 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4343,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1530 94),Z5251,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7038 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4747 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5605,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2634 113),(R Z6394 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R Z7255 u82 82),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)
