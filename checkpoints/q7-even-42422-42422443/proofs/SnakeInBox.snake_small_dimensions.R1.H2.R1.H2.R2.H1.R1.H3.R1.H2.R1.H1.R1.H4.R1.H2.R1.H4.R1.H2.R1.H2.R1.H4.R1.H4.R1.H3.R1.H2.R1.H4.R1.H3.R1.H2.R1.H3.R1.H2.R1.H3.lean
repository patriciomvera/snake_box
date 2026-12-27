import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s34577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 1098969576328445988) (lf 57349)) (node (lf 31338833174565) (lf 7896071233846752313360) (lf 31338833174565) (lf 31338833174565)) (node (lf 131956429406352) (lf 7379562422871689527354) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147495) (lf 1099000917913403462) (lf 8121147495) (lf 8121147495))) (node (node (lf 9740205152083120300036) (lf 878301993364799516) (lf 828753598149492774) (lf 9740205152083120300036)) (node (lf 16443187381) (lf 7379517370382741323804) (lf 16443187381) (lf 16443187381)) (node (lf 138003407790235) (lf 8855419053356566134862) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050845) (lf 74774038741000) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 7748524324844804292664) (lf 12013756563)) (node (lf 12953493661) (lf 981884780365135912) (lf 12953493661) (lf 12953493661)) (node (lf 1990891) (lf 108858027065356) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 91262015537164) (lf 3260685) (lf 3260685))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 8855419035764380090414) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 5905874964) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3342709) (lf 882806686598234148) (lf 1597575)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 9150485886046581620800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147509) (lf 1098993770618060882) (lf 8121147509) (lf 8121147509))) (node (node (lf 15944059559947) (lf 1135014318951071772) (lf 882803388063301674) (lf 15944059559947)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 9150666044325327929434) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 990866690986557448) (lf 2056431) (lf 2056431))) (node (node (lf 1237127) (lf 963877535123947578) (lf 9003002001051137835064) (lf 1237127)) (node (lf 1581121) (lf 1008911876090232872) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 14965571604) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 990883183660941324) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 7600761199080276983824) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 7379562419573154644020) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 882803388063408178) (lf 8657969261) (lf 8657969261)) (node (lf 3424585) (lf 7248101396) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 108857557303332) (lf 13221568645)) (node (lf 131954281660560) (lf 9298275985030361579536) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 8855446067257749012544) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 801715503818178568) (lf 8389615731) (lf 8389615731))) (node (node (lf 81605370723237347941498886) (lf 119852807774248) (lf 7748515314347014651954) (lf 81605370723237347941498886)) (node (lf 66524816023605) (lf 8855419025868775440412) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 122604673466376) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 882780299661443080) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378259) (lf 1008913531800387648) (lf 990899677409542212) (lf 1946378259)) (node (lf 1630403) (lf 1135020364117164072) (lf 1630403) (lf 1630403)) (node (lf 7584145449) (lf 6376062996) (lf 7584145449) (lf 7584145449)) (node (lf 3162411) (lf 1098979471933243404) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 1116971880478474256) (lf 1581217) (lf 1581217)) (node (lf 6241689613) (lf 8855364995867386429492) (lf 6241689613) (lf 6241689613)) (node (lf 16443662547) (lf 122607895248952) (lf 16443662547) (lf 16443662547)) (node (lf 3277139) (lf 101162317971476) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 864780748316999696) (lf 120953527566372) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 7379481341585722294300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977352) (lf 8265123239698251857992) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9298289549712696230074) (lf 909801896485748744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971784712) (lf 1008901984982138926) (lf 8117513246216660074546) (lf 1224996691971784712)) (node (lf 11585104751532957909034) (lf 1116988373152940072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 122604674187272) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 990866690986934280) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 1117002671837872200) (lf 1098989367538319434) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 6862999539014284247086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255283307) (lf 122609640030244) (lf 8255283307) (lf 8255283307)) (node (lf 3424565) (lf 111057922768908) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 8264952072126085890064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714383) (lf 7379562420672666271798) (lf 16040714383) (lf 16040714383)) (node (lf 13724918087124272316468) (lf 122608700719172) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3375457) (lf 1098993765584617492) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 5905924132) (lf 155655)) (node (lf 3825541159) (lf 9150449830861283524624) (lf 3825541159) (lf 3825541159)) (node (lf 50033618214931) (lf 9150449853951027707962) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 990902975072010314) (lf 7986667575) (lf 7986667575))) (node (node (lf 13490004101) (lf 864776894858919964) (lf 882796792335859750) (lf 13490004101)) (node (lf 31339772698647) (lf 7379535384781250838556) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 9298276019115222040654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 7231871349203642138632) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465171) (lf 963877534855512118) (lf 7748542339243313807416) (lf 29139004465171)) (node (lf 2072757) (lf 1135007169977434152) (lf 2072757) (lf 2072757)) (node (lf 8929278100447367282850) (lf 115461539381260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 108856349065228) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 1117015863829921888) (lf 778263) (lf 778263)) (node (lf 4899512329) (lf 9150666020136072118318) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 122606687289382) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 91262283989012) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 101160975794212) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 8855401004873196158992) (lf 11745419407) (lf 11745419407)) (node (lf 16443482309) (lf 8855365002464456196160) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 122610311200856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957189) (lf 98960543219752) (lf 101160975794218) (lf 1140957189)) (node (lf 9076653869361651925158) (lf 7896134290838605381660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 9298240000213807661152) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 7305712368694143107080) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 891820485607211076) (lf 14429642899)) (node (lf 1441222253865320480) (lf 927851479636181032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843847) (lf 122607492284436) (lf 843847) (lf 843847)) (node (lf 3473695) (lf 828760191729549324) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 9150287701274697891856) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 8265006135112823734324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771)) (node (lf 3440973) (lf 909824986230177812) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 945866977925742628) (lf 1543577607)) (node (lf 32439284424723) (lf 864776894657396764) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 9298239982621621616704) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 945830694041518088) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222795) (lf 131952334995496) (lf 9002893911361545863218) (lf 11745222795)) (node (lf 94300641436780481776877608) (lf 9150593952646429409308) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827031) (lf 882780300131205128) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7748524298456525225992) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959644171) (lf 1116998271643877440) (lf 9002920943954426413126) (lf 3959644171)) (node (lf 4899512325) (lf 1117010363385823272) (lf 4899512325) (lf 4899512325)) (node (lf 8120999977) (lf 7248535572) (lf 8120999977) (lf 8120999977)) (node (lf 3309867) (lf 107758045659148) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 7084333429808762830864) (lf 1335331) (lf 1335331)) (node (lf 1495245658788495372) (lf 8855401024664405458996) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16846315731) (lf 1004411581708681284) (lf 16846315731) (lf 16846315731)) (node (lf 3178841) (lf 107758045659156) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355901063) (lf 963877532305375248) (lf 882796790993469478) (lf 13355901063)) (node (lf 29140480991253) (lf 9150368772665060474908) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 8855446071655795523656) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 74774038609928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187977) (lf 819754099167117364) (lf 1098976173398622258) (lf 1187977)) (node (lf 16845856947) (lf 864790088797028392) (lf 16845856947) (lf 16845856947)) (node (lf 942147) (lf 6375505932) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 1098953083654602760) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 1080977171206242382) (lf 1098999263142969436) (lf 51129237020685)) (node (lf 127008023060679) (lf 9150395804158429397038) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 122610311200804) (lf 7181262891) (lf 7181262891)) (node (lf 3473719) (lf 7248478220) (lf 3473719) (lf 3473719))) (node (node (lf 56628003266567) (lf 7084369458605781860368) (lf 56628003266567) (lf 56628003266567)) (node (lf 16174932169) (lf 9150449851752004452406) (lf 16174932169) (lf 16174932169)) (node (lf 16712114419) (lf 1004413780866187334) (lf 16712114419) (lf 16712114419)) (node (lf 3490145) (lf 120953527566356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 882803388063301668) (lf 1106053)) (node (lf 3825541129) (lf 8043681215233716191248) (lf 3825541129) (lf 3825541129)) (node (lf 12470404365078690807826) (lf 8265123232001670463546) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 1098989367538212938) (lf 16712130743) (lf 16712130743))) (node (node (lf 2885787659) (lf 981874339434151964) (lf 891803991590617126) (lf 2885787659)) (node (lf 65424633159703) (lf 8043645193033766928412) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 9298140915524447191126) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 747672310840082440) (lf 909407) (lf 909407))) (node (node (lf 1243022085866012676) (lf 1008913531129298998) (lf 945857082723811384) (lf 1243022085866012676)) (node (lf 532543) (lf 1008908577555300392) (lf 532543) (lf 532543)) (node (lf 827461) (lf 14965997580) (lf 827461) (lf 827461)) (node (lf 3178773) (lf 120952453365772) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 1117024659922944112) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 1098969576328912934) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 909818389160312852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 891820483057057828) (lf 2483101701)) (node (lf 1071961176664227982) (lf 8855419019271705673744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16376283332) (lf 8265105220901695832128) (lf 16376283332) (lf 16376283332)) (node (lf 136905775554745) (lf 134155384815704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973579) (lf 105557613084712) (lf 1098986069003108394) (lf 1140973579)) (node (lf 1515577) (lf 9150512887853136592924) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 122606687084582) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 8117369107938839773192) (lf 2105473) (lf 2105473))) (node (node (lf 12416458889) (lf 927847087293972544) (lf 8117477227315245695044) (lf 12416458889)) (node (lf 2105537) (lf 1080973869248479272) (lf 2105537) (lf 2105537)) (node (lf 16040911047) (lf 122608700391444) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1098976173398310924) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 819734300642836496) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 7600959377255090946100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1004423675128807474) (lf 7852679219) (lf 7852679219)) (node (lf 3359055) (lf 97863783038996) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 136350381572163) (lf 1098989367538040868) (lf 4764852231)) (node (lf 92487031319405306755432466) (lf 981870486713860124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 8265069196502723313736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 1098953083653816328) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 810743601377476654) (lf 8117459203021131530290) (lf 13892968591)) (node (lf 16711622839) (lf 9298275991627431346204) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600517664) (lf 909801897895477256) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 9002902895471056437256) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 1098987168514900038) (lf 12550643867)) (node (lf 15369543813) (lf 1117012562409111592) (lf 15369543813) (lf 15369543813)) (node (lf 8120770601) (lf 14965620772) (lf 8120770601) (lf 8120770601)) (node (lf 3457327) (lf 909835981346619404) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 9150566944242804670516) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 945863680263340100) (lf 2007157) (lf 2007157)) (node (lf 3342681) (lf 108857557303316) (lf 3342681) (lf 3342681)))) (node (node (node (lf 22541129293831) (lf 1116982327450206224) (lf 801731999043043366) (lf 22541129293831)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 9298239987019668127816) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 801715503818375176) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1812111379) (lf 981883685752750132) (lf 7305793459875714990136) (lf 1812111379)) (node (lf 1581243) (lf 1008905279020367912) (lf 1581243) (lf 1581243)) (node (lf 1925349) (lf 14965571596) (lf 1925349) (lf 1925349)) (node (lf 3490055) (lf 101158828015628) (lf 3490055) (lf 3490055))) (node (node (lf 10478164982626875817996) (lf 981902379597906006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7896134315035445444742) (lf 8265006131814288850990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 134153237332004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 91262015537172) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 8264961079325340647440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174932113) (lf 9298059833138968330294) (lf 16174932113) (lf 16174932113)) (node (lf 16712114405) (lf 108858027212870) (lf 16712114405) (lf 16712114405)) (node (lf 3195235) (lf 801731996492808228) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 97862440861732) (lf 1597573)) (node (lf 10994736874783047434250) (lf 9298059812248247402512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309215443) (lf 7896107289032050409536) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033517067) (lf 1080953531236483100) (lf 945847187119161382) (lf 5033517067)) (node (lf 101717107957927) (lf 9298023790048298139676) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 9150666042126304673878) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 801715503818424328) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 1135014320695902262) (lf 990893079266000952) (lf 3691175955)) (node (lf 1581247) (lf 900825483422728232) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 14966161420) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 828753594659684364) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 7084387492795500675124) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 122608700391466) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 91266713174036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 990899676335603748) (lf 4630618117)) (node (lf 1581201) (lf 9150593946049359642640) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 8265123235300205346880) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 134148204101727) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5301723147) (lf 113260637044776) (lf 828760193877082162) (lf 5301723147)) (node (lf 35737953558569) (lf 8855401011470265925660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 74773166129160) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 8117396129536604045320) (lf 8658067521) (lf 8658067521))) (node (node (lf 12349259912) (lf 981890282822516800) (lf 9002956971651933814852) (lf 12349259912)) (node (lf 581699) (lf 981897974504865832) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 122609103093780) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 945857082320945164) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 963849490866176016) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 8855337974269622157364) (lf 7315628107) (lf 7315628107)) (node (lf 7718199347) (lf 1004410481391730744) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 909828284765110292) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79187223900077411688054791) (lf 810737552788455440) (lf 1098993765584617508) (lf 79187223900077411688054791)) (node (lf 6863008549520194945170) (lf 1134992876326158364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 8265105225299742343240) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 801715503818244104) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 878307492130979886) (lf 909824987169898546) (lf 10035172900632860393480)) (node (lf 1116998273120780468) (lf 900815587817930792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17248821469) (lf 122604674023432) (lf 17248821469) (lf 17248821469)) (node (lf 9482761497348356702400) (lf 9002920909869565952008) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12550627467) (lf 1008916278633300040) (lf 990902974870650954) (lf 12550627467)) (node (lf 56630687899719) (lf 1135030259721961512) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196221107966115880) (lf 122608700391460) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3227955) (lf 1098987168514752524) (lf 3227955) (lf 3227955))) (node (node (lf 10773132748219717271556) (lf 7084360451406527102992) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040714443) (lf 9150666023434607001652) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867061) (lf 990899676537126980) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490139) (lf 945866977925742612) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 85766403588124) (lf 7453313359374526644262) (lf 9740205138888510980100)) (node (lf 11363716797751741530132) (lf 8855247889082935050268) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733373595) (lf 8855401038958056620110) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 909801896485879816) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570256915) (lf 1080962877555081268) (lf 8117450199120411656248) (lf 5570256915)) (node (lf 1532061) (lf 837769590141796392) (lf 1532061) (lf 1532061)) (node (lf 1925351) (lf 105015708942348) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 115454224007180) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 1117010366271782998) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 860285396503117862) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 107756703219732) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981531652258) (lf 7084387473004291375120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079569) (lf 8855446061760190873654) (lf 16175079569) (lf 16175079569)) (node (lf 16980549813) (lf 108858899685446) (lf 16980549813) (lf 16980549813)) (node (lf 3342691) (lf 945847186716147748) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 97859890659364) (lf 155653)) (node (lf 22542605918217) (lf 8043645186436697161744) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429357200) (lf 8043645209526441345082) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147479) (lf 945866978798223434) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731907719) (lf 837759151358033948) (lf 9002839861568947552294) (lf 9731907719)) (node (lf 134152768102578) (lf 8264961085922410414108) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675210) (lf 9150566958536455831630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549853) (lf 1098953083654012936) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 878307492667850806) (lf 891813887195267128) (lf 14161240211)) (node (lf 1581213) (lf 1008906378532012072) (lf 1581213) (lf 1581213)) (node (lf 1925283) (lf 122608834625548) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 97859890610188) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 1080983768276009050) (lf 778267) (lf 778267)) (node (lf 4899528713) (lf 8855446057362144362542) (lf 4899528713) (lf 4899528713)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 120952453365780) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3252619) (lf 891813885987192868) (lf 1204363)) (node (lf 61026049810471) (lf 9298086833846011674640) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832787653) (lf 9298059838636526469184) (lf 14832787653) (lf 14832787653)) (node (lf 8121147481) (lf 1099000918718709842) (lf 8121147481) (lf 8121147481))) (node (node (lf 1140957195) (lf 95668450738216) (lf 97863783039018) (lf 1140957195)) (node (lf 100617327796375) (lf 8855337961075482624028) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861148) (lf 9298239996915272777818) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 74774038790152) (lf 2056383) (lf 2056383))) (node (node (lf 1499287) (lf 981886984287633466) (lf 1098979471933669432) (lf 1499287)) (node (lf 1441187619047669792) (lf 1080969471201902632) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16376438980) (lf 105014500835348) (lf 16376438980) (lf 16376438980)) (node (lf 3522845) (lf 91266713174028) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 8043483056850111528976) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 7600923348458071916596) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 882810542271004722) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 134148203560980) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13154451589) (lf 3441023) (lf 990900775847247908) (lf 13154451589)) (node (lf 1466419) (lf 783712100156768284) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 882780298318807048) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 123151745089571) (lf 882803389405626418) (lf 9731956875)) (node (lf 66524279119913) (lf 9150566931048665137180) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 105012487553032) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 8117450172732132589576) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 1098986069003436100) (lf 3959660571)) (node (lf 1663171) (lf 981902372551442472) (lf 1663171) (lf 1663171)) (node (lf 8121016361) (lf 14965997588) (lf 8121016361) (lf 8121016361)) (node (lf 3195179) (lf 891820483057057804) (lf 3195179) (lf 3195179))) (node (node (lf 1843361) (lf 1134986279256391696) (lf 1843361) (lf 1843361)) (node (lf 7315431437) (lf 9150512901047276126260) (lf 7315431437) (lf 7315431437)) (node (lf 16443662515) (lf 990893079265796152) (lf 16443662515) (lf 16443662515)) (node (lf 3293523) (lf 891820483057057812) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 1098999263142838308) (lf 11208351879)) (node (lf 1482805) (lf 7600842270470639566876) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510664) (lf 8855419050058031251528) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 945830694041583624) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971768328) (lf 1080959579020197934) (lf 945853785531105330) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 1135002771930857512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942183) (lf 1098983321566609416) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 74774039166984) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 963883583041880142) (lf 120953527566424) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 7084360467899201519662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 12818513956) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 1098989367538040844) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 8043645207327418089526) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798452) (lf 1098986074036666436) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3408225) (lf 120952453791764) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 120952453414948) (lf 286739)) (node (lf 2751782921) (lf 9298023783451228373008) (lf 2751782921) (lf 2751782921)) (node (lf 63227757748243) (lf 9298023806540972556346) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 1004423676739420234) (lf 16712130803) (lf 16712130803))) (node (node (lf 13490069641) (lf 878307490923020316) (lf 882796793678037030) (lf 13490069641)) (node (lf 65424767508519) (lf 7379562406379015110684) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 8265123247394833252438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 7305658325498614562824) (lf 1007727) (lf 1007727))) (node (node (lf 29139004465157) (lf 981884785264377910) (lf 909828285704781880) (lf 29139004465157)) (node (lf 2072733) (lf 864793387331960872) (lf 2072733) (lf 2072733)) (node (lf 1876069) (lf 115455096930316) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 111055640756236) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 1117015865977405536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973286921) (lf 9298239972726016966702) (lf 5973286921) (lf 5973286921)) (node (lf 16175194343) (lf 1004423674323501094) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 801731996492808212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3539321) (lf 990893079265738788) (lf 1089541)) (node (lf 16040452263) (lf 9150548910053085855760) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259268) (lf 9150512907644345892928) (lf 134155184259268) (lf 134155184259268)) (node (lf 8658034777) (lf 12818677848) (lf 8658034777) (lf 8658034777))) (node (node (lf 1946296333) (lf 100066497314856) (lf 101162317971498) (lf 1946296333)) (node (lf 9076653869361651925142) (lf 8043708243428550230044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 9298276029010826690656) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 7453286321284087955464) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 1581241) (lf 963880277192015912) (lf 1581241) (lf 1581241)) (node (lf 843815) (lf 101161445556244) (lf 843815) (lf 843815)) (node (lf 3490079) (lf 882803388063301644) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 8855301945472603127860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986913395) (lf 1004418177570586674) (lf 7986913395) (lf 7986913395)) (node (lf 3457357) (lf 945853783786012692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 89620667195420) (lf 111056580591652) (lf 2617319431)) (node (lf 63225878470707) (lf 900805692213231644) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 9298276011418640646208) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266907) (lf 74772696367112) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892706443) (lf 136350381572136) (lf 7453376416366379712562) (lf 13892706443)) (node (lf 12416639157) (lf 9298167905236374257692) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 1004410478170505224) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 891787498916200456) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107389979) (lf 1116999922857476160) (lf 945864779305205830) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 1135024762163740712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098313) (lf 134155384815636) (lf 8121098313) (lf 8121098313)) (node (lf 3326251) (lf 990899676335603724) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 1495254456089526284) (lf 9150548929844295155764) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16846315699) (lf 909834883244310596) (lf 16846315699) (lf 16846315699)) (node (lf 3211609) (lf 107759387836436) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13356032135) (lf 981874338628845584) (lf 91266713206822) (lf 13356032135)) (node (lf 64324987412517) (lf 9297942725255005323292) (lf 64324987412517) (lf 64324987412517)) (node (lf 104575551798932480008470554) (lf 9150593976835685220424) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 1098953083653881864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 864790095440904244) (lf 990889781804892210) (lf 1319057)) (node (lf 16845856923) (lf 900818886352863272) (lf 16845856923) (lf 16845856923)) (node (lf 942115) (lf 14965440524) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 2416082956) (lf 3350935) (lf 3350935))) (node (node (lf 10477894764999764770828) (lf 1117005968225271886) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 9297969756748374245422) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 12818677796) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 134148203937804) (lf 3506487) (lf 3506487))) (node (node (lf 88859811120685952419553314) (lf 7379517363785671557136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893181585) (lf 9298023804341949300790) (lf 13893181585) (lf 13893181585)) (node (lf 136905641320629) (lf 945864779774967878) (lf 136905641320629) (lf 136905641320629)) (node (lf 3514795) (lf 1098999263142838292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 891810587452260388) (lf 1138821)) (node (lf 10920724715757726105608) (lf 8265042144118633463824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12470512451469747699730) (lf 9150593969139103825978) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 115461539430482) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 891803992932794406) (lf 5033271307)) (node (lf 93696104730989123407855654) (lf 8265006121918684200988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 8855446079352376918102) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 8117315064743311228936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 1080963977066709046) (lf 8117513249515194957880) (lf 10182836931262867980292)) (node (lf 516155) (lf 1080966172666970152) (lf 516155) (lf 516155)) (node (lf 827429) (lf 120952655151116) (lf 827429) (lf 827429)) (node (lf 3195157) (lf 7248052236) (lf 3195157) (lf 3195157))) (node (node (lf 1564833) (lf 1135039058432458864) (lf 1564833) (lf 1564833)) (node (lf 13490512009) (lf 8855256909476329340980) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 1099000915765919782) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 945847186716147732) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 909834881834975268) (lf 4630585349)) (node (lf 1581231) (lf 9150566924451595370512) (lf 1581231) (lf 1581231)) (node (lf 134155184259268) (lf 8855401031261475225664) (lf 134155184259268) (lf 134155184259268)) (node (lf 141303956283577) (lf 120953527591004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973575) (lf 107215269134376) (lf 7231952437086679138354) (lf 1140973575)) (node (lf 35737953558581) (lf 9298086840443081441308) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 122607492390962) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 801715507710803976) (lf 8658067577) (lf 8658067577))) (node (node (lf 101165808402568) (lf 927848738507571264) (lf 909834884116725828) (lf 101165808402568)) (node (lf 12953526433) (lf 1117002666804314152) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 108858027065364) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 882806686598234124) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 864770297587630096) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 7896107282434980642868) (lf 6241738821) (lf 6241738821)) (node (lf 7986896979) (lf 122607492759602) (lf 7986896979) (lf 7986896979)) (node (lf 3408207) (lf 1098976173398310932) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617434119) (lf 734172510832263184) (lf 115454627168292) (lf 2617434119)) (node (lf 102816619602099) (lf 1008892084880736284) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 9150512912042392404040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 74769206771720) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 819750800632234030) (lf 891810590002561074) (lf 7600842263877932630150)) (node (lf 12953526453) (lf 810743593928343592) (lf 12953526453) (lf 12953526453)) (node (lf 106390194929471084095537184) (lf 945830694914506760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 909801897425715208) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 963880277192015907) (lf 990900776921169990) (lf 14698127515)) (node (lf 1026930679425286276) (lf 1135026961187029032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605658701896) (lf 122607492284452) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3506479) (lf 108857557303308) (lf 3506479) (lf 3506479))) (node (node (lf 1368227) (lf 9150368766067990708240) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 8855446060660679245876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 1004418178778546244) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359067) (lf 990900775847247892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541129293829) (lf 1134996725959720976) (lf 801732000385220646) (lf 22541129293829)) (node (lf 64325255864341) (lf 7600869292068403839004) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 9298276015816687157320) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675347548) (lf 828737101985251336) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3422724115) (lf 981891933230809140) (lf 7453367412465659838520) (lf 3422724115)) (node (lf 12953542813) (lf 1080962874132037672) (lf 12953542813) (lf 12953542813)) (node (lf 1990885) (lf 122606686879756) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 107756703088652) (lf 3178761) (lf 3178761))) (node (node (lf 14832345243) (lf 1008923975214694486) (lf 14832345243) (lf 14832345243)) (node (lf 8486430125394151096454) (lf 9150449847353957941294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501035) (lf 134148203995172) (lf 8389501035) (lf 8389501035)) (node (lf 3391803) (lf 2818867220) (lf 3391803) (lf 3391803))) (node (node (lf 127005875364007) (lf 8855256889685120040976) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079625) (lf 8855364996966898057270) (lf 16175079625) (lf 16175079625)) (node (lf 136905641205941) (lf 122608834773062) (lf 136905641205941) (lf 136905641205941)) (node (lf 3228003) (lf 828753594659684388) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 990889780730806308) (lf 1138823)) (node (lf 10994736881380117200906) (lf 7896134284241535614992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134419) (lf 8043681241621995257920) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624270987) (lf 1116982328255512604) (lf 1098969576328855590) (lf 13624270987)) (node (lf 101717107957911) (lf 7600959364060951412764) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 8855446081551400173658) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 882780298319052808) (lf 2105567) (lf 2105567))) (node (node (lf 5838659591) (lf 864793393975787578) (lf 101162318233656) (lf 5838659591)) (node (lf 1564859) (lf 927847081589604392) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 134153237331980) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 882796790993436684) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 6641530507245635469328) (lf 1564827) (lf 1564827)) (node (lf 6107553867) (lf 8264979113515059462196) (lf 6107553867) (lf 6107553867)) (node (lf 8855513644349823500462) (lf 122608834625578) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 1098969576328445972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 107759387836452) (lf 2483200005)) (node (lf 1974465) (lf 9298167898639304491024) (lf 1974465) (lf 1974465)) (node (lf 48934106587159) (lf 8855419045659984740416) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754200477880) (lf 74768132964360) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3154239495) (lf 117658683621416) (lf 828760195219259442) (lf 3154239495)) (node (lf 66524816023607) (lf 9150548916650155622428) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 122604673400840) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 9002839845076273135624) (lf 8658034801) (lf 8658034801))) (node (node (lf 101165808402568) (lf 981891934036115520) (lf 990899676335767620) (lf 101165808402568)) (node (lf 614467) (lf 1008919572671741992) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 115455096930324) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211559) (lf 101160975794188) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 981863889644093456) (lf 12953329821) (lf 12953329821)) (node (lf 6241738765) (lf 9150485879449511854132) (lf 6241738765) (lf 6241738765)) (node (lf 111830139851395719213236274) (lf 1004411580903374904) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3539279) (lf 945857082320945172) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 878300893047848976) (lf 120952453791780) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 6641611578635998052380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882121) (lf 8855401035659521736776) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 828737101985120264) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 963865988708352046) (lf 8117477217419641045042) (lf 10035172900632860393480)) (node (lf 1531963) (lf 927837185984806952) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 990866691188293640) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 945830694444744712) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1008916280780783688) (lf 111057922883658) (lf 14698111115)) (node (lf 56630687883271) (lf 1117024657037197352) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605658472488) (lf 108864469516324) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3309875) (lf 945866977925742604) (lf 3309875) (lf 3309875))) (node (node (lf 10773348927599102173218) (lf 7600869285471334072336) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13893197967) (lf 9298239976024551850036) (lf 13893197967) (lf 13893197967)) (node (lf 13724936103172250681444) (lf 1004423676336767044) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539291) (lf 111056580591636) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 783715955829489692) (lf 7748461264554416341030) (lf 79791760605864921497911300)) (node (lf 12416622771) (lf 9150395794262824747036) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139035) (lf 9150548944137946316878) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 945830694041714696) (lf 16980599005) (lf 16980599005))) (node (node (lf 5570453523) (lf 1135006073083625524) (lf 882806689282687032) (lf 5570453523)) (node (lf 2072763) (lf 864791188308672552) (lf 2072763) (lf 2072763)) (node (lf 1990887) (lf 107764957872140) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 5905743884) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 48933166964805) (lf 9150485876150976970798) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1004400584578973734) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 108856349065236) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 9297996761853464100880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429406408) (lf 9150593966940080570422) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443547829) (lf 122608834936902) (lf 16443547829) (lf 16443547829)) (node (lf 3178857) (lf 91265370996772) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 548869) (lf 3178861) (lf 101158828195876) (lf 548869)) (node (lf 2751782949) (lf 8265006115321614434320) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 111057050468426) (lf 8121147447) (lf 8121147447))) (node (node (lf 13490004103) (lf 864776894657355804) (lf 7305793449980110340134) (lf 13490004103)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9298140911126400680014) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 747672307753074696) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 900819991971561526) (lf 891813888537444408) (lf 14161436819)) (node (lf 2072769) (lf 1080963973643681832) (lf 2072769) (lf 2072769)) (node (lf 1990851) (lf 111057050353676) (lf 1990851) (lf 1990851)) (node (lf 3293455) (lf 101158828146700) (lf 3293455) (lf 3293455))) (node (node (lf 188431) (lf 1135026965952036954) (lf 188431) (lf 188431)) (node (lf 5973286981) (lf 9150593962542034059310) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 945860936248999974) (lf 7449927727) (lf 7449927727)) (node (lf 3473729) (lf 7248052244) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3375481) (lf 909828284765110308) (lf 1335435)) (node (lf 11142328850567594852366) (lf 8043744265628499492880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482323) (lf 8043708263219759530048) (lf 16443482323) (lf 16443482323)) (node (lf 8121131097) (lf 120959097602136) (lf 8121131097) (lf 8121131097))) (node (node (lf 1946263563) (lf 98959536488483) (lf 1098976173398310954) (lf 1946263563)) (node (lf 135801968418983) (lf 9150485866255372320796) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 9298276025712291807322) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 1098953083654062088) (lf 2023663) (lf 2023663))) (node (node (lf 1761431) (lf 1008908582051905594) (lf 7453376426261984362564) (lf 1761431)) (node (lf 1441222253865320504) (lf 1116998268757737512) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892455) (lf 122606686879764) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1098969576328445964) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 8264843985735028801552) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 7896071253637961613364) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 882803389875388466) (lf 1974511) (lf 1974511)) (node (lf 3375437) (lf 882803388063301652) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 3473791) (lf 108858899480612) (lf 1105927)) (node (lf 32439284441139) (lf 810733698323644444) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 9298167925027583557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 891787497707765768) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 123156241842216) (lf 8117450195821876772914) (lf 11745239183)) (node (lf 66524816023593) (lf 9298140883638609985564) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 122604673597448) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 882780301003620360) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 1080969471201927232) (lf 7748542346939895201862) (lf 6107144219)) (node (lf 1728707) (lf 1008923970718318632) (lf 1728707) (lf 1728707)) (node (lf 7584129065) (lf 120952655151124) (lf 7584129065) (lf 7584129065)) (node (lf 3244331) (lf 909834881834975244) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 6641611572038928285712) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 9298086853637220974644) (lf 7315628045) (lf 7315628045)) (node (lf 16577880275) (lf 1099000916973879352) (lf 16577880275) (lf 16577880275)) (node (lf 3342675) (lf 909834881834975252) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 134148204101668) (lf 13355835527)) (node (lf 31339638579237) (lf 8264925057125391384604) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248956297288) (lf 9150566955237920948296) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 68727732019293) (lf 74772696432648) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 9731956873) (lf 1116988376039227438) (lf 9002956961756329164850) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 819754091852234792) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843843) (lf 1098953083654496264) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 1098953083654438920) (lf 3293443) (lf 3293443))) (node (node (lf 51129237069845) (lf 981897979403911246) (lf 1098999263142838360) (lf 51129237069845)) (node (lf 98531217821735768159698950) (lf 7379508373079091216430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 6376063012) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 115455969345548) (lf 3408183) (lf 3408183))) (node (node (lf 30239724216359) (lf 9150395787665754980368) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 8265006136212335362102) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 1098986069003329604) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3440993) (lf 7248478228) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 7248101412) (lf 548883)) (node (lf 3825541157) (lf 7600959357463881646096) (lf 3825541157) (lf 3825541157)) (node (lf 63228026183699) (lf 8265042167208377647162) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 111057922941002) (lf 16712130791) (lf 16712130791))) (node (node (lf 900799099506311300) (lf 927831143905607708) (lf 9002893904764476096550) (lf 900799099506311300)) (node (lf 65424767508503) (lf 7600923335263932383260) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 8855419057754612645974) (lf 1810525) (lf 1810525)) (node (lf 1007679) (lf 7453232278088559411208) (lf 1007679) (lf 1007679))) (node (node (lf 1243008891726479364) (lf 981891933365026870) (lf 909828287046959160) (lf 1243008891726479364)) (node (lf 1135012671697354908) (lf 900822184887795752) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 893029) (lf 12818513932) (lf 893029) (lf 893029)) (node (lf 3490065) (lf 115454224138252) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 1135030262339436640) (lf 1319067) (lf 1319067)) (node (lf 12101460469257547055112) (lf 9298276001523035996206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194319) (lf 122606687453222) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 828753594659684372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3187075) (lf 101162317971492) (lf 872488965)) (node (lf 16040452239) (lf 9298122862643030704144) (lf 16040452239) (lf 16040452239)) (node (lf 14765670596) (lf 9298086860234290741312) (lf 14765670596) (lf 14765670596)) (node (lf 8120901689) (lf 7248535640) (lf 8120901689) (lf 8120901689))) (node (node (lf 9887580933094851559428) (lf 102265520603176) (lf 891820483057057834) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 8265069172313467502620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 7748434226463977652232) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 900825483422752832) (lf 7748542345840383574084) (lf 14429905047)) (node (lf 12953526433) (lf 981894675969933352) (lf 12953526433) (lf 12953526433)) (node (lf 7986798631) (lf 107764957872148) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 891810587452260364) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 783705503087001616) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 9150449850652492824628) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255348851) (lf 105015306551346) (lf 8255348851) (lf 8255348851)) (node (lf 3490125) (lf 97862440861716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 107214463729699) (lf 990902974870536228) (lf 4764803079)) (node (lf 63225878437907) (lf 927827290380107804) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 7896134315027861192776) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 990866690986311688) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 138549404860456) (lf 7748524321546269409330) (lf 11745222791)) (node (lf 12953526455) (lf 9150666010240467468316) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 891787499385962504) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 8117459179931387346952) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 1135012667535654947) (lf 990900775847395398) (lf 10537361555)) (node (lf 15369576645) (lf 1008926169741606952) (lf 15369576645) (lf 15369576645)) (node (lf 8121098281) (lf 105014500835364) (lf 8121098281) (lf 8121098281)) (node (lf 3359023) (lf 107759387836428) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 7895990169053459496976) (lf 319523) (lf 319523)) (node (lf 1495254456089477132) (lf 8265123228703135580212) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643)) (node (lf 3277145) (lf 1098986069003108372) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7305658333200028598407) (lf 1008895936393117712) (lf 6789203551122010554406) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 6715425576528734748700) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 9298167929425630068808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 747672307484622856) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 878307492533633076) (lf 9003001997752602951730) (lf 1204243)) (node (lf 138001260109979) (lf 963869282075574312) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 12818087948) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408135) (lf 91262015406092) (lf 3408135) (lf 3408135))) (node (node (lf 85837127537679366701088780) (lf 1135020366734786638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 8855256906177794457646) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 7248535588) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 120953527566348) (lf 3522871) (lf 3522871))) (node (node (lf 88859811084653856798556166) (lf 7896026197850478526480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16175079631) (lf 8265042165009354391606) (lf 16175079631) (lf 16175079631)) (node (lf 16980549875) (lf 1004418178912763974) (lf 16980549875) (lf 16980549875)) (node (lf 3539297) (lf 134148204101652) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 909824986230177828) (lf 1204357)) (node (lf 10994520702000933650442) (lf 8855337954478412857360) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668770955282) (lf 9298167921729048674362) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 115455096979538) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885804043) (lf 1008895937198424092) (lf 9002902911963730853926) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 9150593984532266614870) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 747672312182259720) (lf 2105595) (lf 2105595))) (node (node (lf 1243022086335799300) (lf 1116992774085738550) (lf 945857084065988664) (lf 1243022086335799300)) (node (lf 516151) (lf 1116994970222805032) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 122610311200780) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 134148203511820) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 1135043456478969976) (lf 1826977) (lf 1826977)) (node (lf 13490495625) (lf 9150404814656219037748) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 107764957872170) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 91265370996756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 945863679390810148) (lf 1409392645)) (node (lf 1433745) (lf 9298140877041540218896) (lf 1433745) (lf 1433745)) (node (lf 16376365252) (lf 9150548936441364922432) (lf 16376365252) (lf 16376365252)) (node (lf 140754200477940) (lf 122610311331932) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3154255887) (lf 109962102112296) (lf 7305739413381651562546) (lf 3154255887)) (node (lf 31339772813353) (lf 8043744272225569259548) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 107764958093380) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 9002812823478508863496) (lf 8658067569) (lf 8658067569))) (node (node (lf 10738647176) (lf 963875884313002048) (lf 9002920942854914785348) (lf 10738647176)) (node (lf 1597507) (lf 1135017065582231592) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 122608834625556) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 891813885987192844) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 900799095143464976) (lf 6510092321) (lf 6510092321)) (node (lf 7315480645) (lf 8043681235024925491252) (lf 7315480645) (lf 7315480645)) (node (lf 7986896947) (lf 1099000916571226162) (lf 7986896947) (lf 7986896947)) (node (lf 3440975) (lf 882806686598234132) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764917767) (lf 89619861667856) (lf 990907372917112868) (lf 4764917767)) (node (lf 133602945179827) (lf 1080949679992406044) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553853078) (lf 9298086864632337252424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 747672307484491784) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 837765199141748782) (lf 9002902918560800620594) (lf 1187857)) (node (lf 16711622837) (lf 837765192095219752) (lf 16711622837) (lf 16711622837)) (node (lf 12987084341976450695200) (lf 105012487979016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 8117477194329896861704) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627475) (lf 963880282359513160) (lf 1098987168515063878) (lf 12550627475)) (node (lf 1630279) (lf 1080987063388209192) (lf 1630279) (lf 1630279)) (node (lf 13282196226605658701864) (lf 107764957872164) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3522863) (lf 990900775847247884) (lf 3522863) (lf 3522863))) (node (node (lf 1466531) (lf 9297942718657935556624) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 9150593965840568942644) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306159669) (lf 107758515585092) (lf 66528306159669) (lf 66528306159669)) (node (lf 3391835) (lf 108858899480596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 85764591607836) (lf 9002812839971183280166) (lf 40134926016521)) (node (lf 64324987297813) (lf 7896017197248293535772) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 8043744299713359953998) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824900700) (lf 882780298319003656) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5570207763) (lf 1008905283517022260) (lf 7748515317645549535288) (lf 5570207763)) (node (lf 1532085) (lf 1116991671687872552) (lf 1532085) (lf 1532085)) (node (lf 1876163) (lf 105015306240012) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 108856348934156) (lf 3211529) (lf 3211529))) (node (node (lf 14832378013) (lf 1008923977362178134) (lf 14832378013) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 9298023799943902789678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 134155384815652) (lf 8389533805) (lf 8389533805)) (node (lf 3440955) (lf 97859890610196) (lf 3440955) (lf 3440955))) (node (node (lf 127005338427527) (lf 9150404794865009737744) (lf 127005338427527) (lf 127005338427527)) (node (lf 15101141137) (lf 8855401025763917086774) (lf 15101141137) (lf 15101141137)) (node (lf 16712114357) (lf 990900776048754758) (lf 16712114357) (lf 16712114357)) (node (lf 3260771) (lf 882796790993436708) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 97863783039012) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 8265069165716397735952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16309248211) (lf 8265042170506912530496) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 115455969452114) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 1134996726765027356) (lf 990883184735125542) (lf 13624369291)) (node (lf 135802102669491) (lf 7896107269240841109532) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 9150593986731289870426) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 891787497708011528) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 878307492936286266) (lf 1098979471933505592) (lf 5838921751)) (node (lf 1564855) (lf 963875879145439272) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 134148203995148) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 909818389160312844) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 7084252365015470014480) (lf 1826971) (lf 1826971)) (node (lf 7181393995) (lf 8855274923874838855732) (lf 7181393995) (lf 7181393995)) (node (lf 1974385) (lf 12818513962) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 97859890659348) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 1098986069003108388) (lf 4630683653)) (node (lf 1974417) (lf 9150666003643397701648) (lf 1974417) (lf 1974417)) (node (lf 65426915254343) (lf 9150566950839874437184) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754200461496) (lf 74769206706184) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5301723143) (lf 117660831105064) (lf 7305793456577180106802) (lf 5301723143)) (node (lf 66524279136297) (lf 9298122869240100470812) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 74771018711048) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 7305793433487435923464) (lf 8658034785) (lf 8658034785))) (node (node (lf 12349341832) (lf 1008911880586788928) (lf 107759388000324) (lf 12349341832)) (node (lf 680003) (lf 1080977167783411752) (lf 680003) (lf 680003)) (node (lf 8121098343) (lf 122609640030228) (lf 8121098343) (lf 8121098343)) (node (lf 3326247) (lf 990893079265738764) (lf 3326247) (lf 3326247))) (node (node (lf 15100813469) (lf 1008885487810969616) (lf 15100813469) (lf 15100813469)) (node (lf 7315480589) (lf 9298059832039456702516) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 1004418177973239864) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 101160975794196) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 819744752043212816) (lf 7248478244) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 6862972507520915324956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 9150548940839411433544) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250171) (lf 882780298318872584) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224988445433233416) (lf 963877534318641198) (lf 9002920932959310135346) (lf 1224988445433233416)) (node (lf 32439015923739) (lf 1008901980485435432) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 8117513223126915891208) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 1117002669690388552) (lf 1098989367538155594) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1135039055815114792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605524254760) (lf 122608834625572) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3326259) (lf 111056580591628) (lf 3326259) (lf 3326259))) (node (node (lf 10773348921001831055364) (lf 7896017190651223769104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714439) (lf 9298276004821570879540) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389300) (lf 107764958199876) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3277149) (lf 111057922768916) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9740205152082650513412) (lf 878300893853155356) (lf 828753596807315494) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 9297969746852769595420) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 9298122896727891165262) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 74772696563720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013723795) (lf 1135014320561684532) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 16980074653) (lf 900819985864507432) (lf 16980074653) (lf 16980074653)) (node (lf 1892547) (lf 107758515421196) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 7247921164) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 1135024764781297750) (lf 270351) (lf 270351)) (node (lf 4899528773) (lf 9298059828740921819182) (lf 4899528773) (lf 4899528773)) (node (lf 7584211051) (lf 1004403883113906214) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 111055640756244) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981061849222) (lf 7379562399781945344016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159128375440) (lf 9298167919530025418806) (lf 123159128375440) (lf 123159128375440)) (node (lf 9298276040563618513076) (lf 1098987173548294214) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3211625) (lf 990883183660941348) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 108856349114404) (lf 90119)) (node (lf 31338833174537) (lf 8855301925681393827856) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 8855301948771138011194) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798679) (lf 122609103208522) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731907717) (lf 864780749122306076) (lf 7453367402570055188518) (lf 9731907717)) (node (lf 31339772796967) (lf 7084387479601361141788) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 6789149491433807593480) (lf 1056891) (lf 1056891))) (node (node (lf 945853788618670227) (lf 927841589735833654) (lf 9002902921859335503928) (lf 945853788618670227)) (node (lf 1482909) (lf 1116992771199516712) (lf 1482909) (lf 1482909)) (node (lf 1990819) (lf 122609103093772) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 107756703219724) (lf 3375377) (lf 3375377))) (node (node (lf 516119) (lf 1080987066810892384) (lf 516119) (lf 516119)) (node (lf 48933166948361) (lf 9298167915131978907694) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 134148203511828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3424633) (lf 945857082320945188) (lf 1597587)) (node (lf 11142328850567594819598) (lf 8265105194513416765456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 8265069192104676802624) (lf 16443400389) (lf 16443400389)) (node (lf 8121131065) (lf 120952655151192) (lf 8121131065) (lf 8121131065))) (node (node (lf 15944059559941) (lf 98966985670696) (lf 882806686598234154) (lf 15944059559941)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 9150666047623862812768) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 7231925392399170682888) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 891820484265033796) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 1135012667535654952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 909415) (lf 97862910623764) (lf 909415) (lf 909415)) (node (lf 3408159) (lf 101158828195852) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627507527822) (lf 8855139796094808195088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 8043645206227906461748) (lf 129207314768011) (lf 129207314768011)) (node (lf 2105585) (lf 1004410480989077554) (lf 2105585) (lf 2105585)) (node (lf 3391821) (lf 891810587452260372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1098987168514752548) (lf 1006706695)) (node (lf 63225878454323) (lf 819740897712603164) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038389123694614) (lf 9150666030031676768320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255332443) (lf 909801896485683208) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892722831) (lf 123151745310760) (lf 882803390747803698) (lf 13892722831)) (node (lf 11511056563710617616424) (lf 8855446047466539712540) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827035) (lf 1004393985495842824) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 9002893888271801679880) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644179) (lf 1080971125838446656) (lf 909835983628353606) (lf 3959644179)) (node (lf 1613893) (lf 1080981565829988392) (lf 1613893) (lf 1613893)) (node (lf 8121000009) (lf 122610311200788) (lf 8121000009) (lf 8121000009)) (node (lf 3260715) (lf 945863679390810124) (lf 3260715) (lf 3260715))) (node (node (lf 15101075617) (lf 6715398548333900709904) (lf 15101075617) (lf 15101075617)) (node (lf 1495254456089526340) (lf 8265105214304626065460) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16577880243) (lf 891820484734795844) (lf 16577880243) (lf 16577880243)) (node (lf 3424599) (lf 945863679390810132) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 963859940119330832) (lf 828753594659717158) (lf 11208417415)) (node (lf 31339638579221) (lf 8855220867485170778140) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 9298140907827865796680) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 990866690986377224) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1187983) (lf 1135002774548742190) (lf 990889780731117618) (lf 1187983)) (node (lf 12550824091) (lf 837768490630152232) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 12817956876) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 990866692060708872) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1008919577168183374) (lf 134148204101720) (lf 18143888187405)) (node (lf 118211393167559) (lf 8264952088618760306734) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266859) (lf 14965997604) (lf 8255266859) (lf 8255266859)) (node (lf 3424567) (lf 120952453791756) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 9297969740255699828752) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101190345) (lf 8855301946572114755638) (lf 15101190345) (lf 15101190345)) (node (lf 139104933028083) (lf 1099000917779185732) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473761) (lf 134148203937812) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 134148203560996) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 7896107262643771342864) (lf 2751766537) (lf 2751766537)) (node (lf 12470512453668972421186) (lf 9150485882748046737466) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 122609103372362) (lf 16712130775) (lf 16712130775))) (node (node (lf 1138699) (lf 963877533110681628) (lf 7748524314949199642662) (lf 1138699)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321755) (lf 9150566962934502342742) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 7748380183268449107976) (lf 974959) (lf 974959))) (node (node (lf 1243022086335799314) (lf 1008906383028650038) (lf 9002920936257845018680) (lf 1243022086335799314)) (node (lf 1564735) (lf 963872580610506792) (lf 1564735) (lf 1564735)) (node (lf 958565) (lf 6376062988) (lf 958565) (lf 958565)) (node (lf 3522833) (lf 5905874956) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 1098983323579875366) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 882796790993436692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1098979471933243428) (lf 1409359877)) (node (lf 131403384938639) (lf 8265123208911926280208) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376365266) (lf 8043744292016778559552) (lf 16376365266) (lf 16376365266)) (node (lf 113643749955258445950812216) (lf 134153237332056) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1171471) (lf 105564055535656) (lf 945863679390810154) (lf 1171471)) (node (lf 9076653868811560468630) (lf 8855364982673246896156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 14965792804) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 801715506368626696) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416376969) (lf 900827140743299136) (lf 909834882774548548) (lf 12416376969)) (node (lf 17248559289) (lf 1008916274136809512) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 107758515421204) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 97862440861708) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 810727101253877776) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 9298023803242437673012) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 122607492595762) (lf 7852679251) (lf 7852679251)) (node (lf 3539277) (lf 990889780730806292) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617368583) (lf 131952334995523) (lf 111057922768932) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 963856087935942684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 8043708267617806041160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 74774038544392) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 138546787147816) (lf 891810588660383794) (lf 13892706439)) (node (lf 136902151184567) (lf 9298239962830412316700) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695256) (lf 1004411577682149384) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 891787500258377736) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 108858899628102) (lf 10537361547)) (node (lf 13490495621) (lf 1080983764853276712) (lf 13490495621) (lf 13490495621)) (node (lf 7583899689) (lf 122606686879780) (lf 7583899689) (lf 7583899689)) (node (lf 3440943) (lf 1098986069003108364) (lf 3440943) (lf 3440943))) (node (node (lf 352291) (lf 8264925050528321617936) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 8855419039062914973748) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 945863686705791044) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3293529) (lf 909835981346619412) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 7231925408891845099558) (lf 1122313)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357895706) (lf 9150666034429723279432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 74769609555976) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1543675923) (lf 963877534721294388) (lf 1098976173398786098) (lf 1543675923)) (node (lf 1126004372998078618) (lf 981883680853491752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 6375637004) (lf 1892581) (lf 1892581)) (node (lf 3457287) (lf 97859890479116) (lf 3457287) (lf 3457287))) (node (node (lf 10478164982626875818004) (lf 981902377450422358) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489772093634) (lf 7379562416274619760686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 137454927306954) (lf 14966161444) (lf 137454927306954) (lf 137454927306954)) (node (lf 3277113) (lf 134148204101644) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120682653817520134) (lf 8043600150440423374864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101190289) (lf 9150485880549023481910) (lf 15101190289) (lf 15101190289)) (node (lf 16980582645) (lf 108864469663814) (lf 16980582645) (lf 16980582645)) (node (lf 3162467) (lf 91262283989028) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 945853783786012708) (lf 1335429)) (node (lf 10994736881380318601250) (lf 9150485859658302554128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14698602707) (lf 7600959383852160712768) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 122609640079442) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885902347) (lf 1008892084880957468) (lf 909818391442309158) (lf 2885902347)) (node (lf 93696104730989123407757334) (lf 9150449837458353291292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 9298167937122211463254) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 9002758780282980319240) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 9002956965054864048184) (lf 1237015)) (node (lf 516143) (lf 1135009369000722472) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 7248535564) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 801731996492808204) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 702640709391581200) (lf 1269911) (lf 1269911)) (node (lf 110514207752328) (lf 9297978767246163886132) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 107758515421226) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 990883183660941332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 107758045659172) (lf 2483134469)) (node (lf 1974447) (lf 8855446040869469945872) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 9298122889031309770816) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 1099000919389798492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301739535) (lf 109955995164712) (lf 7748461271151486107698) (lf 5301739535)) (node (lf 66524279136309) (lf 8265105201110486532124) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 12818571352) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 828737104132898824) (lf 8658067553) (lf 8658067553))) (node (node (lf 12349341846) (lf 963877535526600768) (lf 945863681135755332) (lf 12349341846)) (node (lf 565315) (lf 963883575726948392) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 111057050353684) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 909828284765110284) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 927820693310341136) (lf 1319069) (lf 1319069)) (node (lf 5033730061) (lf 8265042163909842763828) (lf 5033730061) (lf 5033730061)) (node (lf 8255332435) (lf 882810542673657912) (lf 8255332435) (lf 8255332435)) (node (lf 3457359) (lf 891813885987192852) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 115455969345572) (lf 4765048839)) (node (lf 102816619585683) (lf 1116978477548240924) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348809) (lf 8043744296414825070664) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315739) (lf 74769609424904) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 7748542335944778924082) (lf 9346855575561)) (node (lf 16711688377) (lf 864786790262095912) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450662432) (lf 74773166751752) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248821441) (lf 909801898767892488) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 945866979670638666) (lf 14698111123)) (node (lf 47834058006599) (lf 1117015860944044072) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160192310947151912) (lf 107758515421220) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3162419) (lf 108858899480588) (lf 3162419) (lf 3162419))) (node (node (lf 55528894308389) (lf 6862999522521609830416) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198023) (lf 9298167918430513791028) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867109) (lf 122608700555332) (lf 68727597867109) (lf 68727597867109)) (node (lf 3473755) (lf 1098987168514752532) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 89620666974236) (lf 7231952430489609371686) (lf 9740061023700435124228)) (node (lf 11363716797751741530148) (lf 8264952078723155656732) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138003542139083) (lf 8265105228598277226574) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 891787497707962376) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422740499) (lf 1008913530995081268) (lf 882806687940509752) (lf 3422740499)) (node (lf 16980074677) (lf 1135006070465789992) (lf 16980074677) (lf 16980074677)) (node (lf 1876131) (lf 122607492284428) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 111055640625164) (lf 3260681) (lf 3260681))) (node (node (lf 120957017759898) (lf 1080981571400237142) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486466157489704943750) (lf 8265042160611307880494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 122606686912550) (lf 8389501029) (lf 8389501029)) (node (lf 3473723) (lf 101158828146708) (lf 3473723) (lf 3473723))) (node (node (lf 819750800901554310) (lf 9297978747454954586128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174882961) (lf 8855419040162426601526) (lf 16174882961) (lf 16174882961)) (node (lf 16980549861) (lf 1004423676470984774) (lf 16980549861) (lf 16980549861)) (node (lf 3309923) (lf 909818389160312868) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1098976173398310948) (lf 1335431)) (node (lf 1433647) (lf 8855364976076177129488) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 8855337980866691924032) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 122609640243282) (lf 2039929) (lf 2039929))) (node (node (lf 111061010333835) (lf 1134992876326379548) (lf 1098969576329019430) (lf 111061010333835)) (node (lf 101717107859607) (lf 8043681221830785957916) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 9298167939321234718810) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 74772696612872) (lf 2056439) (lf 2056439))) (node (node (lf 1237139) (lf 927843788759089210) (lf 990893080339775544) (lf 1237139)) (node (lf 1564847) (lf 981890277923356712) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 12818087956) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 91265370996748) (lf 3473693) (lf 3473693))) (node (node (lf 1237135) (lf 7379400270195359711248) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 9150422829054728552500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 14965997610) (lf 7584211053) (lf 7584211053)) (node (lf 3342663) (lf 107756703268884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 909835981346619428) (lf 4630814725)) (node (lf 16174817425) (lf 9298239956233342550032) (lf 16174817425) (lf 16174817425)) (node (lf 48934106488855) (lf 9298140903429819285568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 747672307484426248) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 119857706909736) (lf 7453367409167124955186) (lf 5301985295)) (node (lf 35737953542185) (lf 8265123215508996046876) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 74773166194696) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 7453367386077380771848) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 1008911876090257472) (lf 1098986069003272260) (lf 1269787)) (node (lf 1614019) (lf 1117005965339246632) (lf 1614019) (lf 1614019)) (node (lf 7584145481) (lf 12818513940) (lf 7584145481) (lf 7584145481)) (node (lf 3424553) (lf 101162317971468) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 1080943082922639376) (lf 1319057) (lf 1319057)) (node (lf 7315628101) (lf 8265069185507607035956) (lf 7315628101) (lf 7315628101)) (node (lf 16846332147) (lf 105015709204536) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 990893079265738772) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 134148203937828) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 7084333436405832597532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900407449987498056) (lf 9298122893429356281928) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846119099) (lf 891787497707831304) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784716) (lf 981880387217866798) (lf 945853784188928050) (lf 1224996691971784716)) (node (lf 67623924949035) (lf 1080959575597105192) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 74774039224328) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9002956938666584981512) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1117002666804314179) (lf 990902975944425546) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 1135043453861691432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 111057050353700) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 990902974870536204) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 8043591143241168617488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165199) (lf 9150422830154240180278) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681396) (lf 107759388057668) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3318163) (lf 1098989367538040852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300038) (lf 819744752848519196) (lf 8117396146029278461990) (lf 9740205152083120300038)) (node (lf 16443154611) (lf 7084369465202851627036) (lf 16443154611) (lf 16443154611)) (node (lf 120410684874907) (lf 8265123242996786741326) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050869) (lf 990866690986508296) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 7453376419664914595896) (lf 14161207443)) (node (lf 1581237) (lf 963870381587218472) (lf 1581237) (lf 1581237)) (node (lf 1892515) (lf 122608700391436) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 134148203380748) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 1135024766928781398) (lf 221207) (lf 221207)) (node (lf 5973286983) (lf 8265069182209072152622) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 1004410480183771174) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 115454224138260) (lf 3375425) (lf 3375425))) (node (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955221397648) (lf 9150666024534118629430) (lf 131955221397648) (lf 131955221397648)) (node (lf 2023543) (lf 1098987168514957382) (lf 2023543) (lf 2023543)) (node (lf 3260777) (lf 91266713174052) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p34577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2485c52098a5201342ac920780fa481640086f98fbe1be2901c0b5044d1bae29685b5051e13b40f786eb0ff1480635985d90cdd1bf60488565015a1bf47b651ff8b2e164c28451fd8872118a7b6c1cf0122086a7b0c39707ba0dda7afc3890706449a7a6cbd917a247845ee4f4b9ebe3d347a583b51ed93d367af8f6107663d328fdc3890a220d2a7b0c3b91ebf3d847af83bf1e891bf68c786fca3f31a7c34a863aa3ef1ad433751f5824a114a8f9c3bb076e45028f8c18d032e04d28f7c1cf0132086a3c9c7df0f2547b60c68197027547ae07a803b04ea46848f4d19702211c5e3ef8716a3cf1e5438cc77d0e3147961df83c11c9d478e27c84fb0cc145de29c9176844b160c18b80b50449478635a86430aea125433891df8b4620cc41a880ca3bb1ae419351db897a1b0426a51d98a3215940e78091237a08648c7872ca3af16c40798111049e1d5c38851d58682132c2648376a3a7026410c4757905a1d5a09ed03b0a2a40f209cc139031e04f28e8c10508410a5618a8294a39f1b743c7516b862245aa8e6c29922ed472e0a9814f075547263bf874d907e1d328e3c4bd09aa05b48e2c7e3238720d438e511b8c0a446a8e0c6510c9e14220fdc1d303f545de0e99176a37715b41d683a9004a195c28451b98302037a8dac14508dd46c62c181e5044d46a632b841d090d469625e81b522d613548cec7870fd31fac3f4511b862a07942c18227030a0a5a888c12303820b3409d510b8c9a052c17150b98b121aba854c4c5096613726dfc4c70636197c35747c18b9a041412e47978a5e015c1b146f5840645d4373c07b0dc71cbc36ec82f0de91956373911a83bb077475b86e30dba4694885463d8caa1aba31cc63d0d2e18e2371c03120511b7637184f509e21b7419c910307ae0eb23a0c6c90d091b7637181dd1d6e142c27a84f12052083c1d691750e5a1b743cb91b507ae0e0c88146e38dc6446a39cc20f22e91b8e37186e7a37243da371c1dd1d6e3cec01690a9039e006c373911d0a1613d427790292236083c2b291750e5a1b743f783c52232108c888833d0b5e13b42949103071e46a20eec6e7223a13dc27a84f309de36fc0ee801b0046023c37184e309ce13ac2d785b1222242e48ce90f72052446c8548f3b006e46c439686dd0e721d0410d87c105b641f41308205050a07bc02b910307220dd42258449055946de8c9878ca33b0d1c37385228dc7446c81491a50dce44748858f3b006e1b8c83e87c10e821b7439691b08f83077485485650396023c00d84f709de086410f81fa8dc7077479d80372152159437385230396006c28584f509de14ac10291750e5a1b743f784ed0672440c1c891a883bb1b9c88e850b09ee13d427881dd2052072c8db919d21ee010488d80291f7a00ec8e091c320fa14ac8dd872d0e661b7437187ef0f820cec2b184eca3871b9c88e81dd09ee13d481491b7233a43dc020802923823ef401d911b0396142c27884ef03f642a410f856503c21cb439986dd0dc61d0410c80990f831f0488551c18b5e16c48888105217146fe33485e28f831f041d741db8396076a8dec1cb006e07828dbc2751f794676373911d09ea13c48db872d0dba1ef479d8fbd076e0f048859119233a0eba8dbd029007e072c28581e0904706dc09b41dd83ba40a401b8f3a83bb46dc0ee9028900f208c40341dd80be41f40e6850b03b946ee0e6850b2052077610281dca36f40a400e804500c2440c88d872d0dba1fbc3a0873900be41f40e6852906721b9c88e850b09ee13cc10281ef050a42a42b284ed0b6242e413082db0436024479d46e7a2361b9c8db90290a4243dc01f83370396446c28584f709de45d4102820f20fa3adc02f81fb2152087c2b2834b0f1a1b7479d8741012208628d5d1ab0e8146de29090f7223613d4277837906fa0e248818eb700c20dcc1eb91b6a3730f0c79d51b5879e0f5c8818529009a0d82373c7350dce1e4c29090f7236a46de1da910aa36b40a429090f7007e0cdc28584f509de0d2c1bc837d0712440c75b83d700c20dca3e0c7c1103a46742f18669223146ce371881d0bc546c60e591a11f7946be30d812d055546b6074808c8f471e8c8d5c82d0f1946a61eb8372a34b469479d51a781ea04428d2c3bd2235468e07a8112a343147413a81e0a33f186c0968452a33b119c238911123370cf42d780f50829466608991978e661c5640487148e4f062c3ea88350e4d4656329848686a70cfc1c783d706a613c41d6473d899616641f246eb8dd61cf23cec7df0f39464e36e8796a3231e5c41687fa8f5720443d5518f905a1d028c6c125034d462e37187c0800b001400087fd8a520d82370c6e10ff9462619f83528f331b843cc5187806200b40178eea8e7720bc39d5185905a1ce23acc7590e8b208c3a251838a5615628c0c0e322ff1f9c385c8110e1504ae0958127005145f6090811f005145ee3298153090d45e605a80e0a2ef01ac0fe4be98ee220fc418432986220ca2583cbe905820acc15f8b0697d345dc5f482b5164945de15b82c315f544368bb910d078643ca8bbc3bd076e43ea765c37d07120e147655175839607728b9c69d0d3645c60318067034d45be8b79171005a00c47755171a2de394c01b8e3aa2df00bc01a803b1c7945b68b68f690782458a8b6c3c3077e3d9a8b5c1b5064d) (ReplayFast.packedGroup 6 0x496e0da9256a4b3493c193521d96d22eb490e8bbaa4af0ca4927c7870fd21352921c7930e091c963a58724a43b2f7453d92090d7206b419487870fd2487426a8bd4a3af1fc43f04b6986062da27a6c05b00ba069a5e5c6e50e092e5626e83e707e612a47a64b69a3ae07045ee8bbb14f648745ea86b7035e04e425e808b13ca04dc08b8123024a2e545e583150c122da28c0d18124a52da6178823304762e7c5b48bd90286191405a85832463062c3fa521d87ce0fcc1fa8bc317b2279405b8581015615d435a81ab2433037c2d1870f1029484e28d9240a3f7123421a51f3836e04d28ebcbbb06562eb41588bdd0d720c943c3870d05b2475c909806f011627940d891f317aa126c35c90a923f5484e0db924ca3af2eec5d68bdd14f648248eb521186ce1152904c48d249d475e1588bdd0d72475c0e191faa407190c40851d785622f7435c91d723f720fc5ea51f387ce2f0c8f5c0b701c1477640785a2a3af137425283e707e63d365e18bd90b023d328e9c77b0fd9471e08285cd04bd46fe40b8674a37719bc28a8670845f0c7c11751b5868648628d2c1cf242546860e992428dd7073437551798706482288dc1d3242142e60e891d6909306bc8e34847857a446a37ac0310de921160e9921c908700bc08848418a2a46fa41fc311234920f626292308187131c0614835877a47ca419c03323f5194632890b8905f0c5c901482d86224772414c1cb23d520762b491d2902312fc8da47fd86721ff23f5c03b23411f7e1a191ba8fb3183431a41d98396076210bc1cf042d086e0e7821a843b073c10e4219839e08621cfc33b073d1e2e0d8917889ab12f426a435d86720d721b1c33906c50a5e18a829683df07340f741eb839a07aa0f6c1cd03d907c60e681f0844f0c5c1134293862a0a4a170c31305c1077e0e581de842b073c10a41e183960782128c1d104a10c9e1888326864b0c44192432386220c8a209c33d08250d7e19c835e86c30ce41b0436586720d92207c33d081d104619e841088d712fc235446f897e11ba1e9c4c307a51e263c587888ef71e2c3bd476d8f161db23aac78b0ea91c3e3c5870e83171fac0c540598fd60162390c7eb0e411eb63f587ac8f731fac3dc477d8fd61f62386c7eb0e19003e3be800e8e6f1df439b46fb8efa1bea3aec77d0eb903063ef80c08dcb1f7c37247cf8fbe1f3a381c7df0e051f0e3ef87c28dd32044374480f9022203a3dbc8110f6d1d4640887508ec320a43b047c790521f1a3d0c8290f41205e41a88328fab20d43ea47a7906a1e9a3b9c8350ee51fc641f87f08ddf20fc37747d3907e1f4a3d8c83f0f611dc641f87708ec720fc3b14809901220723eec8090fb91f3640487cc8edf20243b747cb905e1f2a394c82d0e511b6e41686da8f7b20b43de4693908a1a4a3fcc8490d251fde42086928feb211c34947f390861a4a3f8c83d0d2516ee40b85ba89db1fd427647ef8fe613b2395c7f109d91ca63f784ec8e4b1fe427647058fee13b20c5c72b03151bc6394818a8ddf1c940c540c18e0a030202cc6f100b11bb637680588dd31bbc02c400f8dd2003a372c6e5001d1b7e36f800e8db71b6c007471d835e12f426a87e3106a1c740a1816f1066191433787e1107e1dc413682e2a4ab0f5c1d842e386260b8a172c31305c911b625f846c8887130422144478982111a222c4c108890f5626183d4882b0cf420a44d3897a134a267c4bd099d134625e84d0a46706d49195195898e465290ac4c52429483e0e9920ea3eb13248fa51cd8a724732929c1b323b545ae362916aa3df15a48f751cb8686472a8e8c5cd23a146f628c91bca15306f4854510b8626442a3cbc3390f2d46a626391a8a2f712bc8bd4231863e08c21f2c4cb07c9120e263848287630d0c1d843ab86860eaa1d4c34307510aa618e82a8855b0c7415642af863a0aba177c31b05dd07f60e981fc83f3074c0fc41ff83a607fa12cc1d504b109760ea825c88430d1421041f783a607da1bac34106e91156264845488a7132422942a7863a0a9a155c31d055509860ea826084b7075412d425f83aa097a1bbc34106ed0dce1a0837286df0d041b7437186820dc21d6c34307590ebe1a183ae889f132422744518992114226ec4c509b9122e263848a890f131c2434485898e1212244c4c7091148e61a09238a46b0b4491a519f8992467a3e0c1d50f8146be18e91aea4a345dc1cb524f8932127c5e88bd5098e4852926c1230269492e01e834aa493479c1a5524781ea4882922c4fb0bf91cfe414873ea487049490e81348ecf20a43b352418bc20d2c3c9881ea47f03cc910523d8e2e207a91dc05f00d60e5a117c6af045e069a91cc06b0a720dda91bc0cd019200a21a5c337069548d618e861102460aaa919c4bd0d8a134a918c4b109b90da60928368a45f06b4916c14302dd030e0ad80c3034d48ae0d787ed02de1c8e3c5872289af12f426b52298b1616242845227863a048c15352258fca209e41488269ec70ed41e18f62a4471a5c34f8684a4430cdc01e811123ce0d2a90fc345067e10c21b4c4c90c2e0da422a521d899245dc907861708a9486e0e18136a4330e5c1eb8376a42f13140e186cb09b948560e184dca427159404884ed04321fe43a5c77d0e954846906920f80be07f2906c5370a661aba127c1d1049d482e0db8132a173)) (q (ReplayFast.packedGroup 6 0x20242ee4d7981ea03cc6c28d79275b0c6c18e93ab820a173413053a9808246229d3c7550ff14e96088923d0bc14e8e2e1825aa74315947b64387870e0d2a9cfc6250661465e088919703b14e761c18529273701341b15399807604448cb81de8d3b1a74354863aa69f00fc9a753978b7203ec20950b9807642e29cac8090e654e4e38b8110a71f4e1c16c4d8f9a9a144c691938f1a9a00ec6c7939182221c5439981e0a71f0c6c18e80ed01e609646bc538d8a3a16c49c5c5e110421cdc0f053898342064c09b53878d3a1aa431a4d8f9b1e35e469182691a99363e18d831d1b1d4e160d081930269363e12d85c31a46363c13a8d4ca7070b5409b5381863a0c7c9bfc05f03ed4df62c185a2a6f70c4c32287f0a6f31b0c9bbc1b1253d4b7e2e592dea6eb19143384171815606ac0b853738386049426e93718d2e1152970c0bf25c14dbe8c584eca6db0f0c7e4536b824a04d29b4c7e90efa13540bc846ea593124432186b7035e4c54964536782ba197c24353658d8e17bc31b53178d6e4c5a9b1c4b3010f1b445cf4083810e020c0145361a4120c9a9afc1430c8a0b8a9aec619055d4d6e35b849109a94d6636293578366135a9aac609023a0a5a9a9c49f02e14d463b3877494f7128453d534f8a3e0d2a92ed25d0ce94d362c085a2a697181414b5349884a122a9a3c6250c5a448a9a2c54b16a94d0e2a58b5ea683190c8dc515f8c0618ba898cf4b106a44c41e1915e81ff040c07f81a6a67f456c7b483b722792b1624d849d091e2b1299ec417089d45b68b6913aa61f047498742e585ca1dcc3c0527b836a49ea99dc64d2535477625085750d6a06bc96491dd23714b460d586b501564b425b4c1ab0e1a1c845b4533781564cda99cc0b7266f06ac9649335a2fe037a999c11d0c12062c3b582948de31bc406f5331882e114a993d32702ae0962997c04b03dd4c9e3e0932704b54cb60d792c8a657190c33853298936128456453278b96121a992c7b70fcd4c8e153861504bd4c860a68176a63f0914885531d848a0b8a98dc12d08a94c660928454a62f134c98ad25d0cdd4c4e3b687f8a3731adc8dc5311868a0d0c242530f8c120a5295cc7e109a91ed695c87b4a61b055c0d3530ba4da0382984c9e502e129ee0a1864514f605c28eec7e70d16477238ec49f0e394c1e38b8748a60b105c8cf5303828e0b8a980c6e50e9105060848140a5ff101421852fd8faa1f8a97dc32925f305c497bc7210f0d4bd605b80dea55f4abc1a552d18aea4b42961c14325854bce0a6814f00514bc62d390a88de31c2c37852ef8faa1eca976c6d709b91e8e3d1834aa5d74b1492952e987364b9e3d883d2a5cb184c35752e387364b862c383d2a5bf171c35752dd8ab24b6e370872ea5b31e1c3f484d6a5af105c243869f08a54b560918136a5a71b2c41e52d1816a160c90c52cf828605c2952c1ab254a4b22966c0b501bd4b2e3528230a593127c963c6b709a94b163f3870b0fc21d3405a8583105e082c07052c38c8a0b928c6c4c923194b0635c92bf86524af633892bb902e1e0295cc7c708894ade0da9256a56b105c8fa52b38d82497c9294bdd8d862f72958c181253d4abe39b8794a55b45fc26b52ab8c9a0e6c23752a9817e0f5294ec1ad25394a9e32f848a828305040b752a58286127c0d787e3238602ac0b852a382460aaa930c58124c14a8605a929f8652482406f4bdda50a2f5640a85a297a315d435a84a1028a190c1cd8671251611ba53dc67113cb1c8c41d433186620c2c19889e517aa2f4453d471f82e21c7c06f4bad8bda1a12198c9e517aa0cc45d681b517ba126c92b529d893e495a94dc14b08dd498e9318134a53306440cf8134a52f048c156529580be07ea949c7210ed546e692f84d496d346e40b849e593ca1b545b45291a4120ca2947c6b906514a360a98488a50716041e9433186622da25ecc07501c12f0e29c83749777051424c8af58c8611ba4f2cb6913ca2f5494183310db127965b486b117b22bd436586d717ba2eb42ba928d13ca06c41948785101e168c2a7858117760f9c5e1528d95ea2f641fa854f17754a2e3be8838a4ef06bc93b5289836e05da0dcc1b902ed4a1e0ae865f09114a160d69280a5074a0c5e8c1af093a2f42941c30b14f54a063618328a4ff19c434585a2a4fb02dc194927981c24826386878696d32da41858a7b24122f5424e9278a4f71b14194527994f648245ea81af17a22da293bd253238a05c293ac71102212f465e892578d8a495a939c13924c7048c16c5261816e0f4a92dc171238a1352904c1c309ba12c45b448158f1220525e8c30517592da65ee8b6917a2126c5ea4bd196d212349048b9f837a13725b4d20916d22bd49308bad17ba1ae417c8b9f17a2496c5ea4bd197ba191435c81b724c6279403a81b106521e1c3c0870d0efa205c33884dd09522f440a5846f077a038a938cf4d011949ae2598176a4132f7453d920914f62da45ee8af524c22eb435c81ad06521e1c3f4870d09aa2f54935926313ca02ac071526b80ea49ac4f2526f89aa1fa4409526195ea2da411d9260a4db1ec4383526b847a4982934c587044d499e0b880e30e3f1c2c38f52658c8611b2931c3f924c3153c5ec525f8ce2497640b87e2a43b494c5cad17f01c12da65dd8bdd16d22eb490e81b7172a2f5424d8bdd0d72) (ReplayFast.packedGroup 6 0x1fde1a291d08fdf09d40ef47739a0648e4679475d80c20dc225ac6cb096a2e7a3acc4a1015606ac35a92b125f51c9626f834a8c7b1ae432192be8c0301ac5e143e38d9e18ea196c6c90c7907fe31682090ab103e60ff80411ca6505407c860104e639cca21826301ea330c66285af002a004c202842f0e4a39e41d683af08ce11e42568477095610543e2874b065a508c740432d84b20c3414e829b065a0cbc0d383e30d5d1c9602083bd1d0118060208e5301ea16bc0098e810c021f0c20a8467075e1bb61de8e788c0301042d7881f1cfa0d6e2878d8483ff505441494150a3a16bc020802b03fe510c1ad41ffa82a14742d780410056180472d827103c21ccc40481ff0bc11806009804101f21804a0a851d0b5e0d3c015801500221c948ba872d231e1ef420984371cca10e472f837509f61bb2392c7250eb11d161028e548e4b14742d7833d09f61d141d78e6104f6149427d81cb04be0b6c3928e568e8b16bc23384150f8a1d2c3764601a82a14740e585af008200ac00a8011067a03ec07a8e590c021cb40f0917504e2396c734875909f61494a1287450fde159472b4759840a506c72a46018026010407c80f501f63964a0a8015231e1ef430082711cb639a4a1284fb0eb20ebc1de8e608eb316bc1a780410022119c207843706ea397c21c8e648c0303d430046eda84a39a2300c0410b5e1474015835b83c21ccc40485e10c4a39920ffc6291cc903e607c941483d31ca404881cf231e3db40f4821881f3157c2d7834f008200ac00a8011067a50ec0ff824301f2394c7408e6f01ea14540e780910eb23db410c835b03d21ca21adc0411ca600ac93a41e9867a1ef436d84150826046c05d81e906b6442c3b986ec81f307fc1218011002a00ac020834f2876157c2d7833d039614743ae81e101ea03e43968733197e32f47348e57231e1ca440491d91eda178c2f085850c8a1acc30087f71d3b1dcc17141ff808207fc3ae80fb01ea39623aec51d002200540158041069e50ec2d781e10e6620242f085e30d66072c2af833d0e5a1ca43de84f9082a104c25f84370c860dd43ae8ea31d3a10e474f4ea38c0e072c04891d90db60c5c2c2811b017607a41ad86e90d251d767518ecf01220d6c36d41ff802200540158041069e50ec27c855f0b5e0cf47298e811cde39c407a8515039e02443ac8219043e39f4a1f84130f8a462c3ae800f09da093c0f4828503fe39b2a1fc437087250fa3acc4f90abe0cf43a487450f861b943f78413086e0d6ca1f425184a21d649d0543ba876510ea21826b04da394aa21ce5904ea39c2a1dc2630a0213e42d7833d04be097416d943b1ca63a0473780f504e6073c04893a11ce61d2414c87c30dca39b42098057086e50fe1ba8e76a877157c0e582750a3a09c47348e571cb64e8414c87451caa14ac3f75415808200ac00a80111cd63a0ca1d872d282950ee0208e6b01ea3a0c774943f1db20054009918f0f7a510c13182691d6a51141d78467082a16a4a1d54458a0250eaa21c041005639ac07a8e8323d23ba2a20c0f5272150fe020943d877a3ba2a1dc25f05b64e847525439a33246f2a1bc00906c550d69e1840ea867189422f54318ca6120aa0ac51303c245d4134826f040a3ad475d8e970532505427d81fca85f46640f0542d8bb650ae2ba8552a85318942a95427a5b645d2a12c27b04be0b6c9d08e56a8470b6c9d08e6ea84314a41c1804d06c1507e3e18748a83b0e0c8a7541b853207f2a0cc52b265d505e29483830ab15056131826f04ba0a6475d5411a8220d72a09c7fd28234f0c208540f85320972a06c7c50e3204428f4d1e92379502e27884ef07ae0dcca04c01b0759501e01b80311c8533e627081e08e771cec3974cf58d8a1352676c51f007e0782673cced19f6147c01f8cf919ea339c0798269272150060d692fa90571e2441553ad8d7e18bc4158789064d465e35f83269c4311c41d54d1ba30a07b267ccced0486348c67c851f0a3a4f7c6f1826304fa36dc6968201007638848cb4cf999ce33e468d8cfa9c4303b47104d1b9a4600fc100826f03be1cd438b93ad280133e667c8cfa9a1350140ef4cf999ce348c01f93ad039a342467c94071a3609d4a0287eaa80f0c6c18e85c304fa096aa02c0f523d148662ba9218a807189c2f05401a34e34229ffc38327c14ff618f831904814fee29485569c4303d418d831d275a09842e18e20a7f302446ca53f780660d2c8e7807a8e0b1e7438253f58ffa4fce8c993f18f1a0d2a8d9d1b30f351c962b4872523dd4fbe05286daa7db189c19853eb8a0217f29f4c31d06324e3a9f3c1db25b615529f2c5730e514f8e01f92af03bd4f86026807ca7bf0c6c18e8de32746368a9eec3cf0ff94f6e01f93d9a55e45d29ebc38327ab01349e9c03127754f4602693cf8e6a1be403e53cda5b6155a9e5c5650e514f260089188a78f13e41d64d239a464e049c253c581e609b49d98843a47a210a9d9c50f04da4eca9e1d18b0f354b7628992dd03b14f06362848f107d4efe287862522f14ef626180bf03154eee03e93b98dba1cbc8ba53b781e609a48cb53b38b6236126a6c6e50e69348e6a68d229b1f14a41ae4d7980c20dd26a6cd792766363c1318d4d276b00ec8f453b39a9a00ec6c782630a2607829d8c521275f01041ca91889b0b18942f045dd8e66))) (q (q (ReplayFast.packedGroup 6 0x1d6c26284c90976132c1a5878d0f2a1e448c987bd0e3220243e68cf31b1635ec6be8d87087210444a98c4d18b20d8c05c805506fe04348fe862b028a06bc37792b89afb1324263834523a210946be4d7b8992131c07a80f31b0e1fdc6bd4d85884a18d2679cd4f09ce0dfc288834b0f2a1c643c691931aee1d6c26284c9098e33cc62b8c5906c6124c6c0c009021933ce6a784e706fe14441a587950e32132426384391b0e0d148e88d7b01e633cc0b4810c9a9f00fc6a74d7d9af64ecc6c94d7789ce0ce43ad8d77039e33cc37a8d7d1b1a14342b28d810852108c6c98d8701ea10e42d78d83a6de104a6c0cd8d19e60f0c6bf4d7d9b1635f46bf83c119e535f60d18195257d3176273837f0d3613142648195033a1a9c2638c5d1b1633cc0bb8169153a2a8454f84590922518c55385ef0c693176273837f0d36132435384290c6a35f462e84230872361a6becd930c4a3622234c29908d1026634d86a704c609d413782690132364c6e28db5053218d4234c32b05b10266134826f04c6139c26384cb1afa0dfc2348d7f1b72369c02f8299283650942e1825d04b607dc27c8dd300460b6c10f83b11b32373404c85690656087416c87490c3e1f3c8fe44698346065409b84e706fe09a41318427085211a42648195033a36c46d5843902ee33dc0b48395153911a62148469053236346c583c519e511a62e184c70996097401183ab0852109c273837f0992131c6c08d871b16360c21c8469072a315a6c0c5c304ba00740fb8041046a0e540464d7d84d209bc13184c70996375c6e08d891b5e017c2e182992836097427c80230762381c2148e2907763442684c79d0e69333e01793e08e7300c439c44fd85320b62273c4e7256105960d5816902ca1bc2273c4c70996139c27c84fb09fa20846c0805f1aba072c2898ccf06f20e546e4803f19d60d2c3c68795231e1cdc684820d1afa0a040f082691bda0a640fb825d043e008c6cd83b1103a37a2684c8211aba333c1ca8dc9007e0de428993d8999f03a426284cb07f9331e9e681de90430e4c8c044fd89ce13f426484cb1c02143c6638821247251448c0945d1afe0de43128e01198e13242638ceb086200f48e8924104da37b2663c4c9098e16bc2d88ccf23a237b2410cceb1c02357413a850f28ba3614410873703961fac67544e7a8a63574a298d8109ce519467544e799d6139c6f69425199e48cc6be803b041a144c68447738e2e469a273d4531b02017c0d186a70486139c15581fc89cf514c6c0920f252a3574675851304d2087c6c08d9b0ee600ec04881e10e5a463c3ab821909ce36a23adc5250a5614a49ca8cc728a61d6c6755233a8a651b23adc52b0a524e54663875b0a4a3604919946584d209bc6f694651af9517e2108430a72b01bc9584ded8992132c6f6475b8a5214ac3ad945c9b77083c0ef4da9850a0a646d480f3049d34e69ca81de8eb714a4295875b1c0236eca2f8d39246536ee294852b0eb638046dd93b90a4a068c0ca8135059651449078d80a8db3604a32c05f283534e631284df09c634e23adc5290a56137c26484c70eb6333c21385c128ca517c210838501da48823add46d0eb651c491954738dba1c4aa38c52b0a52331c1c584df0062083c0ef87350e2e1be403e800928e11d6e9dc85290a56138c29294511b02483c02f941b050a36a491980fb049e1d6c38b947199d651be01d8110a8db137ca2f8385248e519269cc03f1a7137b66d492391af5333e26484cb1b0e48e46f64cc78992132c6679239198d36ee2e885290a561a6c3538635273e51726bec4c9099636ec91c8d7c8ee713242658772a79f00c49e753bb80964eeaa35d1850de550de102820f198d48ce26484cb24654f2e8c99436a3031324265875c9a4b1bec3cf4ceb8dea33aa660c37f06fa375a654c1b32301328e0e7850d279531ee12e82ee959f328c56746f58dea34822b8c5710aa51bd663d9465006e144c26284c709960eac1d4801b09f21bd42ce823d046e0ff40fd83791a4a0814a3546f5898a132c20083fb01aa03a411a837903f63304692804b0de9328e6518493195151ae9e69174a8d351446ae41ed8a56012c10581ec8e73144c39c54678a2645d26fdc4c9099601340258dfb24723632a2cc0e907f948ce29585291a9e48e46ae4d39870a490269ac1b50d8a0c9c8ce923298f7516469c8d3518f60edc6984c7b8d361a9c2148d4b1a8618d4312842318f610e469e440d8db610343944d359a7234d40d18195076e34c4a288134a8cb1324265852b0a52349491c8d34a8c72a942498c6aa8c31ee41e952ad816e06cc95680e0a8bf1324265852b0a5235fc91c8dc8a8bb13242658d89247237ca700c4c90996364c91c8e0098f7132426384cb191e0e6c63d545b9b1648e46fb54599a8e0eec69c545785b63db2a2ac0570a5e0d82a29c06123a9514626484cb00c20e441b8544fa75e04d2a26c4fb04b9512e26484c709960eac1d4802328931404210544785b60c32a22c5c304bd50fe1c79188817b1a2426a40b9817202f436d543ba57619b2a12c4c9098e1fdaa11c111247b48f42f1541585f2097a9dcc1a3032a04da8f3d1e702194bee3e5878ea57f0e5409a52b18346065409a5275811604d2751c6c3064939660da86c50c8612444168d03a57619ba65ed3b901012f0e22d845d1689) (ReplayFast.packedGroup 6 0x14c41cb54d388ae2aea4b0c97b08ae25824adc97508b6256aa68c45d08b2306297bcc9726aa2ff2657c5f7195d05ae0d694c125ee05aaa67c56b07595336008801301a5532e08082e704b15326122930ea98f2d5c22b8b48a98b531464c845718dd531622e845918b510ae1a2833f085552d6a5a8430a5430e2472551658c4e45928ebc1d5127250e448d4d7f897a475c6bf4c118c8630428e2c49f238a4a82a5cc4ad2971530e92087b90f0d53060d6832684ab0b2c12a459b89f614042cd54bfa6f61dfaa5ed37b0c8a20c43374d7d80621b9c39c45958b2a35f2a5dc5d1086152e620e8daaa96f0d141a0844ea96b07541a285cd0a11095612a92a2a96709b480c54b186ee01a415754af8c9a052c23654ad8a3245d23dac0b70f69106620c91f4a6db3f949b68efaa49f06d4362849b249e0afc41654a98d6e52a2a55c1af133949660da9258a953126c26754a7878a3d22992d3252481529691994a3a5de49023dac11d0f69279632181450cde27940b747b586ae18243da54a1895e4a32a4fc6bd09ad5276011801d01a546be12991aea93704b415754999b1a0e0c7655497823a110aa4ac6990d4a18d2915d22b09a947168e284d2a9271af45ad5491809a4e74692807a9d97510c7655313862a18249899354a91f063424347b58f6a0f52a46c49f1a69522e7e4837d1fa1522636e86dea4b3127492c544f8d82135a6c6cd8d289d3d7e3b382969d833d7c76045fb869a17ec2914cbd806232f28dfc101034d44368df87809e6f443479f8f33076a3cdaa43c0310e720e0c02686e6a90b04b41564d1b9a361cb2a41d17f01b552067c5826b1f3551fe7ca826920e151f608093d8a8f706b441654798faa1e02a3bce6904d23acaa3ac14526124caaa21d4431cd609a475a5471807645d238ec6b70e3951b615e8be6a8cb2c8c15d8b04a8c7019c0fe545d84da3dcaa27d0471ef609b48095441a38e0aba827d03b1e260edc827543982ba0bbaa0cc06b03f54e560339394a80f0efc7834ecba8863a0a760cecb1d81500e768837d1d8d4f66173825ea79b1acc2ec862ea77b3dc49dbc26d1fe14e5614f81fca7030ef41e952d9836a4b629b7c35708894d4e0da845d25b31b1496c916aa683189c8b351d78c9a475a999c4b30801489607f8420a067489426b4f0b9e1640cc1de8f069e170f0c1da8f0aa2c3450c8b083b71edd4c6e07e825ca61b01841b952ed829a041a971c037287147a601b91e8a59b130499952bf8a1e500a6c9c1b11b254ae62489340a55700ec9db52a1835e4d4a94fc2cb25a94a3e0d892a0a2374e0488d4d89820236226bfc1af1afd35ee0d98d7a9b77144c6dd525d806e45d221fc511087d0cb618d832ca4af0c5c9de5241817e4b8a919c14b255547460d892cca39306cc92b51b1862e46c28bdc20b283145c601f9406906706b49474337866e20ca3f5c1cb0fd5457e263917a9c0f0244700c565043137b628d83869bd311c41d74dcd8c364c6a6dec4ad1b79371630282949b83135499283d49b7b105c6d54db98d8215d492e932c9b57054c2434da980d20dc26cfc197031e05da6cdc53106e5366603281a69b270c8c8e4882e9b1b363413582691fad36367d3827521a9362e906917103f936260ce819b1b0f4b7c12f4d7f8926134a346c4590d1909e612282789afb16442844d7b816a4cd4929483f8d8a20fa6bbc0b70b020f5267bc1c725d932ce04e8479075d32be34c86a10d09030e3638634810706fc061808318bb131c9864c4d891e494a4f6c5f50c71254e0d9935a903b06b4967468d8d7a457a315c5b1049d12ee13a826d1aa510fe1be924a80a301441e8c5210763068c0ca944e80a30144675405588724e5a028c05100a9026613e825c80ab026428884e7198201546d780f3244205961348d6680ab02e4958805f0132139c6608511007a0d2c3c6918f098e132ca1285c31c2e359c07a81cb2442098c1378dc10532506c0fb825d09f2087c01183b11b3e2074703405181724ac4037809909ce3304288803d06961e443e687950e321e348c980e900aa10e40b2805108ca187c9dc895307a235846d580f304d248821e8c953084a33dc076922104c631741348db102d23132028c0b9013200f42738cc10a220d2c3ca87190872059421f845900a1059608a810d04c603b40798cf71b5635842e1825d04de0a646de40518132139c6608511007a0d2c3c786e10eb6154c36092b10f1a464c26381af02ca060402887fd07a202dc25d849f092628d42f78a328977135431587e10fa611aa0b2c1af00de12ec0b284d50fc21f9c3e9870b01c218ac0a2846d0d1a1bba315c1a3032a131c519813705ae0ac441f8a0282cb06bc26484bb098e12340b4849f092610b41a291d119ee03b43159221146605946578269196518ae34d86a7098e18ec2f78a3505ae4a7c61f405589ce1d6c1b1846308c2002402a80510c56188c316810d035e12740d184c9032a20fc26a87e50fce1d9c385829701c227b45008d4f859a04da67bc4c9098e33ce2e084208133068c0ca813519d613242638cf31ba617042108d5901da144c01d8099272133ce6758d59013200ec289944099e3170c2fe4cb1807646640ef4c5d99e205a46b44c4d88d233da4a9c27d08d102e66c48d77017235fc62e8cea817333ac6a785111aee139c1bf8cb10672)) (q (ReplayFast.packedGroup 6 0x578618f85970d5d574e7208e5104d638f20adc15b2ba5577e04d83acabbb04948f95309a61219baaedc66f2576465a2e0c6570a120e8424445bf8b7e17046d555d990761e2419455d78c1e4842aeac2d70481574e0ab8028aba30b5409c55cf85aa18da95ed2bd064d57360cc848aa54f057495346578cae196c28455cb992608f451355c98aea377aae3d5b12b75571626184bf098212f4645836718fd4afe13992beab871b3cac255c18da25612adfc7cd0ffd56f602083911d3950ce39a87cf1baa130425e9432a5f70d2c97d845eab7716bc25f84c1081d56e6ad495b78f8a1cdc3f555b5a31656a2ad9c4c1097a1184ad495b18f7a1f22ad7d3c32b5156b63e6879a9b1f130c2608d8eab571f3423055a9897e130407a8410ab4f183c8fa55a5809a0d7a03dc02d00f5568e3968738ab431e7c39b8738ab3f1b4490a4115817e0452acec31d0c221abaaccc06b2b31564eac9827504d63e92acdcf4906fa3d4aaccc53906e5565e1bf8d8cab2b0d1420d9236ab273de41369010ab234b7c12d538b8a3a4e2a2e2c5c90b8a1aba2dec5bf0b7a1aba5ecc1b117b149a605f9268ab1f470c3c08322ab1b18343058508ab1712a490a55838362560aac4c12303860b4409b558785a24a5aac2c60f0c69560e9b080e0a6af1b049ab558187460f92abfc6c70d0955f60928136aaf70e4c74e55799dd609b4781545da8ba400a2f3c5e70185115669182051ac50206307845480ff0204000807eaaef0dbca6d95758a6a1abaab9d1f102ed55c636884dcaadf152c579556d83a608c2ab5c017003e0232ab4c1b12a794b2e96582ae99e710d4679842c80cb01941b8556783620ca29b7c11d26dd04562c392e1022a089a9d3c4c3062e161c9d38226aacb4d8406f529183624a4406c55638b0254f29b7c60308b64dbaab0c581021d543e6d48134a883075408f81232a1d3a76030808c82f715b41d4417982f605e474e525b8f061dfc3b3877124b60a52096c12d1b9a467ca0c944097ab17bc06141158f721d4a087c6c317aa0c92001c1150006043a6a6c1cb0406012c6a681d8aabf06041e9515187064542aaec0f501e64302aa0c6c10d6e3122a8ccb590932294a1c3c02f070d46fe35e91bea9bf1aeca6f483d838620f2954c587255137b60198dec9b7700c46dd42558c2a0952a5cc6572971528632994a08833184c20c54858c365212a0cc5392831103619e840c9ec354647b04d9baa82366c15e82c517c1531e5e194c6a0fb40a4102907c9b372fbc15c8c2087bb0f746cd555b8a9a15446348c6309262a8aaacc20d04123feaaabc209041a3ff2aaad083040a40baaa9d07f040a40aa225c44b084155462b583a8aa9f01846cd554d86ce3732a95c05f2a55552e0cb8486aa93027423f815eaa8f081484655459ef208147c7553b9e4a081478a41f180ae07c2a99cf1b040a3c1a5fdd53b05720b145fd4e939d26083ca995543817e46c2299c53303f149be360926f0b45550658c8b3305762bf240ac81529dd54fe58c883f165d077e2898383009a077a748ce91040a39f2a97c0f323d13a7e8ec8e9e9d2b54bc74082051d2954be107952eaa7b2054940553b98860af45f2553996422c0c15d8b56aa6f06d40d78a48902b2054a8d4e939d26081473f4bcb80ae2f2a71fc2051c7d54d61058f00aa67082c7fe52af99da147c01f92aeaa63082c7fb552f84163ffa3a3c8090e8d3a1e01880790dc60782739d52d1d0e39b41048e729d0f0834743552d8422083c1058ff2aa5714cc0fd4e87840a3a1aa94c5af0b623ab2a93c0f301ea3ab2a92c5b10bc5548e7fa820b1ce93a161028e84aa4316bc2f154c796662cbc22c8b2a97872f0ca6346e78416083c7f741df80621b9c0ef5093809a012c8495213807a484aa8fc14328015476649930f17f1546e36185a2a33b06d436284d7233a49ea55dca85261e2aeaa8cc341067e0e5aa8bc10508614a2e24a928aa5871e9c3f151d3a65a474c96154e7a66212e2a60c15729cd443688694c0aa2b050ca89c48d02e1544624d84d4a0671af422c90330d19543e12e850522f954360cb819f013e45f2a85c56b07b20ea274ece9d1b891dee1898605056e09143fc876d0ef654266e2925b82fe0b8a8aec4ab0d0944ce0a99288a26306cc92d4f4b9ed60ef48ae48359e9644c441a83c5078244caa83d47924654a2e35c923325164dd2a30d4610f0d496e055849d24b54436250910c905720ac9e6550580ae07ba74ece9d0ec9540e2528cf6aa0315d49ba528d89524a32a7fc719100546fe35f91be96ff02dc05a8b7ea9fb190c60154fb89222a42a7cc1b509ad53de40b866aa4b31b1492c5483a9061352a7ac4a70d0953ce8e3842ca9e30e0c7a94bad8d421a645d654ad86fa4fea9eccf81006e3bea8dfc6b31889440e01b94ac8d5b440c1be90f68d571ab435586a5055e069c9ec86ad0d5603f48df54ef8d860c9aa76d445238e10c2a75c53106ed53a61db8fcaa57315d495c54e7883e122aa72c5752371538e7c2826d203953862e1825ca9bf1af435f8c40a9bb09ac7d85091809a012c8484bf58c0618145fa54db8a620dbaa6cca99092630faa6bd14d07063b82a5ac52b2121262e2e194b492c34c3c1228c0492b7146465e495792c2256ca6b845912ad25864b0898aa9af11744ad54d58d7e1b0c6374f619ec2) (q (ReplayFast.packedGroup 6 0xd340ab8029008a08fc86e889f075e0eb4a0590e508ce0f3c86a90e901ea0dfc44bc439282508fe19f835109ee055c0148045069a0ef41e2823f112e1fac3969193128a108c86d90e7127e0eb41bf93dc928b0d3486b83ad28160f3c86690df06fe1ff249fd0db2816434244bc897202d08fe19f835109ee055c0148045069a14841de8405119e40541d783ad2816119c1e7823e919f03d419e8035039609d43f592e327de1cb20abc34d0a42142c2778035077a0f14467815721b2435c496d01521ba16bc31282752715055e00e80ed075e0eb42338157079e04a41ba823f125a439487490d506fe14a421c9410847f40648099017047e0dfc29484390f971f2c3df492d84ea1fac39687330e5e1ef440486e10306437c866862506fe14a43bd48cf8846107c1d790da916309d48f4489fa1ba37a48764897a03637a480a47ff806a222480c90df0ffe433a444c0350fea404c80b804d08724e7407a879f10f31c6437d810d015601e2403c38f21a11ffe0e58739067a03d402682230e5a028c36d47f58a1a00d439c820f0e6a32f438b86f90156360403e47cb8f320d723bdd42b0bc91dbe0cf8191011204d23afc6112b0d139690480dc88ab176433a4319893251d2143c1af0926476c97e846c8447083ca43400d9a1a11547158d9d0122358c1118037050e1cd438180ad01aa1cbc3708519001a348c0d08193063a0c7c18c82410b3a14ac2aa861f05b204da143cd631c56115488142239a1a088c71281691a7d088e0b08d0d001a0c6418d830d0d0638bc71585150cc61dbc0298d63006e1d7c0f087331012108ca908e12801b00346d681a1032609ec09b400d9a1a34fc0798d630076098c3b78053196e348c18e831906120c1c3bd804119aa080c0ec872d231e46147158d9d012247649d08d4d044613940068287265d1dee7158d9d1ac6098c68691bd0e5a46148c783070612090c3b78053196e348c18e8319012247649d0822308aa14ac00682b1050e0a0ca828def0a4250fa3b7ce2b078634323afc2751a7d1d5e26492e48e634b7c13046eb8d6a4862315c4351bd210c22dac50f0f9a1f2c3ff881b0ab2138c95f417d8b5e03d49d240e3845207ea06ec0dd02fa038a274c6b9028a1264a00430f816e4de2172c0b7261635da16ec4d525fa11ba164d28502860b92163c6b52a010a3e1c493f6849f184431d41e98a26076a0f3d593219209a47e640f7a33e45da006c03703b21cd4396918f039a381c16f800d01ee092414781e70dca233c1e294bd0d7222c207bca4716120f1457d81ad105a1ae4681400d806e076439685650a3207342d8800d0a561ca2006c03703b20f1439687350e061d5c006862b051e080407b88cf0cce4dec38d922f116103de44f80ad1112199c9bd81b10efe20b2029c319063a0c3c6918cb5039a35543bd8263060e0c246ca8cfb1bba4fe401b8565237a476439687350446463c3ab821b00a6378c0f480f71a5a03cc315828f03ce0794372820190f222c446781670646199ca5f40f78aca46f4396918f04361cc440387330ede1cd4381875723b208841118519006e080407b41e980a6378c6aa8cfb0ef6098c6ee91bd0e5a14646ca8565006e4fe469181cd06360c746d193ab0ebe373c19e85af1a9a07a207bc56505ba0b7c2d88287049e003400480f70dd60b2427481ad058d13a605681b114fd014e6ca8ddd0aca33ec9fc8d550ef6098c8de872d231e086c39888070e661dbc3ab8d2323b208841118519006e0c240e68cb5061e0c7418c827f0502368c6968db705ba0b7c0798201050e093c27485b50db6014c164816719610b260c587870fea0b245f592810af10b2635c86b305911dee3bd8d2d1aaa348c412c20525551dee6aa831b063a368c9ef93ab1b9e20a4696475f86360c749d58dcf01ea34b237ac52b0aad1ba61eb83ac88c3073c04886da852707345e542799ad2345401b829308c2337426384cb0dd2376c13c8e0b075213c49d742798a263454049846119ba1ba46ed8037039645d437a875f1c6e09e413a93988ebf1cd4a288df70672351c13c86e500ae0142374cd15078638d2230c4610992132c025804d28b5118668a84611c160ef471a4461806e131c26583a928960eac27c8e1b011e006c8ea833d08c237dc3cf8e290b7710e49ce44618396003c13c8d4685c3147469c952084f303d40798278852708140288e370526351c13a938b0c4a38a2149c5b10b5e09e66d894251c3508fe7ba901f2336405a0c1c5af0829055e0ab810682f3463c10c41498a26083c39c92db282d051e68d917482330adc12286050c8a1acc2ec925b2a1205e43af8825106220b413c8277279a19bc336803b0396143424681190eea4d7c17182e1030205fc0c18147029215946e2877b0ed21db42cf8527047e15441078205021a1c4438987cb0936118414987290db616ec21c86e885270a4c44b8303127d0a4e67b892d07e6251211fc03b22ea1cd40c4c717021904662ec86450d66091415b9509106219b4337848d0c0a2094286875f04f24f3413b803b24b605e4416870704c60a1430f876705263714102852b030a045c0c481190ef6167ca7f823f19ee0b6490d54ff893e117408694ff0aad08fe5aa8b21038204d411f806f01c226f20bcc2b7048a05e2a84c7630ee25422af2c60f089d578e2f885e90a11) (ReplayFast.packedGroup 6 0x494430d919f0d5e11c40bd444d8a56012c10583fda40e155a1eec157001e01bc1aa8396801f0f0c0ab83c5218a0ef485f83dd09b6113485e80eb07fa0f3c007893f1d4d003e1ee80eb001e188e00d80130119113626d83d701d60ff21eec15707860ef485f800f0136027400d80531b4e0f1486281a70c4642f41eb83dd00f60dcc22684f9075211dc35784d90b4e0fea311c15707861b9483786231d4e430c1e290c506aa1fcc31290c9084a430421c86de8fe7082c016850d22f11b960ab83c30c463a9c1de90bf03c6201c85e90112b42568ca10918f119d188e0ab83c3077a42fc007809d00a6369c00980e924e101ee1eb8da8801f055c1e1807b20de003c753820b009600b4850852b0a1a36846d290c307161b945e585570ab216842cf862d0c4601f4379918f230a4e848bd930f0ece1fcc45b864919452f2e0ab83c3001e3a9c861838b00f641bc105804b005a481a372c1570786003c75390c300f641bc1de90bf0dca1b7c1eb894587fa08f41fd46e5878a0f0c0ab90c52186003c75383bd217e01ec83786df07ae12941d546df8786055c1c5820b005a42f49ce879f0df64f82007c15707860f1486283bd217e03a400783ab094a0ff2007c3c302ae0ef485f83c5218a01ec83790a1012214ac0e683cf07ae42f402b86df067211c46f485011f4a00d44a287c90dca1e7c00780ed0842109421b90c321920dfc3128462928b0ce48c986db06ca03b421b84208dbf055c1e1807b20de0ef485f83d7217a015c1e790a10122073419c8fa5006a557436f87990dcb1ff41bf90c280f7055c1e183bd217e201c85e81e3078a431444480531b4e251427c920d19660eb426c85a7079e0f6c20180d501d603a40d391731d4e0e0c02694210dca1e7c3a486fb113e01ec0fb8211053e42ca4a2c15707860ef485f8807217a14a419c81e30a1a014c6d383c5218a25143a4918f0e5a1b947539295043e08a480890a1220646f48d2820d04c6079c2d490b30d0604c49079235024617f42788cb3034d1b963ce8529067214341e283c302ae43141de90bf005a0134a10939d079e04541d590a108e2073c04891a52182102c372494583c60f0c0ab889f252a3a9c467815707860ef485f8807217a24fea10879f0e6e1ce4808492d9b9a1082467c3bd0786055c08a88ce913f055c1e1889e919f381c850489fa142225e10f8e06911315b423b83ae900f0f5cacc47ffab561e6a2b8c09b07b60eaa1a9c47702f5055e3ff8157078a14347d7842908463ecc7d68fab06fe002e21c8529067218942d78353001600241b1879b23261e6440487fb0e5615c42ed47ff82ae1fd61de87f5071e3e9a3facfa91f4e08fea0583d72312004400993c706e5055e1e283bd02ae004c11f87f5080a1ffc1bc8395071e3aa444490ce8fff0f141de8157002608fc3fa803523121484403940b1796433c8098d8d0ffd201e01a892d21b11ffe31285af27151fd63fa9189127e108c866940b21ad1fd63fa8423100d1fd61c790cc847f08fc44b43538b5e14a428a84390c4a104c3df87bd0dc22064a16423f8fea08fc21181cb04ea1fac1a9872d0e66202419c852906fe1ffc86f48978fea145411f84230672405c80c80f50b5e10e420990032316073c2b2852909d90d4e3fa823f0846072c13a87eb0e5a1ccc39788090dc2145419c85290ffe0d4c86f47ff8a2a16bc9f295208feb08fc211842902ae43a487288791d6a0e543e5c01b002646b211fc15700260f143e590ed0a42109c8c4823f21ce32c487047cb878a145480d82750fd614a4399872f10121b84873837f06a718943bd4157877a0f140ab84f90fea1ffc211842721b643b4873835321a201341c0901b0a2a1f2a3ffc15709f20ef444b90d70ffe43341a9c38f113e0d4a3ffc89721be1fd41c083550ffd225e3fa8897128a01341e290e7203210a446790e8928b225c8678157078a0ef444b8cb51052251265ac4f109f22f2c1c7918900220dcc1eb90d8912f1fd40ab84f109f20ef41e2889719624624008887917960dcc1eb90db0852437243cc0f5067a00d4026838110f132c607a833d006a0de41c78bcb009a21e621c887909d6138c1b1879f0e321bec007810d014201e25e5d0d10852435244bc7f501ea055c01a83bd0b5e22c44a2889690f303d401a804d0872104c43c87c4912f404c80181cf0122225a4a2c4f109f20e3c8c49015113f00441eb8372912f0cf40268439001e1f1420947f5878a055c278823f084610a42af83bd275e3ab47558eb51d5e0cf407a80f90a2a16bc1a98e991d52073c21c85291b0508fe9d78eb082af0f140ab823f275e1fd475884231d591fd611f87f50846437c1de90d7075a0f5c866838111111fd61e283bd047e436c87083ad084e227c1eb851521ce43441c0804d20361f2e13a87eb1d0e1cd405586e98e2e000a11fc157077a0f1407a823f21b60ebc1d693af08ce0f3c1eb8eb121a2439c1a8c04d0702225a11fc0f502ae0ef421486e906f208fc9d7838f1d6a3abc7558ea90b5e0eb42948439079e1f2c209423f88521fd41de823f06a11fd637483790fe91ba62148157231203e411f83bd06a220a486e86e921a90d4680a86e9202508fe07a83bd009a0d444679015047e40621a8c04d21ba43a411fc3af075a10e41c08467079e504a0abc33f077a0f1427b852106a2))))) (q (q (q (ReplayFast.packedGroup 6 0x251c2a6894a92a71ad40378db11266160426183451b6e569c4a9893705a2240c18a86090d2536c62cc8db092a71ad41a295a7126e130403783430b02254c4a084c5196247e431d85752b3a17fc9a689031016203c18a937b0d26371648e8643254e24ea4a9c0b70366038438587e724a6254c996848d1276368c4454db786860d1434a86990da21b1c6d8894112a224cc0d980b701c21c2c3f3925312a61234241893a9b630d041a180d107c936b62c683e49b47054c988473d81a21cf26d0c2d125a936762ba926e9b2b3c2c8274d8382960b726c0d03d21fa09bc7e64d69802a004c0b9815e9ac752345254d558a6a186c6bc4d4d859a489a6a3c159013d34fe525871d161934e65868119166934b60d784932455346e29a860f1af1055eac981569a2b52344cb4d0d8a3e4f6a67dcfe71f0209ac7d64cdd8c224d9266ac4f127d532de09485b4996b026c2b74cb18d4a1a6431d4bcb8a261444286903a971f189c82f49b18d2e114a49fc31f019202740d348cf8c220aba45bc4710971227e312908c8fe712e423884308e87189481746e593660aec4d840ef81de51ba36fc51f27c516d63078452850f0514143444b835e124c26a440b857a2e3a155c1b3293d081e091946283ff492400141e78c36526a0abc1e7207903de32e82ee801f091498f9351261d001600783790786055c1de90bf01ee3a9c1c990c3217a14a410390c108720aac002836306ba00241e783a908ce07fc3e2841083ff003c1bc8157078603dc7538393217a14a48618207218210e4002835d0b6a1d2c467400582ae0f0c2da906f081600140298da7077a42fc0ff809b034e03dc7538f4d0f3e1d2c22545b5881600141e1815700a6369c1de90bf03fe026c0d3800f01ee3a9c1c990bd2186081c860843906f216d20ffc2ab0816055c1e1800f01ee3a9c1c990bd2186081c86084390a5200141bc80531b4e0ef485f83ad079e0f6c1ae81a723261fec36f81ff20dd1b7e007837902ae0f0c07b8ea7072642f429490c3040e430421c83bd217e0aac1d683cf06ba1e7c3a5840b000a014c6d383db034e3d34225c89f024607da155c1570786003c1bc80f71d4e430c1c990bd040e430421c852909f242842258467055641bc94a821f1c0e1d243ce87c306c6002420842ab877a0f0c0ab90bf08960e9c1d0800f06f203dc75390c3072642f41e290c501d21294155444b877a0f0c0ab90bf09f2014c00280f71d4e369c205800f072642f48618207218210e41bc8571034e112c83785b58f2e46440ff444b8246483a0ffc3c302ae03dc753800f072642f429490c30a1a0de40ff812f2165102e0ab83c3001e0de407b8ea7218614341c990bd040e430421c8529078a43141de90bf08f2027465983ab09f242841e783e907d60d743cf91930e961fec703821f252a41bc0ff90b306560902103c3c302ae003c07b8ea7072642f429490c3000a0de40298da7078a43141de90bf08e215c407f842521921894103809d19660eac28083cf084210dc1ae879b0f9a118a103c15707860ef485f83c5218a369c029800508e215c407f84252192428400780f71d4e0e4c85e85290672069c092812f08423e9485985a91946206495f40f7800a003c1e1815700a6369c1e290c5077a42fc03780f7218211c42b880ff072e0f5c1d583a9013a140422581a681ef055c037800f01ee0e5a0e7c04d067a464c36d840b273903de0ab83c3067a1014016800f06f20ef485f83d7214203dc0e7809120de082c02585b5040e1b6a2dac6f300f903de07b9238889b50d49ce4207aaba3e92035c47902bd00161e18157000a081c837806b00be0e5c00742078786055c07583c5218a136c0078379077a42fc10390bd07260f5c7538401005a14342ce844c840f078c002801b0786055c07583c5218a136c0c8800f06f20ef485f852f2186143410391930ff607fc859833305560f641f483dd84620902155c4010756167423882ab2181081e3cb945508720f3c71090c0800b055c1e1800f040e3a9c1c990bd000a41bc02b85290a1a430c1bc85b5079e0d848c987fb03fe0f722dac15707860014837800f040e3a9c1c990bd218603ac1e290c509b60de40298da7077a42fc200859d0b4a169c15590c108e217141d580231f4a10942108131219210dc8598625041216d423142ab8a1a10e43cb91930ff64fec1029010800b055c1e180eb001e014c6d383c5218a0ef485f8005055607ec1f485a709f2483423b83a8800b055c1e182071d4e003c1c990bd0a52143486180eb078a431426d8379113e1d243a187170f3a1b8400283cf080216742a9862d07bb04c485940058a520d84002835d001210e48608fa5084a4324098811104e642ca155c2ab03ed081e0ab83c3077a42fc07583c5218a136c1ee840107ae42f402683d9079e00b40c8800f06f21b7ca2a879f0df61b940758379040e42cc1998240840f081c03e46e583c608c236fc15707860ef485f80eb078a431426d83dd08020f5c85e804d079e003c1bc906f0dbe07dc0fe889f0a4a1d243ce83608dbf055c1e180eb078a431426d83dd080241bc36f82ab831e07ec120853706660aaa36fc15707860ef485f83d7217a0f3c44f87490f3a50821eec02d00de003c1bc83c302ae014c6d383c5218a0ef485f859d0b4a0fa42d3850d07ba42f4226906f2472) (ReplayFast.packedGroup 6 0x19ba02cc343068a4a9c256830c804f098c90f850509ea1a0c2fe802711d9008600c82630a0a009c1a1834500b2008412e825f254e024c4bd888f12e233744bf921f1b4217440e192c912e9024e1a080930176087417983b71e6a09bc77a42f386820d0c7e7826f21fd087619f834121e209bc7e140bb867e0d041a19031207e0edc7844093867e0d0c1a28439012602ec49d903481770cfc1a1834504de3be47e383b71fb1024e19f8343068a442479c83b721e9008600c802100b200644bd923512120c54447848d067e487c09c85d10d0625fc0498975094a070c4b88137097e190c0a2811701760c4c46e80e910d206ac05a80ab0de102ee0d686b905664c2485983c32219024e90f8263099a1a0c4bf85d1111e12341a1834509724a9c6dc830d047625da02cc01904c6123428284f502ea12cc25684b7243e17f42e88059004225fc4ba89710d6e368432189090cde20c43b8931f12420bcc1f882b31cb101662828027282900861a083450042016413790b5087242da02cc341068a405c21c901280430d041a28fab08723e9a00cd21f0a0a009c27a85d10d0624dc2fe893304ba097c16888fd068a0d0c95388f30c860b6c21588ef109a123419a834111ee10e421d8409128200647848f7b207e401c01c8093078615a48d386730e2204e43af8839231e1b6c03781e300b202ec10e4019885623bc21c802100320d0428f885b1dea488409c8da106f206fc046485b9b4206fc0db885b015621f24a0c33f06820d0c7a19031215a44947e1803702224c1c8f748f791fa0d141a192a711e6190c16d848d067e23dc89690af1e8e40d48f782f1231e36841f8872d035246f496048f786860d1447b92af12773c341db904891ef10ac477845711ee136c6d0493784fe24ce19f8345126e24ec21c893320223cac7d280372aba469c38887150f7a1ccc67c8412926724ec1a189331e060edc80a493b867e0d041a190cb217a0edc7964937867e0d041a290c1202e4334499c37b255d06760ce86ae85531844154492f867e0d0c3ead33f0faa44bc1de8f4892074d8c2fe48ed85a209723eac3b50fa923662ba913c91171adc8e247d587863d723d9c20f04163fea3d5c4310d0610b22d1c51f22e90fc62d189511c361eac2d18951068237744a087b3126e24bc44581af093a13443f087b1062623643ea893b248224cc063834307ca0c2447683f1128e1b042bd8771062e141401382db1afe097c6db931f129648d448147d58b461f544a8492f8b460c2c4a8491d891e52923d9c7ab125e0fac2d189510f6624ec3eac4ab1bd11ece6ee89331282168c4a8831311b2123c1cd9241294a1ecc3d8891d0faa1f8443182fd1115218e408868708951eae18982410b46254418988d910c602d4709848d1bba25040d987ab12660fa4497893709a21f9c38584b7111602ac06f47ab9c2612342d18951062623643d5893b294a386e17d891c8f57168c3d54ddd9c26168c25889509b8b02d46d1c1b301bd168e6d18e210b45368e70d89411bba222c24684911b45168e2d18ddd11160c4c46c8e13095a24ec2ba89471b8a218c1f88933264a38aa6e2ce1b12821adc6e281b3262a13522d1c5a3128e38a4715ce1b1282126c35b94a909aa24dc0d9892f07ee218a714ce1b1282126c35b8dc5067e0d143f18817297619aa712c1b3266a13522d1ce1b1282384c246831311b2160c35b8dc50b46203440b866b1c43174490f4e1b9bba222c2598e129b8b0d0c1a286451b8937766ee8e211c4a386c1f889469c4b25040d786b709420c4c46c8343068a24cc26a87e10fc61ec48e1881724824b8449d92a7123a4b3c1de93749c4337744a081af0d6e12840b08663067e0d0c1a28863106a135425c87e3254e470c6e7891c9c3737744a081af0d6e12840b086630626236419f834106860d14968857523b6218c3f183eb102e24bc9ba891d254e12e48a9837d2281377670d894707da24cc19f834307f2218c05588351bba0e6c252893a9c370c4c46c92d110c6386c1f789329c370c4c46c92d110c615d4250833f06860d145e8893b254e247416388390f724aa41fa892f06fa0dfc89e4313846a0c4a709c33f068620d2149c5630525382e15081fc9bef06cc9374def841e54d2189c233062537a61a183452861378e94192ef1021377619f834106863d447a283f3125e0dec7ae4ddb8daa2e7a6e7c0ab259d36de1a08dda8f5712ac4a840bd8f4a1eac3d887e7017a0f4a189c2370625368e6d1893a926f0d1422e84571296569c49b495386820d14459c12508a10c4e18988b28857183ca5b43139b6224cc43183130856254c4a389510d6a0cfc1a185751d8a3b5c9a683b710261c3406e49538626218c19f834112a510ae6d88343068a10ac49d86530906129c200442b8626218c19f83410856254e03a8397125d20f6365883c8857251c6d88933016e10aa189c94710c636c449980b700de0c4c4a88953127610ae2158941096a222c0d5839b01c249b4941442b8366038438587e724a612342a6894b0bde10aa4a9c343068a5284329888b0906123425389410d2702ac6544313928e36c4499858109860d041a183450d6a36dc49d92a7123a0c4c3228dcf12a61a4c4a58ddb8bfe180c98c89369b9f1ad46e74db7928e36c449986b50b02190c6db89531b9f203c2ba85a29b6f)) (q (ReplayFast.packedGroup 6 0x569c469930f11b50d161a288e312760b544a088a2919f233c4a3830711a1251e3ba894b11ad233e4678781102e238c47382f911aa228c163854d093623949b188e0919f1dd446b8ea311c50d164718947119e0d14183887a868b251c47385d10eea235c1a288df1076255a1a2c77511ae238c4a388e70ba21b0c43488d50c8a12841a2483b90761e2441948cf91ce17443ba88d70a0e075427b81d311a217f44a888e10da24d8c43d81ad12a61dfc3c08771102e255c46f8869094a235426e935f048a063c46788d292af126404949518eea235c47388d10ba206d44a8887b05f2235432289530f02205c24d91f692a71dd446b81d503a620b415882b3244e234a4a8c77511ae4a74473494b857e228a4a3c8e3114617bc4a0c54d11c924de24e92b692671b5c854477583aa074c3ba8d4d11a51dd649b877505e22354122830504760c0c47388e310f6191435a935f0ee220c4499866e926f0bfc46847758eea0c0c43d47758eea0c144734775926e0bc446a86450ba2074c3af88d305ae1b4c17888d5028618dc30788db1276234412282e311461dd4449c2b5112524ee0ea8282926f17440ea88e50bb2234416982829267123424f8cf711c121a60ae8868925f164c11849218d7e560a48cc0d1046124463688d852b3d243609281c105ae04da33ac1bd24d519ce33a86870ce51c8e3919358921327044dc8459137923be2f7869f018523b66368aa1093231823b7c52b0a2608142ac453b919215d4466448b84ea1fac01d9198834b183429d414b807a03d48f3834a818f006406380cf019606940cf819909961b3c2c6848b0296141c2e285bd25be041c014819f0ede47cc47984308297006424583ed0b1a1b3c06882d1019e07dc16b82d50562031c0d2819f0322066405784cb11da0fa41ef83db11de47ccab5808d11e600540bb848d095a12dc21084310ba218c42f886af0a76142431f865d029620fc5d08c1917c2306c0078c0091ef2edc41f8ba091df067c47791f311e7010404648ef80321b3c16881f705ae0b5415881a50322066405788ef2ad6023400a8177091a12b425b84210862174431885f10a761abc284863f0cba052c41f88f30d6e19bc41c87e9099e135422b81b3140123ce4798c36829723dc18888fd193e30545eb8a3b17fa052c0d88245259a325a47ec6b91a060c9247bcc3117522f94602800f187123ce22b87d491df067c8f948ed833e23b2245c19f091623b61ef808090b71b14ac1448b90b60fa41f6848b019e031c94c808d002a010417d88dd897233ca45ec49f107d216e1f4848b0b1a1b3c06780c7034a067c0c884cb10b61abc318860b026a023400a804128bd216e34f8bd510b522861058ff8911f0b5c186487daa523ad42dc8ede8917006443e848b0d3e196c16880d10b1a1b3c06781f70c6a223caf148938ece5322447c3df0a75122e1ed887d0b1a1b3c0d281990996122424586af0c62108c00c85230ade5632440c1af035a06ac502487d87b60664434885b0ca612ac244486983aa197c1774863835a06ac430485b85ae0b54186484d835e127405594828ffb146c1a5476386fa3cd2391d17f0f151a3635b84d28887110c0bf92648ad3013403c4505a2c23d8c89a83bd1e9d13d6a44807c8857144421f85292485102634583d287f30ac434643f78a1e46cc3fe43f19ee63e741358fa286af06cc5ca43459a0620ca1a1c7b90efa0e6caaf8af4868353dc3f14019803224ba19fc493035e1adc4f240198032384a19ac2d119b90c4e0cb8136860347f421c80fb0b7256c420942f3907219ba02cc6b92b05006602c8018843b0d5c9544059867e0d041a282f300b208741de83011e8d0bce1a0834505e610241db8f6508723d5a180c4391e85087619f834106860d1410e405987860ed402c42f3867e0d041a29137087244a202cc34106860d147a884391eb500664a9848d0a0a13d4215897f003225ec359805912ea255c179888f095a487c4b885d10bfa190c18083f1117a06d416295da85e725d44bf86b3091a0d0c1a281af05e64a9c49081430c8a44c443483f7237215d44bb42f392ea1234189405992fe1acc246833f068a12cc252888f12e2190c0a2805910d206ac05594bb261101664bf83f912ee2f441f78962803310ac4bf848d003225d425984a5111e25c4179814512c60e6c5e8920312ee1f6c1fc872302e221a200cc01908560cfc1a28569066a0fc4121833f068a23bc02c94bb12e225fc72c9235056624222b4c33f068a15a419a88ee8ad3090c91a8909048a0bc4490442b867e0d14341843086270c4c4b8440986820d0c1a291570872451a19ac5f508610c4e35e833f068a10c44bf86430ba219bc41c87e908950bce6d883ef07da237443492d112ed08768968439224902ee0558d7a804f0e6c90140218fd21df4431401992a60064131850509ea008430f921f0d0617f2010c02105620064131850509ea487c34185fd004e48d405d832b07e201644b88985121a4c3c3b1877f22d651ec4c084b3112502ee00c8021243e174434182630a0a13d42fe8027246a0ac416b83f1043a0bcc4bf80bb261d0bce2468e59012620dc41d87670f124c3ca3d89750966223a10ec48d123239640498911107612cc3c4947b110102ee24687650ec6205c3bf916b0126263c25988a1035a0c8a049c6430d72) (q (ReplayFast.packedGroup 6 0x4a74487485b844205bc10f81d310ba38ac4808241057e23a44b8830705ea23fc42d890500ea39b2715c1d303aa08847f882ff11d2099c7b84e1391d20c24183891710fe384c11e85751225384e055885c972b26140e981d50552088478c8b951c2623a418380ab10fd384e11081d303aa41b47f98d4d84d23e325cac1d31e3242045ca885c930b088427b81d3002e261478c9081078641dc8c483951ce52e560e984f7004a140c00b83bd078641e41d68d4d20ed26164c282b50572386c4c4c85905fe21824c2c221003e074c00b80d513122e547098fff130a02341ca8e2187863fd2709c20d13112e5611081d3041a3c024c4c0d50442007c0e980171e3242044c2808d072a0d124c2c1d31ce50d161e1907684430d1417a816f03ca0d14110897186122612110c97104420d140b781e5047a0c1c47fc96507e621fc47f885d254a243a4b8c34502de07944b882d512ca244c2a6891492e305bc10f834505fe386c120422184420d140b781e512ca238e482854f122508861a2816f03ca074c42d8e7312e2384c1588221047a259416a89051202238c42e485b803e005c11e808c868b216c710832b131205bc10f8241068a13dc012850303a6005c1f98e9507da46241d682051e15262642d8e2b024607144b9c0e90269216e710832b10b625cc11e894303a638ac3af854d129125ce710832b10b624f40e981d51c56079c49a816f10c202d40d9875f12921af422c84d704162e5242dce2102de25cc0e981d51c56079c158875f041638dc05a885b1242262271bc86d10e2219c22c919c9c6b4654186496782de0f141de883f25c2259a4b9c23d03a6075471581e702461d7c0df897924ea25564b9895d12b211644aa4979a33a261c2a6898892e725cc22e845712f125ce4c4845b12e538ae710832b056205bc0f289011c5608f44898ea30f0e1e143f4880f1c5e243c0da816f0b06546c8ed854f120a022c1e288e09c5f0fd42a789049c573884195816f03ca240447482d9056221740d883230f0e1c34715830b122e493c9b1890e9c57240442e887f02de02ac8e84e2182de07944b188e91c36217471582bf12020c0c11d830510fe38844894e2b92c605bc0f28e1b10ba074ca96805910fe08140558f049c5308147bb405982de217405a83030616240402c89169c434b4448b4e1b83a603a47394e1383a61b9e3738e851cdd37be1029066833b081478c419b833606724c5c4f31315222e0d7888a9bd306c41934de38d72559a010c4930041009e24a80269bbb194c8ae4bd9816e2f622d1c03f0b45376e36294f88bcf182c2f34db98d8a550211fc38f047d36de00c821f02de48da4c5c4fb131535f61078d7c9b6313049894d85870652426bfc49b1b71077e10781de9a9b0fac8c44d03a18e00147954cf983621c1c385874d0f0a20bc344832691c7238c48a4cdd87d2462260ac21f048130062c28d9297fb048c1574be184d64e3257ac7870645279631f86430c8a475a485c6b92ace20cc429483b922e242c41d887e921721fc47f895710d2242a4c7c153095a4a224c2c965122d215e0ea81d3064a49ec1588857118926063c387b925c125fe0ea81d31a990d1600f80170689215e15c9227121d05be0b7823510ad25ee0128503075a123c24e849b13062264a50899292ef556483e4975a44e22aa4b8c1d3065639ca4b2c2cb12c707540e9922692a70494040494b8bde18e243dcf8504ce407242bc87b02de215c4a5840092a310f4433494b846e05ba4a3c493256d2506185898c9277050c898491f816e560a481d081040a40b2473c0b7124123960d894ee90f705bc11b887a91c701d449048e183a6237e6f78e3f1c7921ee119823510f5236e28384f7120521ee42b81d310f612cc85486990462235e0cc928891ab1e1c3be88d11306234e94686952b152346322849507364a6a43dc503004a0eb4468886f12d2250c44c80b7036202ac06f93770e0e1a2435c87b113260f4c43d839b130523462818025075a228c43d830f10ca21cc42988610b0215d45ee430f861e223444e88870aea233e0d89562861f02ac0d588cf0b0202dc18786eb129d233e4b687591261228e46882fb11a6228c05581ab119e25b44b284e91261234e432887310d62f4442948d191a22194435885310c2217c24b88632a0e4a02468c8a3015606ac46789651262247c24b86c32a3d233e2c080b7061e037c49c92e90e0d228e4468891110e160405b839b03625184940487b8d96129c32988350906109c342485781a21664ab6481d8d2e48523bac39b1bc50d161f9808c82df0d1411e88cf0eea235c451887b10ae02ac40e88e70d7205bc17a951f11a905be473887b0eea05ba40ec77511ae228c43d81ad05f60c2446a88d1103a251cac748cf914621ec24e84a111c220f447348a3868a233c47088a3091a376a467c8a30616126c47348a385f223541a2830b060e239c46888a3047a215a451c9470c8a1dd446b81b112a61e0440b920111ca4d8c4674345868a228c185887a919f20fc47048a3868a0c241a2877511ae06b447186c311a2251c19387870fd220f447091db068a20f424e88e0868b1dd447388cf10f60d140b7c8d102de237c434830c82df1dd446b81ad12a61e0440b87870efa1c843c18767128e074c0a284990c86255c900816f08da239413684050ebe) (ReplayFast.packedGroup 6 0x4aec75148e18936476a44ec5e302ed226e06f868925ce1c1a44ad27323e5103620693f09123033c0144883828a4994a3c947a90e305140d782dc90af06cc90e4613889e3734309825c8003000400481108e0b1c141b0484b81ea1052421c06d005120ee175830c868712542c0834290571ad42ba932a8ed3190c24887f10fc21a322aec4a509ba063c998455b8936367226fc55d09be156a3b2c02f00f914c629895748cd70b04415882c80330064af145c18032170232bc0190cad056e00c815a8bc7006497945d3803256322e4c0192a19165600c8594810700640414585803247fa2a1c0192451142600c91c082570064095433f803245f2014c01900510b7e00c850884974aec3394249892a16042ba86b50c860d0c41c866a844355e478a41c98b9211cc210405980764e4200fc1d503a6088412582b10656007c14280590ba20a0416c8631049217bc19f8f991f163bb47c4848b048a0b7c0e488fb078a23f219fc5d102c20c344348543129e24e424c833f0ba624f49aa89112b4e24d2124c249091617bc0b082810ba20ac418688690a86253c49c84990ba623ac9aa8585126a1094ad345d393ca05bc3b28769102e1d448fb866f24d2250c35b893107da24f22c2c1d31e423ff4487909c8a8717440128503035a0c8c3c187810ece205c9aa858512ae150c4be4585804a140c4b7854392a6569c213842524aa20d2245c2810ba20ac4245854305f2236c48d892b124a39644c789228a870c34443889d10d2224472c8643112a23f4246959e89170bec1858882849307242f782db05021744158830d11b623a412288fb11ea191447e848d092244cc47841c9850207540e988eb048a238a02cc01f050a092c195887105b2098c158822102de07540e481d300b209247cc8f711f163bb47c485650a2a46f447085b107861cb43998f8f231e1ef440493a10bc60f1432286b31f2e108c2458f928493092c195801f050a0b6417a830904c60ac411081d30492150c4a489951252215c3c1877f0e7e1dc49af85b1108603cc41d45438492007c142824b06560b6413182b1044207540e988e301e6150c9da87ea8a8703cc2d8816f0392074c7f78f011ffe00d412881690aca145408882df1ffa1c4438b87bd103e0f0c2f18ff50d66108c7fc848b867a4e5c39485851b61092600f828504960cac16c82f5060e0c24131822103a6226c4258883113a23a400185d304921c442458fef1ffe150c651405983a60162438c22103a6187c438805980b23e6a438c1d311d2210c7808fff1ee200d428a83c510e205f41e18ffd1ff2108c7fa484397c20aa442148e983aa074c471cf17000a41ca470c1d317c2210e01b8eec90773fec109884306b50aa601d8be080b321c40ea81d3200241d4792952f213d007e1258221003e0b4416a88e900b221c415440599226007c12582d505a20cac11081d30ba2238c78085ef107606dc470813500de0162471c01f041e17bc02cc01f0496174419582d112020b54158822102de245c35c83250efe1d3493489071076016411e83eb11c520ee480830d05b620ea489c01f04960b5416888e9044207540e98fff10a32144839490f83aa09a400248e183a6367c2148e2090e307540e98871200209a483a487183aa074c13a93b6855307540e994811ee1007e00f891510e20aa411081d303aa3c5c7808965066221fe1348eec90e3007c11081d303aa24547ff907312ca0cc4428c2691f310aa600f8915055205bc110824b05620cac4a488570efe1d34934896b03a607540f38851047a21c41f7897890e30fbc1f589548553092c158801f0656252442b87830e7e08840e9821305523fea42bcea3064626440d8823d10e10aa6125832b12920ac4110816f043e1e1c3bf87b90e9a49a41c5896b12ba0fac1f3890f0481007e125832b0442007c16c82630502215c709887e803f0aa400f487f83aa074c7808f171dda42e4792485783aa074c7ff90731f3242e484f401f84960cac0b7821f0482074c0ea81e70442007c7808fff0aa2215c1f983ed10fd215e0e982b110ae24d449e84591ff5215e47086bf10ae1e1c3f487b9121e25644aa82aa921f0fa44b348e19c6e218200fc22103aa007c0e9801711c221448398e950aa202341ca8f99120a422a470c22103aa007c0e980171e2e23842a8808d072a3bb4a99890584d24aba428c24b065605bc158822110a20ef408a893110ca083c67c878a90ff088427b80250a06074c00b83ad2312216e1de83c3210d2146125832b02de087c120822109ee074c00b83e92ad646241e1820f1d110aa609180e9037e04d2125c2a90442074c1258ff310fe214442d82c5120a0bfc4b188e8920b07540e992271201216e198896512292146154822103a6092c7f9887f0586258c48a424b855208840ea81d31c36216c43f906d1a9a08840e982a91c36216c43f90810a32419c2b28f1903aa41b40b7821f237a1cb48c793a104962144482824105fe153447c490583a613dc0128503002e0ef41e1907920ee33741d6485182de0724198887110a20bfc3948c01129121fe15a82bd05720cc417f894890b7258c154891510b608ec2a6891290b705bc42e80b50552245448082c5041e2482154c1d503a60aa44c28b9510fe083442d48ff85fe090243fc23d0472244c48082bf11d225c4183887f1c5e)))) (q (q (ReplayFast.packedGroup 6 0x343219bc0310096080c03e41d1876209e42028425098d05966758269048607441d8827910b2109402881651ac216e44578877198a2194025838b0eca1bec3ca83370852356243bcd5d076209e42128d61067a1d6c26484cb28d21d746ac8379007a14441a5878d0e5221dc6b748af86fe22ba46ac7972b5a47f2469d23b03f9218e136923e805f00bc03e8ccf10c5232ea39946e915f10e43cb93c3272d22b6177830c91571d6ca1448a7847a23ca451ccc10992132c6eb8dc907161d746654899892229420ffc03d03fd1e5e21c8796911b00dc9c544c7898e132442c87f710c234f2443c51d04d65492441c45d08b2317a436c5af0b6221b46b048778aca3542439c4c9098e36cc3fb8e1e90df1ba439a486da84a354a435c9ab134612444d248698a96153c52b4867a30237ca432c1e3286e082c662466b836a1164301866a90c7012c273416582ca36ba430ce2304ea358242cc4bb1a9634841358d28897712ec6da82691ae90ec626584c707620ea442c485d8b5e16c46e994251b4d216642c8d190776383a42cc3c50772341a1d8c4f1076221646f083c519fd21661df83c11a311e9615682af0596097a237c14507360f243d287b10fa60f4c345846e8e4f051425f80b70e4e009a42ac609292d1c86a71827529b91a1e77e82751e25184e04595d08be7126c41f45eb8be617ac16f44f7a8323732094c61302521142148c7c1254d028600f80a082831ae4a8f40a190aa028445382f5115a0c1c43b8309119a0bfc45788330f0e1c840a040a185220284158801f04762404159885c8143007c14880a109ee08ec480830b119a0a4c42c44f7803e0a4427b823b1202215443b81b106461e1c3bf87710d0e22b443482fb117e244c46646878e4206c40b780b5003e21dc131831703aa074c16d8143061a1a1c45581e7117613040c58117055e544c9114687828605bc05a824505c602ac343937690bf1ad42ba937c90bb07540e989748a774f3c39c44f7852208ec00f826302de141c27b8855115e14ec2fe88cb06161afc43b80ab251d14ee050829110aa22bc29d86c510b30fb4462453b84c622bcab38781102e14ec2f788cc8a7722bc2e886630a760c3445688db0c8a231424d866e8a7721a417c88bf12ae21da148c291003e21540b788c90b06233429d92d12ad221dc18188ae90a706dc1899288909f01bc09c47f1816a215a384c575102914b624c8882852305bc10f8858828306ac2508dce814305bc0508583052214b405a8709028255a49bc83c5256d1c260d980b50d821eec3d8870f0fc2202c06f84d5078a4df20a0c52d014205043f89261052205bc360870910264df41dc83bd1af502ee24e80ba8e1305bc38487f192da0c144984709836602d438680df0d821fa426a83bb24c114b60a088730a5a0c144304665882e1142296c865052205bc0508583256e49ec0da953d0f0e1ee41dc92e08283028414886c1097a05bc2c183170a5a21940a092b7233a49ec0da953d092219943c3877f10d61fc43dc85ff25520d5421e933d10cd0506430830310a605044c4871d10bd14b6050829102de140e2c1830f8366156a148c16f0142160c296870905220c3c49e884f13190c3e14887090a5a028418782910e120284296850302de02d42c1896d129e1b0cab493792ace0ef44c045038a06028401283ad052205bc296858310ba4784469893890bb05bc2c1884f8aea55a2148c2910606007c43b4709860a0a44384830b11191c260b7852d016a028414885830616221c361956926f2559c3c387b9077a4982296c2910142214c1818708852305bc05085830a5a213c432886d10be02fc41e88730d6a0a440b78321131225fc42e824526be1ddc3a891b110a90a460a1816f017e130c0ea81d310c6218419487870efe495c3a6937b022e089c2ff8291055e2172427c16f0142167410f884f10b30c14120484f814205bc00f92d111991c260b786718b3a3052296c0a110d2058417888a2828321a44358493028a0bc417d82f510c221cc42c86c5107e4b241398d2c8143050411d80a10a5a240495b801f093a21da050c0a10ce114b618180a102de14b4432886d10c2130c2c386c5233a49ec95b87870efe12343dc92e125520e641858873092221ac0a98869090a217c20b895126f514b629687091282213c185896c909f05bc362928f24f61e1c3dc92b707764b82384c30b129d14b62968671803e2312296c9010527126c95b41418142050444c82930606250a149c293130d050605089870282264c1828943052725ec95b4141893e4adc4a182ff05e223e438e89268143235447d8969107a02840b7821f11fd02864c9886f113202841788927015606ac0b780b501be1c248e184a1259d028647c899310de22640d5816f0b0e130c4278317061a250c43486b91216260c94787870efe1e0432184990142029c390877d0f721d3440b87f10cde19c40a091bb17764aa4934852d0b560a4a47dc83d11f5243e0e1813491f723541f98503004a0eb448884a5121e007c11d88fb10ee22fc4808913815613a2488c01709ee462441a490f82de214c432887310d6241ea51802691ab4bc446a4901803e22ba47dc01f11992356281802506160c0c1d682f910de25a44938993128623546f148f5867e04d2478c0691b3123ae0558b6891d31ad42ec82c10cda) (ReplayFast.packedGroup 6 0xdda6b7c0ff086135a6a988e789acf09fc6784d63867e04da6b0cb19233a2cba6aecb1925b22cba6accaeb16320acc57e4d4d8d9e18d43548d4c9aa714848c44d5196b246745934d4d8d9e18d4ae1869f09cd077e771905d03be453a357c1f903ee13bc9e4440b8d5e0cc4162840a9a972c2459382bb16bd07260e484309a8729c424e8bb69a7b303c5bd8c65294a314a698c96f254534b60cf8191026d34a62b782de883b107425c4985962219145ac465985de19644c24d21828a300a68cc51b0a3e10c21d9c3b322b52b3e13d810695832b3c24f84911581344632c82ee99f71a7c67d45d38ba618d2175c2eb08f635a2683c2810bf933fe24f94fa99f715bc4b74cf981fa242a675c65f2871338634f856e99bb16244b54cd9805e0dda667cddd075d332e3138f6a998b00bc1ba4cc1832a008c0694cbb80ce07da60ac69f05d20aba4bfc67b12fd3006a638b19166a358c5974bed82e620d24b2d02d12ca3f025d9cee3071244f25d2c6c709912e5616592a296e30ec40fe4a8385420742094c7c102511d5e95384b888df125c23746178eae185c16f484d830221324f2d0c704d23f2a4d1c157070a236e67d88db2966417a4cac38506fe3d0a4c9c38506fe40c24c8d46b00f92636a788e4a931330345f68c6d023231aa4c3c3e92471261632e82de93074d1c9a049819f960e24734497f8d0207424bec6251e7525eea748fdc92f33bcc77e83b51ded25d6298837292e325c41c4837d1cbd25c672e83831f8525be30c861505bd25b610f816f0b2e164c4b5c019292925a62b681d092cf10a431c496584d242ea4b1c6310c6607424aed03706fa41024abce7d071240da4aac38b06fe39124a8c5cb0cc1044e91e8112929f0dfc767494986fa44124a1d2a11e91250629b8e0a91472c9422c8b1c8f1f37b431288a30f1d24fe1f28400927b04c409781a69273178c0d34935828a190c98449318a261434789492b8332067c08349298d8e14243424927867e208a492c42708a1248e04e81a69237195c241491784de09cc82f47ef8a3a00ec3f74915ab5a117a489c7cd08bd068e0d18330922326f44da845713711a1e3438f6e921712ec12e490196e2309caa18be491ff03cc45848fb84760b6247cca6515060a3c55641a38346117422d8bc691e3065421748db99f609d413490e891ab127c2488a9e82ab05640aa80288c6f18dc305825c9157115c5d248a38dc2137a43bc09d075d21ce18e8123034d03160df80c5034d196e1d0865b2b9a0f92436c2cb2415219e25293310d2e1372432d465058a51b2431c1c32af921866db823080cf019c03181a690bb08d40fb4859820a1734a0748218a1e460a093d35d024e108240dc2b322d51d6e13a92ae8e630eb41d5856d090d1b8e307863a8d5f2c1c572833105762ba2017c02f11e114c601785308d4f00bcac8469b805e24fa328c02f0e61171601795e08b7b00bc6c3451f805e171228dc02f0b79139e0179576899700bc93844c9805e5672262c02f1b150cb6017832c897700bc96f40ff805e03fa234c02f1e9908be017822e87a300bc32843b1805e483213cc02f2235074601786ae834f00bc0d34195805e17149124163805e23c41b940f181e2058c08940518a220d2a017c051005e0de40ca834709961324958875d198237ca017c0511a860144017827903a2385a13cc195068e4bfa017c3d1032a00bc1d88279084a491c70b43d1832a147c6b341d1832a0ec413c8425284a38c40b28dae80a333ac0ca84c506f60f4421c8051005e07446ba862508d107460ca84c506f60742028c3b104f2109402884bb1ac113169588821032a0e142738d5d0977065401782050dbd0f4667581950a221d6c1bd802f087e48849e5878c851f079408a4195851e0652005c37f0a1e002a147d2b1098a132c1ca9458832b375c147819483472edc22c8bb2832b0f446f386250346065409b83d10976146c01782b10d4e0cc416b869b17411a9e1e882b10976146c0d1819527060b4c610869b876220fa28dc02f0d3613143538c6b2b9e2eda25dc3d11bce143c312885d005e178440d86e11156167495884c50996022c20043d187a233fc1d88279084a0f446e98d3101ea00d401781110e2a35643998051040a0762234c86d24250cde39786e127f5074601792ae82cb146c431414b8b5e328a017c02f256102e60188203277500be675814b03a200bc34d84c509921a9c31a80b9298e0e54218414b805e38c413a8d6681731a6c01786a70c6a12ec9dc8263029611a405c414b805e08146ba8d670c4a052c147837f28d1052e01781d110c2359c21888d528d100be1d88279084a33ac0a5816507a201446b08d671ab200f4288834b0f1a1e548c986fb0f2e35744108865005e33120b2c3b104f210a40b2828f86f20e1445141659ace052e42c83d102960de44518385071233620a5c16519d6014442c82050a261b8c0a58cbb1a220e1c8e783368297081428983c310e633846fd828f0156052a371cccb19fe378488186e3066d21660288205076209e4212885910ce0f4467f8dd31bae21dc27794531bc237248818d090f2d21de42c816507a2369c1d8827910ce014410285130eb633ac01d868304c633c430f94270ab1219e1d8827906f210a44514859868e21641bc8cc1070a219a42cc0510b73081468644c7870a)) (q (ReplayFast.packedGroup 6 0x1a5c30b51c1a07a3b1c101908c8c2f1a7c3528616a37348ec0fb51b384ba047c09a51a799f204d28ccc1b3258946560819548a3233a0c1059000a30702ac06e46eb8b021baa8c0c69f0d4a1aa430b4101820209728bec91922ee1cf28b9ca3901562b228b0d1e51d8a0f14721512b95d2467457850c996060acc5904d75a8060e241c1912a950b2a146ba43fd809614ac1fe4e91949202ac4d94a859d220b1415c8a84a02f405c00d801d219145761d0896e80db0cfc0364db5815636d21b7c36f06e2456e27c94089287250c1c583851c854566055951ea2af00740698dbca1ab183486a468d87b6069a1a0c6b706821a3286dc60d21b53b0e1e18ec29a2b26cc4de8d151385451e04d83aea26f0e8c01450e7a1ce44d689a83c10786447a89acf3f077e3cf2896c4991939226624f8898a237006c444510d846e50622f6c5ed0bee0b7a87fc9b3107e26f2876c0ab149d43a679084b8a1cf43ec87c83c51e65435e86b8b1915d60b0459950e596ae2c841608af09087027c2e48842a19700748654449882e11247fd50e1885233da7a4cf490b36065286fcb3517a22cb270bc3b11c2d36a6acc8da8a1bb36f412e461d9ec2187275ec38b1d79187630e8396a1b71a7c3058d288dcb1b944e050d995da0cc422c8af0a1af382c61082c3174136a6a42836f1b5214d415649198b32246286ac60f06e943461da9158a19f507477150cd9cfa0e0c8204987930e0e5a30ec1d10a621872865c01b02be019a130cdbd04c143260af802e92271e442f2c6251225177e2f284e10bbd25f64be8f40a18b48e41cb50c3893228ba860c601089f467c8bb844f08a214dca3150bf8c220f8a85dcdbd04bd42e612e87c1196d42de3e0842ea16b10c42388434a14b11fc2174fc981e603d486f4f4da16a3f221f8c3f11e9a09a413a90a4a16b40dc13490c2a15f439c7f1826920b51986319851b0cc142b638691eaa1430eac694509d9842153460f5087a68a2d5a80bd01706e941f66248491187521461028850998f144c102852b198d41e62c28230a0eb081484f5073800a431a834c15b1c35351e6a38028a0cf0c2425c504f89f2483c49746618cc2258a824c19f046140d614d82e7034d407e102908a8e8f4ecc3a38e06a0373d6c0f05017a3c614c280ac2310b3253aa803c14508d505d60ba8173034d25a621a8969086133ee3528cfaa00713bc9224ead84be166c2de4dbd81fa3ab269cc69f1b79264e57e8d39166525764c9895c849f1b441274fc58c2218d27cbc3b1252906e60a981b89e9b5174807497b9e9a3e5a0dcc4ad03711ab67d586ac92f325e44bd83bd07863f127fecf7d20a209b480a4ffb8ad60ea27facae925b22bc2315c431086a18ac2389448960f53842e18101820203f4583825a9fe70cc47f88aeb0a9a2ee27f8c5512add25a623a84208ad715ac4b44fdd8ede144ca134fd98b8a4e5411744c989922dc220ec41d08613ece13a939e9f5f2a349708a5e9f570dfc1c290f09eb700fc7ad4fa9a1163e8e42d8f1a9f3b12745534f4d8aa23d346234f979e9a2c8a7c9c68b25813e2e1eb93c726193dd636886349ed706441f24f658da210027b1c6192529369e01c8da69eb700dc01d8ef2959b1a7c34a863490d321a4566855114a93d362a7854b16493d2e8f183b09e9310d421884a50841387e9ec80351e1d2b062668ac08f1f0e143c74871892621c23d2c1230f4933e60d08cf881e300d4078482b892a20aa4c5c5011315196e2e58e1e8b23164432d40998b860262436c12310d93d1e11a80a08763078c1d84f458a6e0742275c0e90f65073e27581ce88ab1acc22a412d8c3604b279dc1b72ae53cb67c7826920dd34a611e80a11a513c962188435095a1082790cceb06193c2e1e392c309a93bf61d483ab09f23a1600d81fa930b26147424ef78d7a312a75ccf4b22cd3ad65b18b99174e2ea448e8ba29d5f0bec8e387aa9d5b04040d34eab9bc254fa63dcac5107d0566011815918f53a665258b2f24b22c62748ca97057a29fa744cb0316b22bc45ab811916212a265448aa49d0b1ae495e4e799e1e0ef48254e738d7250ec4164e6dab2e236a71bc47b097138c65d78027174d34a62a18d289c47126c7114a8995122a9c08c8a8097df2fbc72383b51c9d2fbe1e183b71dad2dee5bd81e517dd38be21680ff19e507260e48434962f2d4c5718b41294a2c5a715c49b093a2a62711c6b724be52a2710c6b70682135230bc61703a1031610381bf00ce03140fd4e1f85d2096a70dc09d0755385e03381fa9c271fcc21a4e0f85d209ec2de4e0b857e0b1419847b38f663a426fdc6bf064937ce439947d244d32be7a083c522412eb66578bac9bdb078c0fc83b19a460ec25d6cbad0a85379e32188fc91e314c466244f7863a13dc4784beda3962fb26f1c281086913de27b81e680d301a409a4cdd8b163372476c8ed11aa2a9c2498c669bc32cd4597849f1495375e247849d14a136c624d8db090ef056c43b40bf817e4e9a6e9ceb9041e40aa6e7c435086205cc23a84b89b930794934425384a62e526dacb2116ae2c4452986bf2a3d36ce5a6849714a536c62508a529b5f00fc7824da7807a3baa6ced077040a40826ccc209041a3fd20cec19d1e09362e1029068960f0c6c0d3440b960e102a6c3c5ef2afd35d652b8a4705762922034c069024a) (q (ReplayFast.packedGroup 6 0x39c0459299037e47c44398135023e026411e885d15e246e4309d0611fd209a487540e7811647c4214928901d6232c0738429084e479c9b38fc90c26223a7e4c4cd011606fc8f8936b270a32ac7e451e781d6232c07384cd01160ac421485d1047a2b148f382d710ba20b64168b4f164639645ae482daa6e476c3f68789249e29644168a48a49f4964927485da53206fc8f88873026a048442e8e92a49f35fc59351e7899a2b1404581bf23e24dac9c28fc98502133404585d1047a400c0628e9324ae2d7c6bf8b5a9197039c2668429084e1484075828101164a640df91f110e604d408f809911960b5c2fe8331235242bc9448ac29197022c8f888cb25123b8656293670619232e0459299037e47c44398135023e02641bc80d51dc242bc82d820f119503ae04585ef01d5039e1408521084e10a41bc808b1f92039c22c861f099a47c40df936b270a174411e85fd200646a49448ac5018a3a4c5a38b4b1afe495a073c61f099a4a640df91f110e604d408f8099270a035407382d30bfa400c8d480c50f664a2456290af1195039e140861f01cd3f2630f808b01d5232e7f18ee120b63f24465807ea3cb133424e92bea3732d542ba8b589f8b26fc2ba89c29e43067c08388909983126424f8b4c88e7479451c41278b4a0c6a088ce9101564adc529410395d24adc57840ff81fe1b246ee82fb047610c41f48111046e16949278d190206570c56687d90842008c29190a082070b6409684210046007408180d310e604c41cb81270a6a0dda07fc23b022211cc088823b249e169c2d28d19046e10c41f48cc12b863c940db8023003a034c07f4cc1886a12b49278d1908620b6487f81b7072602146e68cc11e4911ce92785a50b4e10d421883f3097211cc0e891b91f8a1f0479051b985b20a7479050ff836e577494c80691ade13ec79249f193e2479c4de4491940628142488a0a99ff33fca6c4127872e1fdc4c38127296141ce23f83aaa0373a4c6dac8df078a3a52088c307046e0b2c8dc82d507e608ec21a848d0862098c1588379260e0c2413d82f50fe6044487f87d524de36d492b4111827a25e46ca92af1eb6406ca9987350e2e0444079907282cb419480e81651f094c260448028a60f105c83352ff9f320f0c7764ebf9d8a3afc1de8e428253373409452fdaa2e0c6a91bc6251e29242e24d923686370c6c48552f38e621212977c9d91a6a2782746cd69041e081474652e98b321002450c8a11cf54b9e54b8a9308b22a3a972ce4d041e3c426dfcceb053a36fa96dd2db066131de25e84c1098631da426c84d22614b8e04288f498f72ba463d8af0a5bf269424d89aaa553125461c5237891e30fa608c64518213d169548ba89cc336c47308a58958b48dc5628acb092a2afa06cc1b126c20362299c1f90a66478c7a2528b96a22c945af8b3f25162c52655d32915a2127465552db93c211644ee52cd893a38ac22c85f315794b0e24d84a114ed3e460d98f0a9cc312745ac49db938a277c4eb94a513b5080e7c882031cc14b06108820d1cfd24ae118892b10c14afe549848f15214af637c800900f948de24e92369f170e4c7c54e0f8d2a383a371c6d10dc54aee0648230a25b123441a48c9814208f4464453b841614ea245c2d709151c7e0d5871e8ed312fc3b4470586721c12757c3091d5d24d624c89348e4f06ac393442b867210aa707c6a11c1d2fee5fd953893070ac44c14ac3a25a2b245688491158544b6896849f0926329266cd1f1072e4dac66c52b1994e4b6462352ab8112021401451818d2e4602954c1b313b13276564849719391a4e24e8692a54f06cca554f559eaa3c440a48e4ca24344843129118857b0b1415e89e8a5430e5409c529b9b7a0962947c04101f239ec1028e8ea51b2b1c0558a36a46f128491b52839f0239940a48fd0a4eb02ac54c527388021cf4120414f829e027a938c8eb0f0d49be41f88a2a4d706ac05581450e3d497e71e8e3b04ea39423abc7570619496e02f88f2927f24fc201525794a6295c22c8a4ea3ff45dc39e91fea4ab266c24e89e0a13721a425091cea1333e5484d8829213145468a88ee4927f0e3c49f496f92de0b62927c31d271d4936a0784fb283549265ba92e1185904f628985110279491614e82e903a10c6e18d825890770c3418d883aa47b02d4490432f865e1b6203bc03100ed48e613a8970a197432c0fd4ea986fa3aa241dc1a71076074291bc497193d0a46148825a80db01b40144d3f966a34fc597522f8d1649ba896d12d195548ae0d784d6a4532d7c5ab849f14ad48960558a42a443295c05589c0a43f1b442e9412789f61fdc0934d4397422edc6a1883ea43b123c24e8a9e92df25bc5fe52138f8210c2906c29b053a0abc0cd81a6a40f083c1028e96a4070b640e1924ca18b0f9c86251ffa83207dc299806307c947be41f8ae8a3cf07944e7406980d20e5a8f2c49f14812246065889081d717e411c80e781d6039c16c91f110e536ce6de86509933375c6d94bff8b9204d25fecbfd05b12fd65fa8bff0c1232628ebc5830b022b6a346ccb30d19475605588dea0233a9c83782032021177628e85dd03c10bb61f283fe828f14ac0a342af834e0bb485d412b82560aba7a5cf4b03f50f8612c86a704b636f41f0859aa39f4d0c5ae517da2fa09028e2d5a7233e0b6230bc12508a6) (ReplayFast.packedGroup 6 0x122e1c58e74883b40445f091c083931804118891929b5022e85a8420803f007c16a9299047206fc11a81350246048408f938526d601fc021823d06120a0421a81c909161b6420e861d0115122e21a823d07de129426c8674811747c49c2936b026a1b643f988f109d6172200fd299037e04d4091823905b24e148f88235197608f403f811f26d645bc158801f0f5617bc36386dd1bba0fac0ca859b0841007e0df8135024608e416c807f0ad2047c8f8936b00860c3404582db01ee33ac0e488dd07de0ea42e4801f117e233424588c917a222e236ec1bf047a4b4c17d85ef119519d67a484308ad304d4091898b236513ae00f88c5116a22ec22b8ec080ff03a403f41cfa6ce38d2056c62d22c9020e316917880ff04e4074807f037e020c9c2929923e236f4439827b05f20962041c07f037205841588083037e035494c91f1026a3cec439867502421234211832b039e0de41f5838f22de0be411a830703ee0b6430f86f70dce13ac46f8091015a1c0437f87cd0dba11942b4883f1d69073e0df807f25320cac79d8423091a47c433a887326d605841588083047a03548b78235060e1abc45586e709d6237c74a8091077a02b43818735039e0dc420c854f176d073e76587390716073c11f8ffc9157040c46d8ecb071654fa07cc50f01f12176289850f0a1a41923b7ca7d093a2f5a2edd0d91fe910665d5883f17a50dc641f88ab174103ae07592d903bf25ec84e40eb81ce03ac95840e78aa2153463440c5a5b2421a03fc0c501d206fc09a807f06120bd413d82d305aa098c090929923e221cc9b582b1010608d40fb916f11be3a543d980e7071e0fd428681df232218946558e9308462284005817d1ef5077e107820511c654bc72a40e78f66237c8b7823d0a1a0f14749842301ce464431281df0832217441f8c2083bf0fbc25283710dfa34f2073c20f040a078474794051ca9031607481bf026a01fc184827b05a60b541318121253247c4439936b0562020c11e80d522de08d40fb80c5071e0fd407391b903be49bc9668caa83bf46e46a892d90aea2c8a073c1df0bb63a0483293bf2089031603f81bf01d204d4090929923e221cc11a81f706120bd413d82d305aa098c9b582b1010608f406280e7298e30046a8897b10d252340d691b91309039e11e80c501aa0fbc1b8876f03be176c07384a520c11dbe3b78973966215d459a476f92f621a48e788330aea1e0c5ad8b05168e2cf43e3936e8bb7144c0ef85db0716424c74346fda19a0e2c1bf8e768bb739a47598ee90bb60aa237dcff71ffe0ef4780407f865601fa2edcee30c4a3ba207cc6250bb501fe07c80e9253206fc8f8887305b20fd430f8083069e0de409a81210562035411a81f707d645bc1c79495159a01fc36382fb2afe377467c848d08461bdc74a88df0dce007c2e483990122073c75a883f17222d9c1478bbe839f3b2c6c685690416083c19c85290de63fe40e78ca28def040c46d8ecb1b1a4efc6c281490872416203fc0e9253206fc8f8887305b2020c07c834f159a52541c7916f07d604d4090823503ee0fd430f8379023e4dac1588347047a0354186808b05b6141c0ea8243236633e421785c90b521ac424684b90732119c03f8e950f66237c37386fd27421d243e7846308ca20fc0d784d50fca1f843b387b1261e49242ba8be680ff1bdc94186fb212201fc6be86f320a61ef442546fb8ede39f237bc97300fe1bdc37d87cd1006119426f9537107e3c2c2ba8b2692e71dbc73d8e811cee002c741476f8a2645d439786e10ede15642948e8a81f303a494c81bf23e221cc041832b05b204d409082b1047a08d40fb916f01f24b4c17d88cb87f60f3c0df9385253247c4439929b0d8e4dac11e8acd2afe23c424688cb2932040c3d9854f1792115c5e948cb81aa350c7658d8d0ad23494a1040f9837e04d408f929923e221cc9b5938501060c34283842f01f213cc86e8acd011503e60df936b23e24a644398135023e0c3428382db024208d40fb938501f2437456682ee8ad33b2c2b48d8c911f0ef4822482da87a394207cd189002e45bc30f80d509f616a42808375243e12e4233882d01f24a0c3d990cd22a209d47fa482d9d563a5446f86e7251e1594048821b0e921f0c37c8079001201340258415211d03e61bf838b1d9203e472245078f8233ac6888420883325ec2a8854f107e329a073c0e716522cc486f8a4a81cf039c22d8a4f16962cdc5a18bd1168d039e5af8b5b0aea4a2a041c08301d204e2045c1971159020e21480831e76022c29093a8810703a404184292b3e0b442f485f505ae223c15884270ba206fc09a91b30242039c11e830d046a4d9c0fb8ac51d26184c41691b881cf06fc09a8121061a08d49b381f7158a3a4c63d40838502020a062d09b166a12845254083911e14842fe8419011610a40df808321c24ea49314083847a148480185fd0a0e335467885d1037e08e416c896f063a048c06281350332020c46594c710ba53142a7854d18e6039c9648aa49197232c4768ac312e6556c9a249738a962b0242ed4c710ba153407548cba15e3fca447c5ef037e17e411c82d9024625ca42ecc691926116c65340eb8a9e31aa073cc6508ae323a045c429011647c4944842901d6022c8f8842701ce46a49b382810a42223c2fe40e7850203ac21483f5158a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1940e44415893e430a209cce108a5101e00f824087f343d487c842521f90e761ce8baf061629ba1cec309060e0bfc54c424d8c92093498140c985e60b540db8da105f218cc18580c9073a47cc1fc896d20910fe617983c7803e57521cec01f27fa007c0508089010a178c0db889d05e60b5417c8da12746033400f80a1084a3c8499940c9a746078c691839d0112483c13c80cd26fe36dc8f1841f01910e768bb8f3b08520e5a066c1b7003e02840448085025e24e2064c01f0142067c94c80cd01924bb498442f3803e02840db81370272022431c85d1024a067c0cb869d23f232c46d082f9060e0c2c1818d9f0b920e74246839903c6131435886d1095a0f1c17992b707f20c943c184070ece4bda203cc1111f90fe615f82b316050bce1798c3917ca30145908c31056a003a179c2f3141630fc60581b30c9a360a179c2f31406300c61d83dd8c8a15d495942f38c864da417943c782060f1c7a28ba9174e2ebc95c8baa878f4adc1e38bd71bce2f321e3c2b9256e2e421cec01f07b90e3600f933286b3123c24a8b58869336646ce4341a46e3c3a16ec4bb1ae90a3e01b8261840a3f72014c1d31b7a00a46a390ba8053074c6de82a3124600a20c3c1fd09f6098208dc5852575036e53f8a8d051e297a051c0a30c5e2bc2051c01f135e06dc7b084cd03663f2426887e50f8e028c08d80db2af9046e26681b715da21545728123026e036e1588f511fe9028e0b085b300061c5c40f8711003e26bc7b081b31f9213443f18817080a03d406d80a30662569c576840706162bdc35b8643068246ec2f040a39ec2007c4d78fc90b66036c07a816100061c443de81b309a21f9441381b70d7a028c20985af0aed028e7b0801f135e3f242d980db1152229405182dc81b710140b080030e221ef400f89af03662bbc8cd884b22be16dc98b8af68147046c0c280f502c2000c38b881f0e2206cc26887e70e16061c1a486db01460e2406d41878882045c30186bd09a21f9441387a1071a151c03781872a420fe490542dd861605842d980030e221ef416e919b08290b7657b801f135e3d840d98fc909a21f943e38603088a0d642d9816100061c543c887110fc61e9c45488a5080e10fc20a85d70e520e742b983c6830f13443f287c70fc21f4c22184070c8605fc0c382dd0ed20e7429387288b673d843178af11f923f8c30384290b6518be9b18f628c0f3d849b645b3803e3d84266837908063574158823b1fe915de2d984070c5e2bb4158957c882b0584001871101ea3d8400f89af1f9206cc57b83410b6e4c5a1a0c6b70f7a22a44528413082a190c1a085730aea15dc57987290476181c57483110a4e1da27e4c49b06162bda7b1c37921521b547f94f6186f23d8c1988f611fe53d8e7b18af726c62bc422b8aed036e2434abe8ae9056217ca7b1c4b50d8e2bc422b85ef2b0a2bb27b0c45d25e22bc27a8c2d7066208ec7f849858d3e1a5c1d889849e9347e465884c89e87285c507845914253cc6158884e8a77012c29d4ebf8596483a755c3cf07fd3a3e8d58e06866f144c107873907060cda745c39511e53a1e289833728e138d62898df3841e4f5a6f4cf31000a43ba6e9d3fb240a4f826d3c5af0b62438a272c4e511c936161eb83968f6b43448b145878b0e1ed26bed5572aa51d0e31687429aab1a946aa83e49aeb48340804d5d9f7a3f9c31c93ec9a7b1f049b3932682970cf40a540ff847a03fa692c4dd0daa0ffa67cd3a91e7533668ef867299830e6c9304ca7ab3e1a0c31c41138b6203cc0894ca38d6a15d49a647098b021c2240ac8150f0e1c343dc938101bd323ea618de898f731ec360949298f72d5435d8b568437159410d4c659eb6369a600c5f91bb92d0e5a1916c97df0f0c1da8f5096872d0ca53913c968b2fbc5298b59168a105c6604bef97de127c2498b4b082e2d4a5f7ca4f14b2105c44c4bc9a2fe03725a1c3c1077e3da22aec4a5082e157426e869f291d2cf60e8829d0d4d023600a801d01192cde02d80d2966314a4a5a4ac3916a2a9a560c1991e412a0e551899f1536233c5454985854207e20b6c1ab015605b248ec067128123761bf838b1da123361a7804291970edc84548bf917e23265888b3b15ba52945a648bfa5b22c2c56b8b1b123a2c7a45dc1b9041e365245cc54f195922d62508495153d22ae1dc912e908748e46ba476f8c1e030a390cf430e0744941de91288e0314ac0f746ff9c82001475940eba2ba33ea062c0eb018a357237bc11f026d1b761538f63254519d629185d28ad33b2c107820b277a46421bac53106e90f660f3935d06ed06e65f78ebe83370f6404e81b9033503164bd80eb018913fe4348a4b154a153455144eb8e4243bc83282691fd91206a06919a883b39a41078f8487f721748bc4235813a0eb20dfd2c11ba506e624083ae80ff010c2e4407b84562a0a00fc0e9003e0c1c00f813900fe3cec8f984b70656048c09084b3091a4e148f881b9037e4dac11e82d90ad20be411a8cbb00f60fac7b090ff19b213e4330407b8272048c16c861f0562047c9c291f1253245bc02183fb00f613ac42188f52a160e9433088ab11be3a541e1841d2a4501ee090807b06ea13fc2e442cd859a489c94b85c71be51876961876e87670efc1d9401f81d2007c09c40e7965e039c635401f81d2007a2cdc4791c35) (ReplayFast.packedGroup 6 0xe4c6e389131ba933461b28cd10e72355a668c379286524561e18e2c9227189448a8d8e8f6b130425e87b4915733441dd8cda8ffb46dc6c747b5870a244c3fe436586ca38e228cc94506a613644ba43659ae60d946f283c31a390d9668e836509861ce4396919328420ef46ff823f1c210d9667280e919ca34741b283c31bc90d9668e80370a320e543da8e11047e37fc1b2925b1b210d9629484c30982081402b91751a120d923dac3bd1a390ece1d988ab227911b63da913a87ab1ec43e983d50d1611b2433c1c3024a219a3a7c74f105d3b6e32294fc9d8302244934ebd803e0c0c1204eada0420f0c81640cf819e12ccacf83070606007c0508895010a02242f04e8b8022006c9714e8984625752735c03b285d385e0d895649a4b0b5417940cf8966033a34cc37f1f85033e70b81b7019e06640bb40cf9cd606dc00f8d25019e24f40a9869907ae4dcc6624699906a033e73581b7003e010425990a91c2e349434c812f1d123a2c067831f07c93a2e2a38e6a9d13007c05083df00c21d0a735c4b31e7538be760838506fe3af2714cd750691385e25988529c1f06ac49a4dfd87ce0e4c0344df383a2194c6704a7b8d6a29ea6f3c06716e12bfe57f915285c7050c1714dbd9d9605246c64db39b7600c49e84d9d8532196a0cecd83033936661068d989b0708346c14d759aea08346c183c31b3308247ff4d8384123c026bac9030786067262dceed040a3baa006c00d18b50a7e006829e927b003449e4187801a061a066c00d019900a600680289ae300347a44b3d801a2cf21bac00d06e90b7600682dc9adf003481a407b801a01ea6b5c00d2535357600692448a6700342994d5b801a432a30bc00d0c2d351e0068db287c300341f0468d801a1a32691c00d202d347e0068e16889300342244661801a198268cc00d2175339e0068d6e99c700346de4175801a05d22b5c00d0ad533860068ffa899300342644cc5801a38ba478c00d11e125fe006897e9987003468c4cbb801a33124bac00d12e92dc60068b7092c700344b14067801a019a0cac00d0329058e0068162805f00340174531801a14c2353c00d0d4d194600686508b7b00342de451f801a147a28dc00d0a35139e00684e6899700342654c5d801a317265bc00d231911a6006846887a300341e841d1801a07420d3c00d034d319699884172a952dee132826f1f4a0df47d34ae584e212ea122c2451e5125ee0068ead0046455a40ac1b10b0202dc40a88e492734b443ac8ad683bf077c4bd8b18828f144c0a34775a15210023a1c00d036e24e2317c12310450e4636a864886df0f5c1b7431f801a01041ca93af0c46132c2788521075e32cc852431d803e56f20d0c4970ee9064e3a18b8f2051014e2c792e8801b4e240299385008231940298d530326068418e8d23040a014c18f8ce3003e12ec1c893fd001a37f42ce862e863f1ce439a86f91a460814691804b09762b94006431d8342144c691852b040a007c9f493fd001a098c2ce862527cd06860d08d71032631940298d23063a0c7c1c8800d270e356c312837f16f62cca0d0cd711986348c1058d1f001a0e2c4c9419380a606840c9804102691dce13a877298cb014c1ca938480a7014c673800d18ca0f0c6b54c65870a16e46914c5b8332054c0ca4c1184622464aa74b0f9c523e3257fcfd502d23d5a576cee70716458a4c9c04b15ca18944c94ae587161d924c9d20504162082491c94501fe100248ec54d1669229e70393930e9122768e78b34890303d42404855835a465a1c8c061072246b214fc29f19751d3e7af874e844f160c113425589f609540fe484b808215da061d22301851566294837f0ab1209e13d924c902301341c083608f4309fca22477380761fbc9cc92bd0e691da607985b128451b6e65b919f04b91aa6adb919a82371cd401d82750ee50096012811a8d471aa448e42cd83820b32157c6a3055d1b2e36586da81c703a4745406380c6038a38dc34718c9032e0659580813b027483947158d46383a2c9c59325751c460da801f254d172e7a39078855f172c15746f5894a55c236dc65329e91a760c091308c93070c25284dc82db02dc0a2839b02da1c6c3d887d307a61a2c408462f86fe3a1a303ce8908b22bfc5a58119161d180e0a1871e88a3264c575437388a6114429a83728bc306dc44e45c98b921af435f8c1c8b9331ac3628c208b6f1a5445645a38656101a25dc4bb0b91149e8d485c0897712ec77f44c598b615d462f44bb9f0e3fb42d191030e5a464c25d8fd7098a0f147f544c58a4e39ac1ca8529098a108c7f38fe106fe10e41ae83cf01d20ffa2d1c5271cd60e5407485271cd63e1c102925b1f35149e7f685271dfd020e10880828a4f3e1c2db850d1be513167c38fed0c063f3428b85e10a4e39ac2ce85a30e5e1b84a5686070989180e3018efe8c0f44347eb46039f0e3fb42938e6b0b3a0cdc2dbc3bd0b6e3f5a2f0c5271cd6083c7c345279f0e178402f8f9b00c23f5c2ce8527040a144c37a88030e6e497477f45e18b920e5445385c88baf06dcabe45c99f9a3bfc1e18fec8b6f08fc7ef45b3841e4f522bbc05f2359151e02091ac8a4f0dfc7f344c59f3614ec1c58fe6897708fc1de8fde888b452c1c18eda88870ef47ed44418882128424d8aa088833e7463641c986d65792032c6011232)) (q (ReplayFast.packedGroup 6 0x1484213803d097e130425e8017191603ec55b80ab003e289a07dd4b922be341a00bc1290292148404183792312005c00884292752109c01e80fb0d3e46040e495dd038907262438483032e0e841b941c5897e12f455f80ab003e28ba07dc1290292109c8fa408782520524290808306f2462400b801308524ea4213803d097e12f407d823d039218c404383510b6a07146cf8abf015628ba1a8c23d007a130425e8a2701563cec55b41c9829214849d4813881f70524094852101060de49d4813902520524290808306f217bc2f485f52312005c00984292752109c01e84bf097a18c404380fb0b6a367c0e286db193e326c5e68ac50aea184a0e2c5b5032e319432b81c925e503ee26084bd192e324c1a885750716337a043c1490bea10a421390e12ae2021c0e2818d031e114c0e780fa86a3389c1e28e2c8253377c0948dd9078a00f2094cddf010600f43ff812919920de40dd8dc706fe37520ddc3d700c21462094c38b1ba903ee25f84c1156a02ac51240838106377c01e808301f604a41c08351077e0fa40dd84bf097a12b425b8c9f0aea326a1dfc351007a020c07d8129070212f426184bf18fe377c1e284ad1bb10d4601e808301f604a41c084c3097e0f9c1f984b51bbe0d44640857519090e06697838107ce0fd41f984c3097e0efc5558aaf1bbe0f142ba8dd9094e2aca1dfc149098605a40558dd9143e1a0cae48a228703130c25f84bd070231fc6ea84172b6637421c0c3e9029212f41c08ac71bbe0f142ba8dd90d062b2a1c0c3e907d6052425e81690156376451b86832b9228ea094c0fb007a130425e812907022adc63b83eb0156289a1c0c4c309820fd41f38aa90156286a094c0fb0106130c25f84c102520e041f384a918e90e0625f84c1097a322c63b84af07d2325cae48c92825303ec0418dd902520f9c0de8bed02ed0d462548153037a05da07dc083007a0d4407d8dd886a30d4401e8381098612fc2528a9f189e0fbc0558a1087030d4401e84bd154202ac1b5c01f14250d4625f84bd037612cc2568c608377020c6ec803d01f70f146ef40838292130c25f84c1097a148404180fb091a0d441c081bb18c2314462c89590b7e054c2e0859502ee0dac7b541bb891a367c0a4838f03750e060418d9f098612fc26081bd02ee054c1c0838f07ce2e7c9b88c748703052425f84c118ae109c4d890a886a3020c2468d9f029212fc260823f06a206f40bb91cb02a60f9c4928c5686a308fc041848d1b3e12fc26084bd06a231843328c5886a308fc2468d9f029206ee4928129891a00f434884bf098212f46458c7702a60f141f483eb02ee324c51381bb2ad230c207dc149085200f46a280fb1c120ef471940fb829214849d78cdb047e37d421380fa81070524290803d275e0efc1c781290852109c0418cbf199a334cad78d8e8107020c07d8df12b6637aa07dc48107021e6cada8e14810700b40a48521097e130425e8d411a66351469d8481089a03ec3cd84e10b52349c3e687dd0106117c2518d2b0c3e198c13e85fc825300f41df81490852052429093af007a0e3c0a484c3097e130425e8427089232fc6a28d3b1a8234cc07d83511a4e03b413f87a102524d9c64583e718e90efe0a48521275e12fc26084292312109c00a8017077e112465f8d451a76350407d8d2704fe170c3d0825d26ce467c62b40fb898612fc07d83511a6608fc1dd8d36889305a471395b31c310efe0a484290a42130c25f84c1097a2a6c5508a9d153e1b2c1b5823f123500f6674844919fa00f468983bf1a2d00f62248cfd007a05242128d0b1a1e56a48c5879100a30e140284449829210a468984491a0a0ee468b44498292343c290823f275e32e41c08d0086fb0df421fc7fd087d0d961a984d903a105260a48d1708920d9426e8d0b0846343c68983b91a0a08fc2f28d0089bb052467483652b7233ba240c4c309825692224c14906ca33f4674803d0f6a343a0a4c48107860d9424089130292112421184dd0d52389c11f85e51be91aa61e2848089bb0f14704444992260d942248e032b761f1439b8d370fd6357a224c149090208fc35484dd116610bc26084bd095a12ac22444dd847e1374365d33d0d2e157226ec6cb0902130c26084dd18fa15d41c88c7889bb13041f683ef09ba2ae4516857514512ae626080ab157a15d455c44dd895206f46d5869509b91aa626184bf098212f43548c8b18ea0fb41f78c8d144a15d40558c9106162ad2354c23f1165112664b8ab70aea02acae541499226372c240814906ca355c1e28dd90d5237442388d9719a21cb48c793a105b633946d293ab0fee37341eb894509b21122672c3651aae00dc5f083650c4a3752668c7eb1a5d1aa625f86a91a5d244e1de84808fff0ef41e18dca890338b41b284811bf2179626084bd06fe244a1c0c4c3098212f41c0804d0ffe0d7a240ccd11bbe08fc7068481063a337a240ccd11bbe00b41b284bf077638cc6b68d49084609d42408e1c829317940a48ddf19a300e471687b506c905261b2838f072a37e47168cdf0c4a05246b645e586f20d9426084bd19a20e3c1ca8d090bca189422f87c92326363c1e28ce48bcb17943cd84c1097a18946c7845f2b8e37aa2f2c4c1097a1792684cdf119ae363c3cf87370e723592672c4231be933461e1836506f2130425e8cd11992) (ReplayFast.packedGroup 6 0x3be477788af1de9162e4f092ef08ae27720d2c23d0b160e5492d95bd034919de7ad8f07006a3de2333c58f0b16163474294ce8caf163c2c6949c8cab34e495a46298d72576404945e98c8a4c722f2c38b0fa90ece1d98a70830f0a640c345cba76218e22e0c1310b7f007c18f45bba41e3afc1688330830f021409881f7045224f40aa8186877701841dd44838716120a2d4c38b10411656091931a8b0b07042518d2d160d0556042808902a9150e3888881152512ce25993208a5f20e4415451d8da235c20eec84f1d6e077428e93af21ed14761a3865486cb0f9c1b24519815606c405b889b26ed12f63ef8e1b0756554465a81a68893070c9b5435b824a4b5a1acc6c71bb90cde35f86b9195906ee13a824103750b866b78d18857b0d642248b528447074417485bc837f3a4c9ca81be83b3076424b8ac283b322d4633404f8dca0af40274167920a12ea08dc5532b7e1192077c0b501c249b4970404f9382282415c89f48017002c782800b072a020c0278429097a108c0dd87ef02363ce2027c04f0106002c1ca80e924b6067479e8f3905c24ec40dd404f8106002c21381bb04ea3cfc3f5873310123cf4334897d0bbd002e04183950016109c0dd822304ea147421180e924b607643f5872d0e6a1ccc39791850e2e202437080f10dd205a40b38dc320fe35f489091190a560d6c15485df0aaa03bc2d685ab0cce167c00481c9009e1db414a81ee83b309d401a8903223e07640b4886e8447002c8168423078a40aa005c39501d2496c04193af0a4206ec1119027205a146411f902300160772111c52f0b0a08fc2a1911512060cdc1114543878a0cdc2a191128b0b20a4884452f87320ef428c852f222912a6a7084a88a8703d4458452f9206046c3f74519a05a40941de8f04866f4ebc0ee84230a160cdc8139023001640b219bc395007609d40f084bd0e5e046c37091010c4a1562111d11f05c240b20ddc1bb195e448a0ddc1bb06f20e541c78ebb205e020c88e9107009a083c3b286f3232616ec11141bba05e448c4278ebb0846445c25e8f41275e077481791030e5a464c19b83bd037512f642584bc866f0dfc21c852906c6011407142238846445a0ddd10f047e441a041cfc11de2020c0dd8fb5085214620ddcfc107863bc206ac3930375020e77880831f7e0f047da40839de23ddc7e083bd1f7208fc7db80830b3a14bc19b8e5a81073f047bb8ef10a86020c1de8fb9047e3edc881872d232614bc72d82232842035475540838a5e020a2a1c543109e396a2a1c39521cd14c6115952a8a5f3f049d785210a3312ec7de83bd07860f147dc8fb51f7e108c11f8fbb00163eda019c039006600fc71e44e38d8a1adc77b44e18cee19f40e844dd8d1654f2261c0ab1c2d130635f84bf816e385a189c18d062512f621484bd041a555225ec423041a2c3c102882920f512be31495588953081483644a784124002251c1c10246353a245c50f041e1dca241c20b13251206312803b04ea1fbc96e873309c620241ad446d84f60c6a0f8c52f03e1117e622857518810e962b583a50da22512229c1b1275911365e482aa8893126c5a6443f847a028466e44158bea0b5431c440f8bf2248a1fac5a503a10fbe1c2838b1d890fae1c2848a877f0e1479943bb80b60f921dbce7920b90ece5b28bbd1762241c5da42e180760b821d8c86b082a28d42498a3a85c31fbc39a87170e5a1ef413a82e1233612648d143a1a5be12742508a3a86fb0f6c59b424184de2b920eac33114ee116453a40fd803e3abc33f85c304fe0bec12d86790a4207540e282a5167a0df412f80fd026e07040c885cb0481075629085c306fa07542ca883d08010e061dd83c51dad0df62e1827f05f6097c12d91c70a4251f434181d50a86071400a9189004607541f4873119f507ee1d881fa86f70ebc3ea4373a2fe4d5a0b7c21f02de16121afc0f31cd50026004923084030024100435180121bc20c5c009031508be00486ee839300243fc41c58cfe19e40e84149845e347a033c06703f903ee0918742810f0ecc2364083841e396a01ec2991bd9005e0e0936a801300f400b89150106021c0e2803d002e00e426184bf09820dec07d8411081e002427093f306bd03ee00b8087038a0dec01e8039098613043df918b0f321e44392835c8107021c0e281490106109400b837d1a75021e043808301f6136c26c8017068e0f5c2cd8353005e14c46fe8974838b005c01e83c31bf104a600f840281f7072407d8017007a12f41db83c301560d4411e812907d207145094351807a07240558017078603ec26084bd003e04a41a88a26839303ec25e81c906df007c4d241c9807a005c25e80fb0786130c55684c1156e03540e4835188060de41b38d49087e37e20e4c03d002e0f0c1db80fb097a130c55683e9038a2a82094c4c3097a2ab40558a1c81f7020c07d8129095a005c01e84bf097a31841db83c3038b38341eb8df906f638b2094c4ad2b8a12f425f84c11916052421288b281f7130c25f84bd18fe12b40414087802e00f41db83c31c19020e00b803d07860f047194017829204a4290808306f24ea409c803d010604a4043801706f2052429084292752109c07d881d23e903ee1bc838b06fe33341b788aa810f0524290837908524ea466b8e2707760e0c702823f1be1005e04381490252))) (q (q (ReplayFast.packedGroup 6 0x123425089c302d62bdc67b8b272b3e0e4410e8b5d0582042a0b5c1091cc2540c08484a1138639842468b272b3e070c1c8821d253e2d746a5810b902a2d041f3854b1669042641e8197060a0d6c64c801f06120bec588814315e22c844de80ab0ca623142468359043a439435f816b0216042420b86c9175a1d040e885d10bfe114c1228b2f046e0fa45bf9376882f26f446388c316aa4de427280b10166152c27a435b832e20f45294197891a13346eb849d06b6194c0cb841724ae121c2138b42890f1a14366919d1491065e266835b0ca6065c34292230d9a4ad452492572339065e3298487031a065c09b82b106b6087400f8997036617442fc9033149e0cac8e2435b8ca6361a122c66f003e123430f845d178626f436d8c991b62294c20b9305256a0d6c5ac80ab26ce1a5c352818d03322c446a38b03060a30048728af105b2091236dc66f0c3e2f0c246886106160af2337c48d2b3e20f4067821d08b619bc24b849514b119be33784a1149e219c528466f96a6219c5a545b5906651e45dd413f8d6e1a7499b41199e2e0814781400f8616033c45a85b5183a003c5f282d118861544590400f819e22d41838ba9188a263c61c813f11620ac40db80cf0232003c98f8c4318621de4092936b2b4e02043be8405063a47eca5745b5819e31144c78c39027e22d415881b7003e028417c8307180a2ea42da8c431b422f94590800f263e30c43bb860f024a4dacad395c30ea2484404480cd2b2a240462045e9a63e2fa441545b5819e0be46028645060e2ea40db886b116a007c050811917ca048c8f98089019a178424684ad240230e441c88310efa1dc4a5788d1221610146138243158104fe45a82b1019e06dc2e88281027e310c2da848d02e612dc2568429188a33548df8c390c8619bc41b88310ece1dc42f495dd026a30c40918be505f21b6a2f4c0cf18720a045d4893d228e25e46ca826905f2442c60245b5819e16d41858c448b6b04fc45a82810cc633542da81b702ee054499087a1033244cc140801f01423cec66280cd24b614844b745b5819e22d40db8177027e2c840cc936b019a22bc60e413f819e22d41408ba9056206dc6d082f90bde2f946028c45117205dc899813f187217a4007877918621df46cf8c390b6a101495492649173033c17c8c05036e36845f284ad084a30e4ad3800f186122d606781b72afa30c442984ad187204dc0918be5060e2ea417c8c05001e0ad459048b185f23012457c551188522ae45c8c729137128497c947a91234584448412b99f604aa448ce4d1d863b9a437d051041e3b62435c01f01423a2a0f2c9b303ca2722430c15306b520860678128903b4c8c94b47f9836a06cc504471ba68e260c0ee458f8b1e21821bec6a30ff10396072837c801b0634006429f832e0a7a33bc60d0c7512ce38d8676866f1b0c19b41bd837a12ca1acc5ef06b11ffe07e8d668ffb03a4abd4657847a195a303c2630c0d00a6014810080ff04bc03f47f99fb2347a0b6c49702d91fbe6cc8902828f08140a347df92aa26320cdc56b03351b7609186dc8fbb23748a843eb87d6255a18dc31b054a088a253d555041a129a3e2c083041a08247b847bf8aa2028e00f8ae9135e2bac0518af703621ae452283290f6b128493841d383a613ec0fe85010b8634c23cdc23726fd1d9600f80a102aa0bba2aecb7b12b9140e05a871e843b15745af821d04762d6c35a850316ae033c52b801f138206ac10e86d70c922d442ba922106311bc67c9953c843b140c5ab883d04391576281883d16ad087610e850316ae033c378421d843a295c28180cf16ad08762818b5707e62c943b28b3f047a27040b092210a062d5c36a8b33046e2b848e887070f6208749208b490aba2d423b2c50307da2d5a281c5030eca2d7c52b879b162a1ed438e82ff06611ed65928503099a1d9491492b68f37140c266876524520bc495b8b248ecb0bec58a850314ae050c3b2801f13811d96266876518f6140c8988a568ecb140c52b823d138208ec59286c505f624ec58a474f828a44c2281c30b16be1d945ad874f047208cc4e0850315c11d3e185874f16bd1dce24d94e48ecb0c2c5af823b0e9f0a4c59247258d6e5442378cb5b16be2c9452b86ef835a12842ba8f9317b91ba6071805d24351b961ca93af01c6251431184f10a42333c1dd46db92c22ea2365c1e50e9d00be1eb89450b360d4c26d84d9005e25d2354c57514f509c613982711f091a464ca959a8cff0ca494083368cfb361441a45898cf219fc5b8807b03f5149e2938cf2898b1b3c7b24033806645c473a802d1e0d069638d867722de0e540d2871b0cee00ac6a98638834b1c6c33b916f072a069201dd3d90076387a0d2d16f01d213140d283fe898b1c6c33b916f275e17c401586db014245bc04688910b12069438d867705a20b5421793af080613bc27984db1eea12c4ae0920f0202346c33e86910d521b2c70f837f0872131236dc0e922dd162638d867722de0694211839501d20c7eacf8402834b1c6c33b916f063e16240d2823d014225aa365cf13006a3e1218fd16f05a21c6c33b82d5034a483c367823d0b3a00ac30f8395011a46b4ade831b02624ebc18f850b07762514266959f084619f43488e1f06fe046e294811a8d533dfc01a8f0c8d233c2401a8f7a8cfb00ec01b93d91dda) (ReplayFast.packedGroup 6 0x10a408386cf05a20b5c158848d0c3e108c566863509ba0694306811b07d20fcc1c78395069e0d348f892990ba6081c1548827004a03dc04f83a71d6a4adc33789db177e2d9c5e686b9191d0aa611b8dec840f217487481f5040e47ca08dc96705aa10a408386cf0c6a18340d28acd08461374ac2859d05a20b5c30f8361099a033c1f6839109ce22b411b8e1b23e24dfc694850b0552236c736811b1b190aa628580a307660aa4a9d811917c223a2154c2a9124a3ae482e8da711190aa615483bd06fe3f3c8a2817d22910d864b38429020e1b3cac28945018e25141e781a5159a0b4416b82d50562123430f90e9036e05d40b98de711e204bc0908559014623dc74a87b311be237437e8be100090bb610788a083eb3634765856922f1041e4b382ed0b824a64176842312ce2b344e0801f014247c41fd818f036e070c0838403080228942dd804503ea259c1688acd0d8e37b410f801f0806198c20083cf06f20b5416b82ed034a108c11f82b1091a187c1b184eb1b1a0fc46de852906c208843cf874b1c0d0d8e50f841910ba15041b1887d112e1bfc1fb85dd0ed23dea1b1c20f0bbe12ec82f904706c641622efc5df1032464c1b08f7b20824f1480941f5803e100420182ed159a108c26e823f12ce028425c834d0b220b7c0fa83c68b77132436384b9069e44da1fdc967138228944b382d505ae0b445668135040e149409089c109921b1c00f861f05da08fc1fd8401079e156424682b10832287c2018379084606942dd889710f2394c73e8e7706c639ea44bc4bb1dca3b7c1b18ed090f321f49c545bb8846083c246866f0aea258420e905720ba21e4822455991b613ac6c68ecb10ba50843cf91930e961fec2ac8569041e07dc110889707e10fee4b382d1159a47c4176823f0c3e1b442dd8de71b1a3b2c0d2856907f50bb64b382d1159a270400f8a2903861b4451782ed23e2289a176c395063a0bb2517c01f03324a641ca8041099528a600f893f08060e5494c45bb83864b4c2dd4a279bce3a222ddcf750c1a033c4b382d505ae2b344e088ad0c3e06648f885bb144b08c41e34a1f803e05044fa89af15d2033c47292711489286e18e91770ad127d68f78af093bb316c1348118938310a4a4a49bfa45e388214dc29b160d26c61ac8a90934b066c11a499586f200bc717499386b210843d5498d8aea312a4c1d0611e220f0c81c496b88ce546444c849314b125861078f1292b34f148324957877a3b52492ce791d722f840028f2e80ab3b3475880551db9248e2a5854f0439246e8308f13122b0f0481d49139b6e178c0d347d1815629da3e4c39d015627620bcc56502f10d8e21c91fd0f921f448c9871900020d8a483c105238e1f046db8d6e920b0e2c29d490381224c047034901877a4142154c37f055123a6787837f1e110aa60748fd5208a0aa486948c7a09a41841de8f10918b429c79383c321550d1678c8345210121ee43d902c918709bc1328fb091730e0c6d948b5811a132c311815e91633ab4782422783161d4c11348af9cfa3b8c74f8e4a906f0424a9f43ff803e0ffa418c4a52b3d209e00f80a100da0cfc083481b8daa48523bbc8eb15e91d4664a883f18691d060d881ad134d1c6e72e82691d4d1c268e38bfc8db706ac19186cd8f0e1c348c146cb893a3892354c1252bad1a16055889a8ce30a040e2830c8cdf2ebc41f8bd680c301841ba466b907e294a32bcd7923da32ea303c3891d51173e2c186ca8b730c246e7425984b21a9a0a0c60702822d542dc8b5d0b9e007c4df823315be02d499b46078b9e16e45ae86071645173e52a85cf043a16e45ae814116aa0c0c591830715e61764160866b1cb22d1c32a8b4e8c0f050494e8b548b9f16e45ae801f137e05045aa81b30e4a1f9c3f6870b0f12173c52a80ab0c0e20cc5914607803e26fc1198dc515bd173e00f89bf02822d540d985b916ba1c943f6878906062c8c0db8da1160a206c1838af28b7305045aa830516461b1400f89bf06160bec52a893b1625050608480cf107a29542dc85cf169e12940a08b5c8b9f007c4df80ab164613a45ae4141803e16e459189bf0b9e2bcc0a082f51625050605581408b9f007c4df80ab0b722c8cacf821d058251ec5b487868b73007c4df823315be02d436b92152a0612349358b4e8b0f06b42498cf489bb182c2e7425984b2195c6b544c78dba4dfa229c45d29a5059e10e860721b1051e2958529212903a622990652286051c8b380e9040a0e14106909f2246017c8d6801502ce209c6f44453828e41940748041235a017c83a4147a2ce114c0a3837f063a45520a3d0651ede00dc229804101d20c748d6801f22aa011402f89b50976427c0558a4b1d0e051c181867088a741948a184c722cd03a683280e9072a450a0c3c0f300b103a626e912301d202841bc81671bd2114c0c3909e89bb0ac438d84878c72083410e445386f216e202cc51300b1105e25088ea86b7125404942bd8422082c14b42459dd609cc78a4197932e290c5278a4b148e161c526416b835602ac354410982120c2c085c109019e04244c782bc8213007c084816b14b212540858a5082d70424250849716a6042e0848e61091a042c52c8cf7132e29240d8959f03860e4410e8a550aea05ac94f8a850e1229341f3854b149505ae5248a4509ba23a2085c1091cc2)) (q (ReplayFast.packedGroup 6 0x187c3678d71072a0d12077c361047a028403783b30d9e0be4093808507d235c46968ec10c720e5471485ef046e042c11d831f029e0e644c788c9256e06cc56b80ef16350ece0db830725aa08ec20541bb984206ec635436388ba1132093c5cb06c21b3c4a28127106a0f5c11e808d014218e433b8953062617c42934127847a0d8436786230476251430f80a1091a0f8c31c91f90c22346c212827906c6249c183802b1c52049c6ac953e86c71b3c33b8639047a02841b1859100310d8e4a584b886c31ba40e192d5062608ec1f98363047a0d8406781070766070c2d2806f099600ac6968231194e0fdc7148b3515b226d45258b190d7202d4055929087ef08ec1f980cf020e187c093c95d1796167471491750e5e1b84093838516621552083c23d01c6041c02743b383860c4c1b8cd2d10e61e6a1b6d08b218e20947e543638dd20d843568237047a0fcc40d862307da08ec36a806f06c60db479b8e29075611dc7cb436d843a2ca458c88e713690d8e37483610d5a187c127937f068b22c41a28e29051e3ccc4588345007e3f721b0c3f303860fb4abe875c869b14843ff431f93664adc4de42ed85da24dc63442ed8282007c50a94d518de0b14176818109850bb600f8a15015606b444d82a9907a31c2148c0ab25e90a26a8181c705124b4c638428998c61b5c14490a915450a266378239142a0a2417f8bb885131acc2ec80ab1c1d08462508239142a0514119850316f107d60d683288393007c0718289080506fe5528a9d154211646ed40e38392366c86b82b103ea46bc148861b047a06fc09193192afa486c6d483d706da04e40db85c901c60844896915883eb072414482a9058a07d2154d0d71b36048c1588289039231ac09b81b703760c246394291961a0b1460742899b36048c158921a8423292c1628aa48393366c09182b1243608f44fe8c1d0366172461081c929a2135c3f3870b1b36435c58c8211151621b403780e104b702d412d42118422460a0e4cd9b0562072212dc23716dd07d6a638d60839352148868dcc837f26d41628a1683774a7455241a58722306a004c0b5039200243aa8289105d060e0d581b11515049e2aa85290a56421208fc4770971044690491ea820f2a1405586908197007c2004055803e0154012831e80ab044416b82d5020e00941ca91f100aa2b34abf8f3b1159015600f802502220e3c1ca83c7023e04d409384270c6618c4064837905ae041cacf83470142187c1a7840124e625b447a83990ad6023c0658019158a198429290af0c263d5416d850d0306154c3fd8803231e1ef439b821b00aa1ce480541838b4215d40d28711256e07d2093c38f0c6618c406485d1072a0b5c16a82b1004a567c1a3801f0c3e0f1c08f861d13ea06fc20c85c524e618fc1cc8f550cde15d447e86b51e8a049a08fc63117a90446088813910d6038a088c01f026e04e402e88f2820f00945178da1020e18e416a90b6820f36842fa8b06820306ec0414025804a06445174025820e03dc4b382d5004a0b4400f80a102220404583850109e6179ca4a85d3275e487c25c8a29098a04d4201834f07465102088c111020e03dc4b382d5004a0b443e095a704860b5c158848d068e007c05081a90386100c200838f08525254514839905f612e41a685910ba61ac408f818303ea20fc19187830f0e1d9c3d6951d079215d40d241f588be13543f187a7079207d493a8a0a83eb15d454a813f140d060e00f868703063c2c0d2cacb015628ea0c1c01f024e20fc378928c824f007c7858a930156281208fc4190cde15d43788f0b17510446083896705aa009416882d704b6179c186410792ce0b5401282d1036e0be45178d6a81ef03dc00e811f01c647cc07b801508522b3401286cf12ce0b54a4a8b3d05b618d4306860b003a1324071811f026a06a401180ed0b3a007c050890f020e0de41f4834d0ba642842af896705aa009494c824305a20b5c158848d003e187c1ac8291073224bc088811b16422c6c52489b3164e3a4499c411ba56e0c8c5298b590f6a26f2088c01f0f663a5446f86e710ba024410d8749231e1f3c402846508c615e495b87250fca1f843b387b1261e3ebc09f89e8820f10a4566802512ce0b54a4a8b3d0992038c94c82d10f82569c16b82b1091a007c30f894506ea46241f2850b09e20ebc1ac810711ee028c2c587df0f660dc43e841078f82119c16d82b1003e041c3ee87df022211143d98b31219e0cf42d781831aa234542b9918b015621d427641118dfa09d408d81111221046e74a86e70122086c3a487c303060bb47314107803e3a643d98e9511be1b9c9d087490f9e119495b89fd01562a2a07bc6cf004a259c16882d5024d00964b389c10852041c367802507660b4416b861f034a03dc765885d11b60e2c15481f5071e35341f6811a855319ec36782d10551046e158838f14360c2c74c40f792ce270400f82d50852041c367802507660b5c24680f706c20d8c6a683ed0206046c46f43b3803e20f43724363803e259c16a802505ae0ac424680f7107a23dc08d87de86c303dc4b38429020e0b44103c2370d5d03de012801f12ce0b54214810705a20b5c1f980f68237198c18587c9256e1f444f040f7891a040c56686cf07d212ac185823705f637b44ed8eb511be02ac95b8a76804b007c050896705aa) (q (ReplayFast.packedGroup 6 0x178605085e09223007c7a1408d803e0232484c01f166d03ae05080ea80ff028403f48f7814224a2248c01f092111ce00f847291eb007c96d48f3803e27c2478c01f1f890e8600f83a091d3007c7a248e7803e495246ec01f127d2356050896e9187007c8b948bf81422ffa450c01f22f9226e00f8e90809f007c02745ed814217b232cc0a10cb122660509068912f028467d4877814221da446c0a11ac517ae05085ea9103007c4404883803e242200cc0a10031056e050815a8997007c265487d803e3a7243dc01f299914260508508867f028419f40d3803e034a43cc01f13ad21d600f89e690db007c4ec4861803e2782427c01f1371209e00f89ac900b007c4d747ff803e265a3e7c01f13651f2600f89f88f87007c4fd42df81420b7a3dec01f13311e9600f89c68ebb007c4e246e9803e2752372c01f13911a6600f89ce8d0f007c4db466f803e288a327c01f144118f600f8a1c8c5f007c4ff4629803e28e2311c01f13f9185e00f8a188c0f007c4da45f5803e27aa2f9c01f141917c600f89ca8bcf007c51545e3803e283a2efc01f146d177600f8a068baf007c4f145d3803e26f22e5c01f13dd172600f8a168b77007c4e645b5803e274a2d7c01f1335168600f89c28b23007c4fb458b803e29022bcc01f13d115ce00f899c8abf007c4d34559803e26a22aac01f1479149e00f89f28a4b007c51f4503803e2742276c01f140113a600f8a0489cf007c50444dd803e2682264c01f1355131600f8a3a8987007c51644b1803e282a24bc01f1469122600f8a3088ef007c4ef445f803e26ea226c01f1465106600f8a02834b25c413481a48143007c0504413967229345a084e91635092e1258ea288170a0466a440392d62d4c44c8b4c8803408413a90fc87f7050457b89af148a05ac57343f792ca230c43d43e3a69212221d9c27b1b3900f613d8d9d00790dc6a4583850d310d6e2098616868b189410e42fd803e3aaca2a42c18d920fa46f9425b919249bc45f41d1857e0b0410e41bf80ea48f20d2c607217a0e0c753413b803e04ec0df83ed047627f460b823b0306033c54580ab25ea1c1c3e9883d0476033c5458c23004e06920dfc14f056208ec1fd414f8276053c11d81bf0616308a0dfc14f047604ec17e82cb17420b44610801f13fa060c60e85d92066306417e82cb05f20d120a7c23b02763074545814f0e161f9c0e885c9037d074609d932d066a308a0dfcc212456112ca6893051835053e09d8a8b003e30744fe80ab04b6368a09dc1bf02760ac400f82d1029e0fb40e8899f141a285c42a87870efa20f450c8027072228420e8c14f107a06fc0a7813b05960ac40d883230f0e007c1f682d10e1a0dc435f82ed03a217640d886d5242a0e442468629082e2a7a0e8c41714e1053e09d82d1037e0ac40a7801f14262a8463588550f0e074420b8c6c83a304ec168814f18d60ac40df8aa110aa1e1c19085c9003e284c05081d118c2007c509849711d5074636486631bba12ac2fb8bad076603ac0e241bf819e053c09d81bf061631b20dfc0cf05a231ac158801f142606c48cb8781102e0b2c5db85d906b6263c630413b85fa0c8409d861f01c61afc200814f003e4a5c951840303c6090c0d891970efe1d343b881bf15420744628926907ed07460d8858d0156385c0c0889b18da1b2419681d1181a18fc17141bf87da06fa09dc401029e0f8c091813a8803053c00f86110246100c200813b827631aa201c1230276284a200c2fd06421844071814f036206fc8cb83ed0f0e2a843868327909e460a17ec123080106fe09189450277070c1b0813a829f053c19a8403107e12340a7801f014206fc17e8bad0d920744329921c85fb1b2417e85a503a2193c09191f3011a1e9492d81c5086906fe0da86c508060c9c3c387e9029e133430d9259061606fa201c32105620fee85f80e2829f053c09183fb05621006077920a829f053c00f86c505da4a74266832101c606ec41f92d908b223549828a9c829f007c36282ed029e235495b414f87f60ac400f86c505da4a742668401217e053a200d133091a4ada0a7c321029e0ae454043fb803e1b142f982ed85da28621fbc23716ed0ece176883d12890dc6552829118a50d1611b812c85db0bb459a834505620afc09395d117790d160d883270f0e1c341a28c6d06e220fc633898f08810d161f680cf18aa0a4455342ed8642038c176834518ce4bc41b8d3c118d90d161768c730642038c0678c6d25b220fc441848d10c10bb60d8832101c60c9c3c3870d154e02ac8e8823716f90aa66fd83230362285a144c5210bf9060e0d98183019e307211ed2932991084609482a90422307c0678aa3047a318c11cc49905d90846144823d18c64d8c551959f091a12c463882ed183e08e410880ab14290bb60d684e90b6a0ef431e423d85da1294acf9503019e08f460f42ed98d20dc46388345183e0bb409f830315450dc61a28305183d0d16634834518e20c2c49b8aa2868b0a4c63442ed803e285211ec2ed1545059e4b08e4e829f2cbc58c8de1256d03be17c823b02ce0d840a780ef0016439c79b8e29005e1ab441b4167829e08f492d80ef1e6e188c873888900be169c11b81fa829f053c042823d014202242f181b706e1053e07781dd0c5e042c2eb830706c20e541858e2902cd042e042837901de) (ReplayFast.packedGroup 6 0x69c0a480630d420ba427784f90446471c182801512a24624ac49003086712942194133838e08cc09944f5815615d430b41338246131c09944c3847604a225bc38f207d0ee67698e4b077a3b8a1c0c3811c9a391c1dc8e4e87030e044ab8aec896b2cd45258759163111be0e186950ada11bc90a449581562a92237ccb30d1a577c0d343d39232101a1cdc15d075d0d4632b85350c750bce0a28350849b12dc79d407d8aca0244016807d09ea1bcc8c78729049a086a0b6c09b127904b64a98393089102f643685bf14de06ac09683cf017a2eac25a80ab05e615ac2de8bae825b2e8c096816d07ce0bce17985bf14dd0bce05e8bab17521b04436817d893a02ac179913082db02f40948ba1099602f4368864902f904b619880bd0a962eaa05ec12d017a0fb45d140bd90da04b40678a6f017a0a4438387d3072238c2096c12d14de2ea405e8baf0d6e05b45d0839b265902f641e8ba9025a29bc1e98ba1017a05b21e9cba910da132c198845d05560e6e3f3870b10da162c8c1416d899a04b4537886d07d22e8c055849d016e389205ec6b10d7a1adc2a18331175e2e842f78ddd06f221b4537849d015606ac5d3849507d22e8c05b839b02da11bc05e83cb0a2e491c80387d70fa61edc3f083d30d12112a24aca6f174e0514436849d015649dc5d5417d896a21b45d58ba7175e16fc5378ae90a9e2e840be83e7175105f605581ab092a190c2ba86b5050e130c4df8ca90a1e15348c3817c8b7f003c266812c896b21b45d58ba7174633043d8880b096a328c5d744b590da2e9c5d58ba319821ec43f08c4d17521eec38784b5052229ba0d0c0b7034116f605b86ea825b2ea40968ba111d216a424684b7175e4b1c3f087d3131e2e9c95c8bab07d20be45d188d1173116a642988d7019a3cea096c86d025a162e03a8ae8825b16a42c5812c8b5303dc5d4886d0b522eac42b8357093611745d7894b066116a607b859181de04e22c5c86d016a08dc5b1456b8956485a2a5c54d15d1150e35e86b70662132c5d744839e2a3bac71e84831e01132e0618025099513de3f2876705f6532458540c38bde030a265c5ef292a1dbc33d83790d8e19d42b78995011a1f2c31544ad8156499a1fac13100a90f86091881c874b4894413429183560a4214fc56b13490a263128288830706c40c140e5813603920c7c18f053d0dee0748ee885c30424464428daa2a13a2136c26d0ed1044e136811284b309641f041d389e6074a144c20b0b51065613d82e0829b083c45c412d86f204a207bc37901a7208403fc30701a601fc11d889481a70534256807f060e23ec17c814d02e624f406980d1025a163418580cf036e11a42a387cb011a0fec07283df12ba169c66185bd1e963c9466a80f706f6068c1c282051e5903dea6387d481a706dc0a6817308d21f2c49e823701a501fe0a68173036e01fc49e84cb046e031c43d407f829a12b40a6830b05f203dc0ca863123e61694021807f0cc20e9419f4195829a03dc36781b72bba10c494c9495032905462d383f4829b06dc46b80cf1e76053418e89450b7e36b20a6c151036e05dc14486cf22660c2c0a685a5051a198433a428d8d9e33cc307856b10690a261448697060e08ec44a82d92266054411b812d011a33cc425828c85130c1c11d82d902a208dc0968895011a0c2c0db88d7226633cc425828d0d4a0a7430a828909ed0a365fe87090f4210ba0a8c1b702a205da145c5e50371089e18b828b051a089a1b9c3731b450dbe440871106de150a292c22b0635132648b82411f0107ce0f9840686af0d5c9ab44c592fa18b466540ad815a4482261c84905e706047124273848236041398f7882170bcc0858138892f1b4c31d4111828204443ff8a53149a29246dc927c8223125c59385a1168204449424497892e1f3c58d8b21016e127c42b4497a50a4a743c38b3b215a174a1d8cdef20090e861028f98856f0adc2c5823b0ea90ade2588591056e162c24b84c507424d4c30b43a18b220adc2588497098a45ac3bf874d0b1613243f6854b08b2130c1d081b70b4212c426281b50d7e16441d883670cde15346e48525046e1ba21d8c125098a19941d884d48743125c262858b096206d435f84c90fda1db41d084d48edb162c24b84c50a96116426182d92af9152e2588497098a164415b8d3503ba0b641d0c3070741125e26487db0b16211c3b682f50f86152c29283ed0cde1b541c89215092e123491948478b16211c43383ed0a961492433c58b0992211c4b0845b0986219c24b87bb0cde152c292823724821ba24b0c591056e0b640ee48478b161db630b83f30eab14942a685a08993164415b858b0f121d54258919722d606b426280cf09911d563aa876d0b22162c11d852504661ba442385a0856f162c15d84b1056e0bfc43a493f8456101a1b7c1b106dd01ee03d8b708b67399c2d98fd287f704ec47d435ba0c23fa43ad9168803f007c1fd40a181420d6a49bc0a125550bb600f82ec8553007c154411b803e046a18fc01f063d1d0600f8740916b007c45a49138142244a3fcc01f0ff104ae050812a832f007c0cb41e5803e0792036c0a100d919d605086748a87007c2a14929803e52720aac0a102a90ec600f83b0881f007c20740fb814203ea3a1c0a10e85249e00f897a80a7007c0294775803e1dd2492c01f1505))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c11b80c703ea1ffa063c7232306290a040c33106c20c2465592b680c300ac1b0812703a20bb41b7806f00c20cc4564862923061c2c3c283290d62230c17a8c130286499c64e8c01195501861b782c50d7e042418f8a5324e20ca2015c2ed00d6010404089790faa365441a80e1128a163404685a700560dfc1c2872107be24f4063815d08f611d4030919f21821944681836d104a3e8a063c2ed00d6010404080e1128a0f7c49e88350b1a00443e5808d0972057c19682f71aaa435447d402b85da01ac02080811796169c4bc8d95225a20d407089450b1a08ec158802b011a54fc09d820523fe031c1fd81070972198c17b85f90ca2141413688e2818f1634098823b05620bb406382d505ba350c13488e2820f3654158912d2a7e081409d897907f6098c08380990257061c47141078faa20d42828625037612ac166408181c225142c6812f05da01ac02087cb011a3e2c1ed85a7127a041c23f91950a3e0ebc21082fb0102102c6e7410781c225141ed893d05da01ac020842d08f21eac25c40e1846e0bb403580410daa48541f6887b127a166c070813b26fe04ec02089791b2a1694008808d0b3a0bac2368975020e3a1c10288e304d2061a083c7211a1a2fbc42892ae81c31f54008837f070a0bac4ba87030d2102b605980e080d708ec03581270256251443e91ad05fa02b402f87cb011a163c0cd81a3020e00543568029078238a4a9f41a39b9a1b7413f862a833746b402f806b024e21f4056808d0336038c083895d06e20f84714826f05f6028a0cdd1ad00be01ac095887d015a1ab47148e9880d704ac8d6805b015a24f403582810b7101ae8d6812b128a0bf42c6887d00b6169c49e819b0bfe08ec1b78131056202b402f804505ba01ac2e8863107f623ec4ae8371050a37340f780bd0662068c9d641ef979607ba035c12b128a46b402d85a705fa24f40cd80ad0f9602346e7922305f601aa095c0ad0576148c1b091ad00b624f41f686d5242a166c2d281c300be1f2c046834902560bd41c8815e82570b7409588fa8693436c7ba42bb86c246b402d86d5242a169405681c304762f2c02f80450f960cfc43e82810d060b7441d863107f623ec4ae8371050a0aec0f7c2690692081429581ef0e7651c21a4d071070a3cb215dc7bf066102b69d484f11aa646b402f87cb067e21f415d8349128a0bf41d780ad0b8219942538977033a049c00584af092a24421a4c6d506c248540e18649004a22d417a83fa8577354c8d6805b10fa0aec17e89450daa0d8411d9215038620f4324893d004a22d41738e6d06920bd43df434985ea0cc217ec58d07750aee9d484f11aa646b402f87cb067e21f41d683af07da19942e08127001602b46c184a712ee12bc461845308ae02ac2f340ada75213c43e583ad10fa46b42e0800b024e0cfc1d7866507da142c6a9805f008a0874a638b8f021213140568b3124ba108c396823b2132461444d82bb03dd0bb603f80ee80f701ec11842cd984631b436282ec855f0e2c1c042ad8dda38f2153cefb08863f92089c1690cd2044a152c4b901fe097e0ad83e2848f003c549421b87160dfc76641d390fe3c5a0c4c42501fd04364b18cd481db070c224950e81ab13cc8c44039804a10ba01bc2d10f8100be10f8233288e085a014c763005200dc01c402980523c142888347033a3c64a33852b21ce1cb439791930dc200e42ab802f0b3a0bf479a4039868e3cda01bc0370276169c89a81390f96222413c4037a26a04a4266821100523c1428888071e6a077401b84251e72343421c854d25f500de7a0875b010500a601c8dae802b002c09c90fb2042144c0e580151e66020c0b490a70aca00a401b90b304d246f43968f3721f2035487883390a521ca42d883f8806f002c09c902121f600547998083214e15940b48029006e3db416d90f521f204149d585cd01da0354238892c81db002c79b4037a31e1cb43f583f88053002c09c8015010603d487d90210a26058479990a70aca05a487c882921fa1a0c8f4802904c609a41a490b324ba1614396830d231e515a014c1611e66020c0b490f903ba10140148089218243c42028fab0872113c05585e28053017c041882921fa074c34180f51e66429c04887fd21e20774696843923d2098c13490b3005216140e1830d09720b6c233821b283e104200ac00b1e66002c09c90e721f603b4401879f03ba020c8108037002a0de41c990f10a52043412390a7012215941de842521ea03d43cb8115043206243a4424783ba020c810851321fa18e47d9862505fe0c1c2a98559102a2a5a086c52903ba020c1ae83bd086e10e487990f508e210943fb90fd0c720a0c7d940ed8106408401b87190e961cdc8de8263080209a485990a727420b6ca2280ed02190056041902121f6144c0e590a70aca3cdc06a801521e21e7c3cc83390a521d2c39b872b274246f412382db04c61004859808d2889005612f83cf03ba03547d590f10a52005212fc25f07fd00560ee945506ba41dc21b84390aee43d40098015084a18aa12fc3611289002e0058138829309d4041413389860bfc0998149033e0a9c15685c705e2097c046911082930b34099c23b038e1b5c17f8133054605240cc947d05ce362415784fb09e617342e1822b03f63af46ad8011231210ca0a4c1c705fe04cc15182a50dae) (ReplayFast.packedGroup 6 0x1dc036823b00261b5490a9203004a14144bc8d9503720a2c245407780520e5401480ff00d9011600987d500da0cac1588013076e072c28981030772083c022826305960a0413d8dbb029a3ae4183872d0e6a1be4063810d046e0fb41f9844901da1abc0cb9091015601da063cf691eba3cbc7a9833b0ac616c48bb87290a563c7a022c01300da0edc08183b9041e042419580c7112a03bc75c842924060112081c395005103be009806d076e0cac06383b9041e0a9c90182752255031e11d801300da1f541db80ef00520ee41078109018e01fc0128045808a3d9a077c0130faa0edc289861f0b3a0de41ca83b90062083c06dd42709bd031e009959f004a1f5204ec1431a4101b6036813881370ab4740406d81de0d84014839500263cdc3ea88350c5a0224042806d018e0872036c639129647e412f84b880373c7479183b51e35004e00d801307d2026a022c89b02120c7c8ce80ab14a5006e03682d500da0b4400d801300da08ec11b83d70c3e0fb415883e900521abc03f8025203600ae084810d1ea9006e009858d00da1b3c11d823707da0ac41f48029003601fc0228e991a86027401588df1d2a0f0ca9180db023e43a44b192fc81b70f0c36785ef05f6551c353826b0009027600983e900fe01b41f680291122406c107898513062f54220401b80260f5c1f48029003502060cc88ac80db004c11d83ed05620fa403f809d11f601b40408309059a0dbc06d8103183a1ddc1b54103907e04fc31140db951620fc550408186121102036c01307d201b41eb802901b61f7c37e808106fe397c76783c5043610a421187dd10523b2206dc38b0101027600983e9027601fc1eb823b07da0ac401487df1b9a0204a63838b013a0f144a7409d8aa2230c22b87508103004c1eb83e900521bf43ef806d219e0f14a6b842908461f7422288291cca38d47e8406d80260fa41f683d707b60ac401482370b4e38bc0a783fb0086378c00983e900fe0fb4014802b01020cfc03691f1061222dc567408180260e8c833404580260f5c1f480291c5d004e0228013046e0c24183823b05620e6416582d5010202740148945089200a408180db020e1e1c38687b9022a1ef45318a6117b2290a08ad2e1149a2a6c55881bf09b9041e6fd83250d722b4206dc0db1491040e0818107022a18bc8ea8b1a822b4b8408a87bb0e1e0a440f28578820f2b5c8ea86e4820706b419187830f0e1f1c38687b902064b8414885b50be216ec9b787a48207040c08488eb0d0d040e46f80ab0be61544327409d846e011404e80e58112021444c80e4813b02741cc823b00260c1c18483f3020608dc02282cb01020b5414088df1d2603fc45b87b3047e22cc07d8107015623e2083c8f30c7a045434c40fb86de138c95b84d525ce1f84055874d0c5e1b946e4857881cb039449e409d873208ec009830706120fcc0818237008a0b2c0408281091a2b14217841f013a03ec6da404581364a84022410382120c7c0af8a531642146459d40458272004c04d837904c6040c20a80448207005495788b0808b026c1f9823b046e004c18480ef00de01ac36e827f1c25004e0228013013700a409c4045820e08dc04d81030026011400a839506f222c47148d0c820714dc94a4045820e0e5403783f3008a004c11b823b0136169c34f8089010a22640fd81270ebe182c4a5830d115a05643e08731091a38a4081831f2192057e95b8a4902bb04fc59341279c52087408490e5063e4adc35e884d149104360848061113602ac3354107802604e204dc0450476169c0a88ce1053e0d4c23e81ce808b004c2c8401b9c5e04ea009c237003623ec0918013239606dc0d3809b131e0eaa009c23b003623ec0918013056201141d4817b0756554470d84f909e2026c25e893d0352070c083810d091a12e4341897f05f60a7412d85690f663ad447a877703a9043647d82b102a20a74177901b0bb60424170926f215d041e00d88fb008a05ec30d8150808b08ec00d8107021a194c47d801302a2186c30c815d031a04c425583792446073c21391b5008a049c6da810882bb006c47d81070ca6054430c810d0d92048c6ee85ed074e04d44848c5d126d049e5e58e9311224f4c4c1410d8d9219244a241078476006c47d830d19d6197c14e815081f705b449b401b84760b4400d80fb020e0c34675865f1a7a009408680ff087e258a086c6cf005225140e185a5234d041e1ac80fb8476006c16886cf075205ec1d5955119c213e42788501004605644b1860f061a23dc012899280370c2c8e5807f036e05dc01283530312263c1d49551021a10c2009c23b046e3bf44c2818f01020a64675801309f20f44031830d02ea44ca009c2371dfa020414c8ceb031e261411d8667075a08d4009801b0136069c07d81c3061a0b044a240e3841e3c3478183011e11038652680ab0d0d02060fc915b03ed01ae5fd804f150a138c42640618f9e20fc2e9402b9bda446c0fb40298b3a1f2c176806b008200ac030801501063cdc87388b11f16222401483c3220a2524743813b0fde169c13c4061847600ac1b0812705da01ac02080e300c2038459082370101038603782370102226c3e783630439020671494190101031e1068d94810308344ae406180de0bb40158361024e038c03081d101020b1422e86c506de135c3f687890fce)) (q (ReplayFast.packedGroup 6 0x50408485750de10ab60a085810d6a1f3c52480b7035602ac90c40e1ab3e0f9cac486630216129407084150282160415682af1602117c40a82b315dd0abe8f08140855b05045248bd1163d03860708412854f248c0a0401180220f4a152c01107e90a7e008893e8223004408841f3802207ca108c0110421007e008801e80ab004402a428b80221d0213ec0110b450506008814084e30044455426d802225ca135c0110cfd097e008833684b70044692423f8022249a11dc0110ee908de00894d4846b004444e40c980220322103c0111249039e00880e6818b00440624203802213fa0efc01103bd07ee00888f083f3004446e41f780220cba0fac01117e907be00888a083cb004483e41d580223fca0dfc01110d106ee0088db883530044a6f41a780220e320d1c01110c9066e0088406832f004436c418f802229e20c6c011172506260088b9c830f00445e0417b802230a20bbc01117e505d60088c8682db0044649415f80222b1a0acc01117f1054600885de829f00442ee414d8022175a09dc0110abd04ae0088a94825300445f341278022311a08fc01117a5046e0088c40822b00446034107802230ea081c011171103fe008855481f7004429340ef8022140a076c01117b5038e0088b8281b7004453340cb80222db2063c011194102fe0088bf681370044619407f80220ffa03cc011019501de0088c4880db00445c5406380221222030c011179d01660088b80809b00441e34045802204a201ec011107a04a2016c5090ade0b7a015c0b501623802014c24104e24192009d2072321004601e806d002209ec140802d005200ac00988df1d2a0ef40028d69040623fc437403d805a00a4009802b00da004445d82cb040d00b60158013005a040c6ca8205007a006c00983e900da00441f9802d020620d42d382cb26fe09e411480cd127a103c71b403d8056004c016806d0022040c6ca820505961e6c42d88cb212d00b60158013005a237c74a83bd1d1900b6015806d00220fa416a83f3005a0b2c11d8045060e0134655803d118608dc07d836903f100f6008806d060e00b416a83f3009a32ac009802b117609ec1c78379008a00f4972404d8612004201ec42301c6392472083011c8900b61bc806d00220b2c13180130b3a00b4081803d1b2a12cc13e8cc70f36004c4bc80111b2a098c095402d805a00ac00988bb071e01342a48429002201b48f8827d002600ac45d83f306f2098c2fc8427090a2b14463820f0b66549c02c404d80560114009862510de20b410780791e2900f60228013020600c63128504805b0c1c008402b80da004416a823b0562087401583e907e604240168307021900b6030802d16761304590402d8d7a20fc71280b7163500ae016806d00fe00a400882d504760114009828b007a0fb4015838b006100f60088045005200b403682d5043a116c03f894501da11244aa90ed109d00b6036807f00220b5410e823b056220dc3038b1914960fb435f80ab097e2ca2015c429008a004c157401180da08ec015802d0a42004c214803d103633e40148d53084e251494c91f1002247142c683e5090a169c88683750cf22b14026403d80da00ac0168521002600f42f7867911f6225c0a8403d805600b421485a907e608ec009830d250e2b1401e8395009b0dbc03682b11d260c7c08d815f164100f6036823b005600b42908237085216a4186804d05a21b3c30f83f306f2004c9438ac5084e0ac49bf9419007a3d5408680450026231c1078edd0dfe0c04766404d8816400c2fe8cf111aa344494a91f0805b08dc009806d005a22ec4bc802907e60fa46ca82050b4a169c0428089106a2f2c015823b0d060134494807702c20be4a22806311c609a41af4063a6fe018c168900280ef01b400990e90e2a0a92026c131019a0b74874402d805601b411d80450562004c41a912d1b2a1694016806f00520e4c1bc83f312f201844fa82690d06013447d821d1b9a10943ab80cd015e2484451800e809b0b444b1865b1a1a340a016c0131b2a2f2c2ce8033051600b430f80da805b004c0dc859d17960a2c01983fd005601b411d82b111f622541fd812307e6043400d80130b4a20d4036898705421384a73402b808a004c03b802b005a22ec1a28504805b01b411d8077008a00ac44a88fb018e004c01685a7013600c402680bf10de0ef41bd40bf8026026c102804500da18947d9833104d608dc37f803d1ca9013671f8e5105321894ae983308063011403682b1043a04343128e50805b01b4022802b005a0e3c1c583fa805b00c4036823b00ee0114015889511f6031c009885d0716082c10783fb0df60a8414c81510c7e03bc026802d0c4a21bc03cc3bd20c900b611d80450b3a230c11b802c809b223c25b402d805a0e2c02685290aa61fec40091930df220449cd8079087a02ac54b8a690d8a02fa077c34104420cc2018c06d047601dc022802b112a031c158859d043a043449883410716189401883fb071e374c7ac402b818e01dc036823b008a0ac436782d1159a03bc0128f3b020e0e2c07f802b071e20da083c06d056208dc6f6901b02120434726402b80ee031c07780251e76187c036823b056200ac07fc6cf0c6a01b480d8237130903be02295c300da08ec15880130b3a22ec0198bcb0a0a06e4145878f106e0ff44c38fa8818f) (q (ReplayFast.packedGroup 6 0x6260049589031905360a68009003e20f406785af038602f443a86f50471053640283310a9a053203ec0cf0013062403e82590b5e00240da830301790626004818900fa09642d782250eba160c18582a284b301f40c48009035e096405e82330eba160c18282a38ab621d212cc00900fa0a8c1538259107d0a9e03e816111cd0a8e03e8009253a21d41ac894708ed09667058804844b002411980bd036a01f4185818910ea0be443c80a78c8a1dca03ec25903360c0c053807d0012062418280bb14f9029e12c807d060a2daa03ec25900fa0624004830314b6127c17880a716c101f6181807d016a06242c18a450a9e0a8c5388753105e46c42a6820914da0cc4167823e80fb00240d981890b06127c9968d7b0fe237dc3f092c50a1a1d343b888a9114a0894417852b009601f40e0837912460e2c1c183890da60b5c02a890d06a2449a151c18900121fa492983050c39096615382a3091a030c12c42a785460624198854d0211096615380090546123424d816104b20022153c61d0547002411991c90179029e92987e3102e470c3f0877103661b049679375245a474c9af80a701e6229a12cca7d0b520aea056c071015906260048259017a0c140c480ec850702ac3654189829a0bc41818189254a063a12cc009050603b493d87870fd20962141c009256e1274185818e84b305340d9872481ef03dcabe411f881a1e8c1cf40098012011443080bd023e0964158828317ae1d6453b8af10216382a141c0bd10c206c408f86c306521e1c386825905620c2c1938a768013096408f886105060c0c53b830517ae1ad415182f1173608cc322814316ce00241608b908547047c14d8af0850721840d5830314ed0966578828305460962141c11f10c22bc41538045017a23943c387b905060d541c78d77177e0f5c45d428390c2047c57880bd11ca1e1c386877f0e9a0b1c5b387830ece1b0c16d891f177e24640f1828305350b6e430811f15e202f447287830ece0b6a141c28304b10b6e12c811f0a9a082c198828385a2254c1418b90858f160c3c5820b105d0a9e12c82a705462bc2153c25900de011408f8861017a1b0c2729583025e022404280af0e861f42151c11f05ae0a6e2a6833085074d545e3425983ba04e40178015070a2eda11fc02f027108e611c8476838f20f47058af6803f0b5c00f869f092d007e41e86d705ae33dc12c82ff12ce071c1f382f1046608fc1819589091a37b437a8e29003e0fdc0a08575162d096617f81c70dea1b5c16b9589107a08cc178853326c60a0c12c8e29003d096611982d7038e1b5c14195890dea4d8c371883d05e2096469183f7059a09f42ba821085070b5c870863884fb15743564273923209f2122c1ed00962642072c571075224bc07242278aa20a9a0ffc983078a501a0cfc19f0535027e0c98c4b09ce049c0ff8a97013e4b445b9409f8326312c2738127013e310c0ff8a97265a1f8c3d3849f032e26340b580ab079630241cc865f05ea33ac03c805329820c6c48c41ff824e027c0c98c4b18861fe447087e3102e126c17c82c71811064e04f8c4306162a5c17d81270d82139c49d8c08813f033c54b809f1812049c273816b107a312a04fc2fb024e312c27382f9152e06ac05585bd03be0f9c61540098b0602d418b82270011022e1ca8215005e022c139802907860912045c393072a08540c98639066221741bc808b09663de47c28eeb06961e347b9918f05dd022e1ca8215032618e4198885d06f2027c81e808b03fd027e1ca8215032618e4198885d06f2022c0ff8003207640c438987170a521b8440f877a81170a0ca8b898b086a058404483131a5a24dc184808b013e070c3f94215805e08541bc83950c5a090410686270dbe44fa10ac487005f00bc1bc82f701233cfc041806f002a4d3c3ca87370f1a463c68687eb255e42ac3f7837b04c60fdc04882a305b60bc416e8214854703f49d182a31046128c186402f802a0bdc1bc934f0f2a1cdc041834707861fac95788c51e8209a42b28f2901fa170c17b8379002a4abc131934f0f1a463c2c285950336208c01742f7802a0d1c45842ef9c0e0bfc16e42e1802a14449258082811734b41898431111a55f437b808b013d0b7e7f78209076109c629f8728822714540894235826608d42a88270859b0b3416f82e100fd0bb60d8927906450bae1158229241e183441d42e1825e1b44ac482e1009a246439e846f04f10b8616b958922ee004216fc2cd03860154099844900fe0134717860112310b3636881c30dc60d444f68055019e04cc356895d0d220dc41378875015629f2099c2bb18da04cc61182df05c256241668bf085bf04cc6118617042223943c3870d05be0aec63680cf064e2a9a16fc2df05c331cc48e821085bf04cc611861705620aec63680cf154e06acacf848d0eed0b7610f819a8267084459a813305ae1534639413385fe2ef459a82bb18da185c108813310c62fc462f8609056a047411985cf16f90b3615c8b3485830b4430884968577133402242af8a9a1722070c94b02120384593810b05764adc15742bb81c2042c1f3894b0b422d0405b8a5902822c9c36185a101564dda159c23103350abe0a0836f0ba62c845298b5901861234938928081c3042c07082af14910386070929d027e1f3a070c0e116420abe08580e106de) (ReplayFast.packedGroup 6 0xf2c1e6868f0afa15fc2a293f5023e111a085c0bf013601bc04e800f1532027c05e40bf815202740dd80bf00ee12c434e8372817f027409f80a6815302a40cd40bd80ee12c45ba919926ad02a604d806f013a06ec011801b01520dbc05984d70fce203c71580ab02562a646518575151a458c0128d850fa902ce05385728153026c037809f82a6008c00d810b01924a2401282d1292a4a6411880791b0a47fa04dc09d017a003c00d809f0336009c4c7837903764ab40d9812b151a2a641ab80d1016638ac2ba8ca90a8a02a404d839907ae3c2c9fa914e817b027c2588573013a0be43e48645029e15d4711409f813e029e258814f23ba027204fc09d0376213204ec01b001e046c04e854f1839027600d809d09d2008c04f8c27016e029c62280c305f61234602814301561c7a04fc09f0012027400d8023001e1aa461880a7188a0cd406182fb17ca301415a823d0519029e00d809d09d2046c050c6b50aea128405f409f882a008a04ec01b048d026e2cc873d03f20e4c0dc40238046006c04d8c43013e1fe461e809d2572312a04ec1930137029c0114061803601e2011c01b029e046c011806f00c204ac04d813f00ed026e011806f00c204ac00d81270352046c0a782fb12760452030c3071129008e013801b0236053c09380230136116415587e3102e0184095830b00ee16a417c898f060e123476d920100110186093801b023606a4426814e8047009c00d81270352046c0078125004608fc41181a3058604ac30d954d260a0024129817b013a0182011c0270036049c0d4811b029e008c426812a8047066c09295dd0caa06dc044808512261d0c011841b01a208b41d591c50bf60282030c14f016e4c146e6919f020e0d54202844b09260f543f04027808a006e007801b0a9e009a00dc0270036077c0678a8b107a04cc31181c30dea306c20b852e804f006c0ef80271062041a013c0cf0256051441e80770932053c0d5800f0036084403a84ac8037033c00d8061107a003c1f3802700ce15346258c3d09ce06346154027829e04ac03b817b020e009c3eb870b0521006eacf802507ce4d8c030883d0036019c055814f096218bc05e841880cf04ac54c8a8d017a2a4200dc061025a4d8cacf811d001e562426d86d10fb2019c469801b040a3652033c7d90b360eac1d480670b26066a08ec83d0ba2063cac481a1015607540e3809b02f604a40838315023a1c9a0eac1ab186e30b45f58c3f016e0c5408e82f2838f06ac05585bd0d6a24d461241a1829e12c431782490831063e0958a99151a0924548416b841e2242030c06103861bd404f80a78a9a003a030c1c3019e20f40a7812b00ee02ac25084a50dea027c1f3817b016e0184301811480c302dc250928707320a4447582f50e0e20e400487b108124802007c0a71642033c08480a7164220f45938141001e1f3c524816b16160bd40308008831b190c0d04187860e0022053c141001e029c17c82f505f629240048b270bb235fa053cb0b02821f3c0d981870616029c5934187961605043e7800f0d7624ec524415d8612002205ec0bd1945003e00782bb001e061c58e821d0f9e050407082b105a20b5457d800902ba29240db82f90192015458594c90ed61fa48fd925282bb087407082d500120b4457d82b10f9e003c0c38b1d02ba1f3c0a080c3091a13dc929400f801e2c8441e8b27031e0f9c0c6418f830e2c7410e8b212b122bec304811d2b3e123441e8b270f9e003c524814100fe02ac2ba8939123207bc0f1839907961ea43d787670e1e0a5c7989182830f08744a995a7030e003c59081c32b12567c02a957d05aa00243e0818f163210944d1418f907a2c9c1b3818d855a2c6a0c3c21d12a60d54ad38125086e1f3c0a084cd0d8206cc15d8367163602dc2c082e51b8201bc24691f301862d120bfc61f044d05de68d827c82eb0fbc5d9414d87120e2c7a641499d960e2c46d4029805240b40a4912281db538431b40bf882e204c41c927e817b0d0c40940a38e3a01f617f800880c323ac2ba883908a9005e67b848d00c233dc24680ab11d61dac00b81770c0a0af40c2817f0e3d005e67b848d11d61dac05586d7003e01bc05b871f02fe051400b81f50c920af405f4061803e20f40308c89015602dc38f81452a063292030c01f00c205d405580b70e3e0514a8180c680c31ad40d5801f015615d42de83192a06320a004c009029a03b4067818f0356028c0c383e70422018403a814080c303b4004814d019e063c03e80bd0dae192403081450156485424681ab24cd028e07680a3001201f405e86d7029a0f3c11d8cf7031e12940558061004e1f5c38592f481db03b4051807d017a0534004823315a624cc9688a4481db002403e80bd003e0a6a051c00900fa02f400f8331107a03b42a68af680fb028c0a68009107a071c198818d00fa56241f38b97178a205415c8af6838f187c051814d001220f40c6807d038e20541f38bc480fb063400480a300fa07542ba822507ce29ca112c8cf029907560c687590299063603e814d001220f4076818f0f6a20ca0c4c6450591028e0048189064220f40514189831a08440ea814d03620024067959f0312063c24682b90eed07560a68075001220f407681b10662382c4908181019e1a140c7418d83aa002441e80cf059a05343ac854f14e1)))) (q (q (ReplayFast.packedGroup 6 0x2441e806d0b4207ec2ec8cd880db050441e80b503564b440558b4101be1c1c3d88cc12a062d4a00bc09f002e01b40cd830300ea03bc8ee87bc80eb066c178830300da005c24d813f14ba0f7406d401780da066c00b801f0d32038c18180a114c9005e0368017020616d45c280cf014229a2036c01700ea01b40548b8d107a2e12054c07500da066c00f80b080eb02a40cd406d83360c140cd806d0d820c0c0be8a6a80b327b400440178a9a0164037819b01de01d4108830301b602cc07183e72222005a059c0ef03360c0c06d805900de1af40d9849d050613540c287e50ece44440658605057901660cd80590a9a03bc07186bd109a0c0c06d40b1860a2e1a054c3050dd1016605680090162176441e80a90336033c2a680ef01b602ac707950300b102c641e854d00d902b617f819a81531aec359806c814f0ec410682de8147048c0e08136813f066c04f8add014624cc52140a3813e2b74051800f003e209c0d58161107a2b8c0a083a50b7a2b6c03983e715b1028e4138141013e2b7441e875915c5027e0cd830515c60c0c52180a305e22b5204ec4c903b9026e1088c21154a0624607407380e60274224809d024a01cc0bf883d06f201bc04d819b001e097c04f886305620b2c42280a9182208c43529318813f01cc04e809b00de05fc0e180cf107a218c007825f043a382c18691c505b2101404f80a91add027e1bc8ceb124608d40df852d018d0276039883d013a003c12f809f05620c943bf87710f061d9c0cd817f0386033c1bc8065014e480c09a916f0dfa098c17a929f0502045c3ee8be127162aec2d685ab05c60a545ef40a786f205fc04e819b00ca01cc04f82b1107a003c12f80cf00de1f2c04680a9127a029c425891900fd02a60579583124603fa053c83d06f201fc39e862b0502102c1cd830c813f02740cd817f043a01cc1bc921b027204842a3806512ba0834356409d82fe0874039837904660cac17886d70386033c41e95030272128c45a8533008238a204dc32b10c5021e07f85590c5211cc8ed40778ab218a42c3844c80e70de4022407186b64502033c37b1cd209d4740406184820402013c91907b1008e00781d1030d006e21491b4801f027403081b3001e01c400d8c3f020e156c34587728037027403081b3001e06ec038890b09aa1f843b88023082a002400d8077027e04ac17c81b7022a368498f81288037027403081b3001e06ec038890b09aa1f8c3d380230036009c1a38055033606440db805303f20e647c883c90aea49d2013c061013a003c0dd80711216009c011801b010e12e403980670e9e2a62033c13f0cfa019a043c1b3037613543f188170fc21f4c17c80c908621014a57882b181501c6030809d001e06ec4c78e2b00e204fc055828300ee060493b4071836638ac0384073836606ec71584d50fce1c2c037918300e304ac54c85750ab61a2c959406180c21064007898f01650186030809d00e215cc039862308ae13b40db80f680e701c42b9800f0962008c0a7825b00120be40db87c91b4217a42bc4071814e003e04e80230616003c2b982fb0f920d6420c864d029e17bc143840500721eaa007c02306160274007807106b2041a038c9b10d8205f2007c0230616027400d800f06de0c2417d800900e204ac08a849311d61de498f8335025101c636080c311de123492987e1258a1dc43d88cc10e9e2a1c52f8a8d263e16645d28a7e80c3006c038802306160dbc04e8061029e513c18482fb0fc200243e4877106b21064885931f048648d42bc4061803601c4011830b06de021c04e80610cc6123c26887e10fce1dc438580df015601ca043c06108ce008c038801b06160dbc331809d0302479426887e10fc61dc48e1817100e70e7417d8a87263e0cd453f406180c2006c038802306160dbc04e800f010e132c2f786630136194cabf848d09a21f943f387670e16037c05580728137132c0838c1b26ae0c2417d86a9066a1f940048c03185e224c5f14087804601c400d830b06de02740078181010e041c54886c12261021e26585ef0cc6194cabf848d09a21f943f18767238605c4039ca8b073a0bec3548335150e2a3c53f82b5299101c6054809d00e201cc043809b020e30fc54886930302035c445409b83760a0c5484087810e01dc04e81bb003601cc1b7807119fe134c3f087d30256026c5dd4087813e02a404e81bb003601cc1b7807119fe134c3f087b1015a35dc61682bb01620f5c1c784b9010d02c625c914c815b003c04e80bd00e62a640dd801b06de01c467f84d30fce1c2c05480ad0fc21ec46608355129a06ec616873d073221c4323864b0a8a15042a78704815312c40a7809f813a006c039807119fe12e42ba916280e702740dd801b00e2027c24884cf0fc6205c2588419105601ca04fc073004e01c404e800f26ae1f843d887d3015202f461f890b198230b40588399013d02c699d82f9181502a6039809d0366156c2ba868b1c45027e39e838f0fa901ce038809d00ee041c0f2807301370e6400d80790336014c06881f90fa901ce04e814f03664d6c3f087d326760be408a4071813a0aec04d806f017e01c42b9809f033501c60cd809b001e01c4039809d0366042c05f80a906f201bc011809f025622149ab83730fca1f8c0c280b1016e1f1c3d38a8d0d5238ac54785750ab6) (ReplayFast.packedGroup 6 0x3a00acef3051e3e3a005c0151096003400582a50282087403986bb00ab181c158806f06560044007891f1651002e00a884b004e0024006800b04ca09bc120805500520d341fb92271dde3eb46cd837f0fe9015600a8d2d1096015465881c1056500a618282f1014601cc2284015801a01bc00a802900e6016a02ec60702820ac40698837107a12d202dc60705620cac00780d30db6292a020cd0d008100a6259800d179645d43968015011a0b44069805b0ba218cc2f780990051016e00a80270012003404a80519346013668681568083003410e8141004e00240ab853d0656066c16c84fd043e0a140f5889f211100a616b800f0562013401380b10f02205c168800d028204bc098806f03960bac186827319d60144166959f091a23f412580930c82158459688c104e100562598027001200341898d2d179645d439a87930082011441e81c30dee21cc00a94e107ee01cc1364015804e00241208029013a005417083c3077d01060068313004e252c31c8cb123f2010402281c3019e1b4412786f70a36097445640418c72252c004830305e2161424b8177003e34fa013c027001a010403a808501120b2c1ca839300b601e441e805d00630b5410e828100620a0403782b105a6003c0848075010a02241bc812f02621a6c44c83ab126e24f456780af08e20bb40fd807080bb0214044812f02621f545a1869b11320eac49b8471159d016e068873d127a413c43b4041804e0b4c16a80d3001e003410e82b100de01cc52586070d9a2152013c04105fe20f4013823f001a033c0e1929f028203840078a85009e1d646a54041804e0e540204023804601461b781108083009c00682ff01c20de411f821504c608740a085f90dbe18b446c8d50807f27b417f80a90015009e022800d04c607a439a879305fe066c03f891900be147403980a905c10036013808d00ba00340208083107a033c0e1803f061a0c4c696886300f621cc283842c807f098c006805b002a33b439a879303ba00fc0284083804e011203dc009001a016c0418269002a009c046805d033635d404885250d0201ea048c3f707863ca203dc00d004e016c00a81dd070a084409985750121016e02e8027001e0afc00484150151009e02d800d82620174020819b001a0b2c16a828106120bd4013805f04aa14c48d0920f045224f403d808d12d101ee49e805f0112056c8f1807b03ee136421a402780ba003413182d500e6010414092af001e0c2412f827b0336087c09e836d0166362a006c00d00ba0104013809705b204c405a8ce31ade53b205ac19b012e13f448c82d9053a02246db822d04ae04142188671019e01e204bc19b05a21f04a65865b127a08b44b18430804f00340208095004e003402e804109fa025c05a4027801a01040138095012f01cc1088eaf0aea04ca04ac08d05a253849094027811a0034004813100de009c16894e104ba532c1bd84fb08d209d40fe83a0804f0174046800d0012066c09882b1001e01040e5807309fa0aa411b82111232407c1d0878104ea205c074944501fa0be417390030266081c0b1824b0cda12342b3864108562bfa006c00900820254098800d1b4201cc04b82110012009c2e881d700ba010425982b1001e017c2c481330a9a15042e4895f030602dc2ba81cb13ca39cc1a585670c82490a05bc211016e15d47d040b784d215d4851409780120034013805d03360104047809593ba21441e1800504d25512047c0850b1208a449e80cd02aa0c32013c1311b4201cc0eb805d0336087c02084b3025e0ac4007815709d60d2c1f8878d0aca463c8c28e070432023c04a8097010a24dc013822919cd009e142821f03a6009c0f88d8c812f01bc11b821101b20aba006c00903ae01740cd821f008212cc158800f00de0b6430f800d02ae13ac46d83f10aca025c05b821106961b0c751878d0f221e0c8c787cd0ece381c10b821908c60254a6480d90be902de02089a2812f159430f831100de0de41a583b50f1a1e448c787cd1c0e085c10c846508c6023c04b8095036a1b148b5893701b21e0c3c387670efa062ca64843b086a10c4246841f08d6172a006c05d001a029e16c80c9011217bc319819b025e04c418682eb00221d94350892b084a04c4ab88078801b017416c85ef0c66066c09781310082029c29891a104520bac49e8173001a10b2053c05d0137004403f405d86560174046807d04c60814106808304ea09a4051809b0952420a04dc07d04c6028c02e808d01365134907409b8466131a02ec32b00b7083411f404180820d1c195820d002901060208347001e0e548d6884b00ba016c0cd8231043e029c2bd801502620a94039809b04c60b6406a86aa8137003c108823700120a0413d830705ea0c242a6810f0a2602cc04d8132816b081483540b3801e15948ec8c5b2a7604643f580f30b621cb43998e6b231e202410b88412a3d029e15882bf1b0636648ec80a681630c8c751828a815301cc0e440a18466005a04fc23300d901d60cd806d860601b400b81410b060c1403a809f0ffe0c3c52c409f80da0c1403a8017035e05042c1809f0ab6168204fc0bb028101d600b85d302822d6418192d114a501b636b801f107a005c067921507ce0bfc2468141043a475c004806d14b2217c2ba85d9101a205c339406d8282007c10e86bb05fe)) (q (ReplayFast.packedGroup 6 0x80a021c0011efa412c9e290508057000482e901d12b23e12009c00104160f14002801d09b20d4c1be87b300264f147b8401d8002416c83193c51f05005605582b70dde07d415e80fa801b00048b78e3d04263a047388e531cde39dc0e6800b80ae03cc19c8902800f45dc80a400380023bac78a8f03278a3c3a000c00d0656066c003821f00560024005916f0a260784396918f05aa01cc00a802b00120b54003832b05020ac4000800b22de144c0f0873310121cd438b800f00120c1c00e80430006107425d804b110e0a4c2ba815e8087003c05887870e1a496410780512306230c2a68150800300ac004800b05aa01cc003832b0336087c8b7851303c21cb48c7804904561cd438b82b1060e003c058877f06220c240e18135022e010c10881330aea10740b39561000603c400080ab014a03040d6822e8087001c004800b22de0a0428981e10e5a463c02491f103861a8c0e1800b22de144c0f0872d231e1ccc404834f117e0d94005820f00a2017c70383c51d4100e618692cb182a0202015c02b000e019c2e8801d00164a648f880390bde48d402180cf01920112021c32b0336003c13182b1003a002c18688ad19d618fc350823122ee016c1cb813303b223f201cc00b000e019c01592990656066c131801d05b22254901812325960a7c15081c521d2002c0b5402b800e098c03384270a420cac0cd81d7003a002c214929923e23cec01981cf004e0b642f7830d158a196474990af0a72083c10d85b304d23ac2013c32b02464b2c14f81f30542196433840078016001c013800905960b541698073033601741cb917700164a6411889190b2e014c0e18068804f098c013800b065600ac44a80c901a500ae195800b008600e48f8801d005600cc0e18449117e43144ca805c80570cac00e800b008a01e41cb923b07ae16248748834800f001c0048281000e002400582d3060e066c10f814105aa087435d800f00e60b2c158851303b60c2417a872d0e663a8c8c788090f061dfc3b3804700be22bc0fd958300563a942408e56800f001c03a823300da018203ac00704c6002c8f892990336003c1a381410562007400584291d463cec3c380330f5a014c0fc8109021a0e641e4400782820ac400e800b09d6144c0a494430656167c4ad873927a614ec1f8800f1b261cb400381788093002c03a404781720c4410e93d3197a011c02481b1269608bc57c8143148d01d63738e951c0e237a033c01d0016083ca214061a1c2011202fc01d00160dec7348eb327663b8a028c01d0016394471d8e412766392a025c0051ddd00e6004801d001600e4025805f0786014202fc01d00161c6a01cc03900122f2c482800b22e245d439a8793003a3cb41c392fe8073002400e814d0071016e00e800b0349014671d82691c81012e00e800b28ed00e6004801d0a7651fa019c83d0b6e4852013c051003b00cc013801d0b0a002c0198027003a0ccc0cf8134803b009c0198009003a0cac0304027804e170c00e8521033605bc019800b069a10a409c80fd12c60ecc174823111ae0c32013c00d0066066c01c829904e60a1410f801d0016009c00982d12406016c4a24027801645bc0068033033600e414c8285043e0ac40048275004e519c16887332406087440485d50bb203e402580c4807300743e0803905b1016e1bc800b22de519c3968735230a1be41c7805f028e07ac74b404b84ea0de4005916f28ce1cb4397918f230a1b84025805b1c0e019c31282611f11019e73281ed1f29017e29d93ff2129016e13a800b00ce3e641448fe4809b0c340db8d6a8097002c92f917b1dd900ce13d800c804f002c0134015a55e002c1078014804f083c3a2401d804e003413f800b065600cc1cb91cd04e600749018078803b0034013832b001600cc1cb91cd04e6066c2e1827f0c6618c402580990cb642e400e85c506ed012e013800d0656002c0198397239a09cc0cd863301fa09fc4b68d5d009900ce006832b004e09fc0058033008313f49018273128900ce006832b0336009c2e1827f001600cc32d931b12c604d42cc81c3128900ce006802706560a6413986310c66066c07e827f12da3574111830d037a2512013c033001a009c13d80090082083c68640338066009a020c00b00ce0f0c92f4033801605d41e18942804f0034019827b0012083c0134033801a09ec0048027006614ec02088590861010684682751f1d00ce006827b0012002c019813d22ea1cb48c2802700b6473402082751e9e42340258701050a1f0489c833d01ea1184858404184f6002402d91cd001600cc09e91750e5a009c4c084bb00823e3a02dc00b108501068c2827b009614ac38082850f823f1c0a58f9e804f002c72e82751d8d00567218ec51c0e3a6a006c1390017002c1ca800d00b60504195819b043e002c044813106f2009c00484b30082023c5e5827322ea1cb48c28015043a0b64142805f0a7a07ac6868f2c80bf03f42e181951b6e095c026c30d034e53ca00ac05b0656066c00680270016010404783790012187c16885ef01920c340aa893d045a258c32d8d0d00be09a400a404180b60034259800b06f2009c09e91750e5a4614026804105a2484a026c00d00160de4013804d0011016e005823f004e0024006805b00160034038c09f01c1017e795828f20dd016e03a81d10466) (q (ReplayFast.packedGroup 6 0x18e436886770035002e1708011001a3a3c0094005801600c40028035011600bc019802d0146009c00e87c504ce08244714035800a04e2019c07d001500c6050800a805b087c036402984c600a2004c03f001100ae13180ec804f098c2c2401780ca005a012c2631159008e13190d68043413c00b401d843e4dfa000c00112b9006e2f5800880334a7c00440158462005a009c0011e090046000902c801b0004802400b800e000c017800b0012003400782bf00e100360058009000e000c01781d1001d002e001800713da022c13f800f060e0c2412f800d005e0c241ca806f001e0c1c1b78011004601ac5ca800b097217ec075401184d61e1c38687e9058a021c06e8cab256e230a006c00f005e01bc0e1929f009e2a143669566801700040ff891a800f04e4001c0050016000c000807305a20a944ae917705ae026a001c00501a60cac009800b000a000c00382d104c6066c0978131001a18cc175809a801b0a94168800c800f0004005800304c60b640028211001e1b0c15883250f061cfc099819b025e01bc003803903c6084c02e40078002084400786c305620c943c3870d0f061d840378263048613f413b80110bb2001a009c0050079002e19580050016033c022400d84c610c43e080188017000400582b1001e02c43c088170f061d840cd80050006098c8f883eb042200342e882770486004c2f7896d12c604cc186863f0cbe47dc246803311d9004e2e88211253247c4158800f01621e0440b819b24060b640918027259617dc14f8133061a22b40cb8dbf0c7e23b48fb400d801600140018263003210c401b804080170004158800f01621e0c3b080050006098c8f8800b0ba210a413b824300660112005d29923e200140018263001a0094061800b002500369018044800b0cac0028089026221ac0018263001a004400a81a70bc1005600080050006098c0068089025e003c03782b101621e0c3b0801b0ba209dc121801505a2029a00ac0010562003c05887830ec2174413b82430f0e1fa40cd826305b22ff49ae92cb0072079c3528615015e36dc41e85f7005a24ac20f8399084e0054176888300ee153409d81510042018a00dc0890262066c1ca82630862241c00c400d826221ac0cd853104522504047893d019a0554186897f072a10d2002c00506060032009c013033500360018263000a00740db8135049a21acaee8d9f119a22fc00680c92006006a006c24d04c64a640db813502460be4026800d09d60f0c0ab8263036e04d46cf8025112900760db81350246494416c80251e750066000801904410056000801520b900660ab83c309d5003600084831e1d0016195800d000a066c94c801392da08c2006c00304c6480c0cd8005123201e2002c32b053e0014006801d002618c44b184290ce20e5c32e8539003100768e68025072d004e000800309d608841e1802502ad003614f80050006098c27e82d924060a844bf90e8800b000c00280010186187c158832b001e02c43c1876106f2098cacf82d123e245dc1cb800b0ba2109c13b8ee120b6410c180905480170cac56688ad10b210ba002c32b0006098c16c82a109fa066c114821f053e480c8f88013000a19c401381c519d61484201800d0c250016275800b0009004e000832b0006098c8f8920305b213f4158800f01621e0c39f819b0452087c0f182130016009c290800d02ce2454830400d800207fa005c001044213ac1f88e070e921e741e18157071e3634a1083cf00f10016000916f1d06394c71e8e71022639fa001c0010012000c16a821d000a41747c08001001205042cf853d0a1a0b4c0cd821f056209ec1408309060e40641a0905f201203cc2d8862104a208048d240058012000c169800505aa08740a086bb05a604c4039800f05960ac475187830ece002c02a8afd03c646849aa8b2a80170b4c184800b00220e54018400b85a60a0416a821d03363afc11484f9127a0214044887700020d04312890120c900160048307000200248b7819b043e000c16a821d00e60b2c158827b05020c241a08005021a0ac400780b10f061d9c0cd821f121e045c00582452695002e0a08b090dde291a001c0010012000c16a807300de0ac413d8281015a0c1c17f885d043e003c05887830f0e1cfc386821303c600440058013001a059481d400d8002003400acf0f078640da009c0011bd212ec91f903c801b1894000806f05aa0ac418380b10f0e1c3400382811b2a42d4072400b80020c740058f1301d2417480e8f85201a41149d980f3006a0ce402b84611031002e000800b1e1e003478a400b80020c740e68013001a40247c09041203200ec0054013800207348078de90976411c07980350672015c481400d80de18941ca80078b92314c0d891ea800b000471e8e83115e3a047388e530e8e39ba001c009060e0bfc18480050002003c056828104f60b2c16a80031b2a01e46c2804480074a6415880b10f061d9c39f821f0892070c09a81170242001c1cb800d00060054101400585620c1c17f800f01621e0c3b3873f015a087c184828104f60b2c16a9299002601e402981f912320f5c0f1800d000600ac1e28005107e007446188b70a9a22cc0ac935502d9004e8f89299056202c43c187670e7e087c22481c3026a045c0908007001a000c01583bd000a010c00a801307ce) (ReplayFast.packedGroup 3 0xe00240008003000a0234005883d0da2033cac4801f196247e4015827905ba00540cc8024801700140224009800a001c00580cf107a01cc10880010006002417880290142028c00e8a89033a13d43f74009800a01cc00080030011002e00280730422001c0008003062634b40048303060a128c17880290142070400e8a89131206744bb8cb70f8a06bc0b492eb1221002601182dd0015000603e815d030e0004001800500b2003c03981c90266039c45e8202800301f416e800310c6001400b81c300fa34b409c801900420024000800b1b36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34577 : (runProg 6 (evenMask 217) (s34577,get4 s34577 0) p34577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R Z7187 u82 82),(R u1 Z3 1)⟩,⟨Z972,Z4853,Z972,Z972⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5653,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3023 63),Z6600,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z167 u12 12),Z4140,(R Z7341 u118 118),(R Z167 u12 12)⟩,⟨(R u94 Z1327 94),Z5117,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2341,Z5829,Z2341,Z2341⟩,⟨(R u94 Z3219 94),(R (R Z6762 u82 82) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4426,Z7654,(R u65 Z449 65)⟩,⟨(R u94 Z1538 94),(R Z5242 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2534 113),(R Z6067 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R (R Z6901 u70 70) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,Z5500,Z1827,Z1827⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3849,(R Z7228 u82 82),(R u65 Z27 65)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨Z2135,Z5715,Z2135,Z2135⟩,⟨(R u52 Z3073 52),Z6670,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z249,Z4188,(R Z7413 u85 85),Z249⟩,⟨Z1376,Z5153,Z1376,Z1376⟩,⟨(R u38 Z2368 38),Z5866,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3254 127),(R Z6789 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4492,Z7684,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1606,(R Z5264 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z6104 u74 74) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6928 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),Z4760,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5532,Z1911,Z1911⟩,⟨(R u52 Z2870 52),Z6409,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3654,(R (R (R Z7080 u74 74) u85 85) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R Z7260 u82 82) u108 108),(R u65 Z65 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4903,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2204,Z5747,Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R Z6718 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z323,(R Z4235 u84 84),Z7591,Z323⟩,⟨Z1407,Z5184,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5960 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6843 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4540,(R Z7764 u118 118),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 Z2654 52),(R (R Z6151 u74 74) u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3517,(R Z6981 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4782 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1942 38),Z5563,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2946 113),(R Z6476 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3703,(R (R Z7116 u74 74) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R (R Z7288 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z1287,Z5092,Z1287,Z1287⟩,⟨(R (R Z2264 u12 12) u42 42),Z5779,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3175,(R Z6740 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4354,Z7619,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),(R Z5220 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2511 49),(R Z6024 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z6874 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4584,(R Z7817 u118 118),Z671⟩,⟨Z1788,Z5419,Z1788,Z1788⟩,⟨(R u49 Z2705 49),(R Z6212 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3566,(R (R Z7014 u70 70) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R Z889 u22 22),Z4822,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2013 104),Z5598,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2989 u42 42),(R Z6564 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3758,(R Z7162 u74 74),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R (R (R Z7197 u82 82) u85 85) u108 108),(R u1 Z9 1)⟩,⟨(R u52 Z979 52),Z4857,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2096,Z5661,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6615,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z182 76),Z4147,(R Z7357 u108 108),(R u76 Z182 76)⟩,⟨Z1349,Z5128,Z1349,Z1349⟩,⟨Z2345,Z5837,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z6769,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z465,Z4448,Z7661,Z465⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5246 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6078 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R (R Z6908 u70 70) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),Z4714,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u52 Z1834 52),Z5506,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2834 127),(R Z6276 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R (R Z7053 u74 74) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7233 u82 82) u108 108),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),Z4891,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2179 106),Z5729,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,(R Z6676 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u38 Z260 38),(R Z4199 u84 84),(R (R Z7429 u85 85) u108 108),(R u38 Z260 38)⟩,⟨Z1389,Z5166,Z1389,Z1389⟩,⟨Z2378,Z5870,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6809,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R Z7739 u118 118),(R u79 Z551 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5269 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6120 u74 74),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3464,(R Z6959 u70 70),Z3464,Z3464⟩⟩,⟨⟨Z758,Z4766,Z758,Z758⟩,⟨(R Z1918 u102 102),Z5538,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6416,Z2912,Z2912⟩,⟨Z3674,(R Z7099 u74 74),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R Z7266 u82 82),(R u1 Z90 1)⟩,⟨Z1247,(R Z5062 u84 84),Z1247,Z1247⟩,⟨Z2229,Z5751,Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R Z6725 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4242 u84 84),Z7596,(R u79 Z340 79)⟩,⟨Z1416,Z5188,Z1416,Z1416⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z6850,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4546,Z7775,(R u15 Z632 15)⟩,⟨(R u38 Z1725 38),(R Z5301 u84 84),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u52 Z2662 52),(R (R Z6163 u74 74) u118 118),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3524,(R (R Z6996 u70 70) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z811,Z4802,Z811,Z811⟩,⟨(R (R u38 Z1946 38) u40 40),Z5574,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2955 113),Z6536,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3725,(R (R Z7132 u74 74) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R Z7297 u85 85),(R u65 Z129 65)⟩,⟨Z1296,Z5100,Z1296,Z1296⟩,⟨Z2300,Z5783,Z2300,Z2300⟩,⟨Z3194,(R (R Z6746 u74 74) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4370,(R Z7626 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1480 94),(R Z5224 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2521 49),(R (R Z6031 u70 70) u74 74),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3327,(R Z6883 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z689,Z4638,(R Z7851 u118 118),Z689⟩,⟨Z1799,Z5429,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6220 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3577,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3577,Z3577⟩⟩,⟨⟨Z936,Z4827,Z936,Z936⟩,⟨(R u104 Z2062 104),Z5606,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z2994 106),Z6572,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3762,(R (R Z7168 u74 74) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7217 u82 82),(R u65 Z19 65)⟩,⟨(R u52 Z990 52),Z4863,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R Z2105 u42 42),Z5698,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3051 127),Z6627,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4170,(R Z7365 u108 108),(R u1 Z200 1)⟩,⟨Z1361,Z5143,Z1361,Z1361⟩,⟨Z2351,Z5856,Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z6774 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4456,(R Z7673 u108 108),(R (R Z483 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5254 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z6084 u70 70) u108 108),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3412,(R (R Z6913 u70 70) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),Z4722,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,Z5517,Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6291,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,(R Z7060 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7248 u82 82),(R u1 Z38 1)⟩,⟨(R Z1181 u85 85),Z4895,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5739,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3101,(R Z6688 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z302 15),(R Z4211 u84 84),(R Z7452 u85 85),(R u15 Z302 15)⟩,⟨Z1394,Z5170,Z1394,Z1394⟩,⟨(R u106 Z2386 106),Z5890,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3264,Z6814,Z3264,Z3264⟩⟩,⟨⟨(R u76 Z608 76),Z4522,Z7744,(R u76 Z608 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5274 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2632 113),(R Z6132 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z6970 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R Z4771 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z5543,Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6436,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3680,(R (R Z7105 u74 74) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R Z7271 u82 82),(R u1 Z101 1)⟩,⟨Z1260,(R Z5068 u84 84),Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z5764,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6730 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4314,Z7601,(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),Z5192,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u40 40),Z5999,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),Z6855,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R Z7790 u108 108),(R u79 Z647 79)⟩,⟨(R u106 Z1758 106),(R Z5305 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2667 52),(R (R Z6176 u82 82) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3540,(R Z7001 u70 70),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4810,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z5579,Z1990,Z1990⟩,⟨Z2965,Z6547,Z2965,Z2965⟩,⟨Z3732,(R (R Z7140 u74 74) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z147,Z4042,(R Z7327 u108 108),Z147⟩,⟨Z1303,Z5105,Z1303,Z1303⟩,⟨Z2326,Z5787,Z2326,Z2326⟩,⟨(R Z3201 u30 30),(R Z6751 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z411 1),Z4402,Z7643,(R u1 Z411 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5231 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2526 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3347,(R (R Z6889 u70 70) u74 74),Z3347,Z3347⟩⟩,⟨⟨(R Z695 u30 30),Z4676,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1813,Z5460,Z1813,Z1813⟩,⟨Z2755,(R Z6230 u82 82),Z2755,Z2755⟩,⟨Z3589,(R (R Z7037 u74 74) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z943,Z4834,Z943,Z943⟩,⟨(R u104 Z2066 104),Z5616,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z3005 106),(R Z6583 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3767,(R Z7175 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R (R Z7222 u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),Z4867,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2112 106),Z5711,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4178,(R Z7383 u108 108),(R u1 Z213 1)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨Z2358,Z5860,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6780 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4468,(R Z7678 u108 108),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5258 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z6920 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6312 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,(R (R Z7066 u74 74) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R Z7253 u82 82),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4899,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2191,Z5743,Z2191,Z2191⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6711 u118 118),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4222 u84 84),(R Z7573 u108 108),(R u15 Z315 15)⟩,⟨Z1399,Z5180,Z1399,Z1399⟩,⟨(R Z2398 u102 102),(R Z5955 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3268 63),Z6825,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4534,Z7758,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6140 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z6976 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),(R Z4778 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z5548,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2932 49),Z6456,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,(R Z7110 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z113,Z3994,(R Z7282 u82 82),Z113⟩,⟨Z1282,(R Z5072 u84 84),Z1282,Z1282⟩,⟨Z2248,Z5775,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R Z6735 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4328,(R Z7607 u108 108),(R Z374 u24 24)⟩,⟨(R Z1442 u84 84),(R Z5212 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u104 Z2494 104),(R Z6012 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3316,Z6862,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z658 79),Z4574,(R Z7808 u108 108),(R u79 Z658 79)⟩,⟨Z1773,(R Z5309 u84 84),Z1773,Z1773⟩,⟨(R u52 Z2671 52),(R Z6196 u82 82),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3557,(R Z7008 u70 70),Z3557,Z3557⟩⟩,⟨⟨(R Z885 u22 22),Z4815,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2006 104),Z5584,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2978,Z6555,Z2978,Z2978⟩,⟨Z3739,(R Z7146 u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4123 u84 84),Z7335,(R Z163 u12 12)⟩,⟨(R Z1311 u30 30),Z5112,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2330,Z5825,Z2330,Z2330⟩,⟨(R u94 Z3210 94),(R Z6756 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u1 Z424 1),Z4410,Z7648,(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5235 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2530 113),(R Z6054 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R Z6895 u70 70) u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z4686,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,Z5470,Z1818,Z1818⟩,⟨(R Z2775 u22 22),Z6242,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,(R (R Z7043 u74 74) u82 82),Z3595,Z3595⟩⟩,⟨⟨(R Z965 u84 84),Z4838,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2076 104),Z5647,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u106 Z3010 106),(R Z6595 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3774,(R Z7182 u82 82),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R (R Z7189 u82 82) u85 85),(R u1 Z5 1)⟩,⟨Z973,Z4854,Z973,Z973⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5658,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3024 63),Z6607,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z172 76),Z4142,Z7342,(R u76 Z172 76)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5123,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2342,Z5830,Z2342,Z2342⟩,⟨(R u94 Z3222 94),(R Z6763 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R Z7655 u108 108),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5243 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2536 113),(R Z6068 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R (R Z6904 u70 70) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),Z4698,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u52 Z1828 52),Z5503,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R (R Z7049 u74 74) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7229 u82 82),(R u65 Z28 65)⟩,⟨Z1142,Z4882,Z1142,Z1142⟩,⟨(R u106 Z2167 106),Z5716,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u52 Z3079 52),Z6672,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4194 u84 84),(R (R Z7421 u85 85) u118 118),(R u38 Z251 38)⟩,⟨Z1381,Z5154,Z1381,Z1381⟩,⟨(R Z2371 u42 42),Z5867,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4494,(R Z7687 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5265 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6106 u74 74),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3458,(R (R Z6930 u70 70) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),Z4763,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5534,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z6410,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7081 u74 74) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z3883,(R Z7261 u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1235,(R Z5058 u84 84),Z1235,Z1235⟩,⟨Z2212,Z5748,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R Z6721 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4237 u84 84),(R Z7592 u108 108),(R u79 Z328 79)⟩,⟨Z1409,Z5185,Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z6844,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4542,(R Z7768 u118 118),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u52 Z2656 52),(R (R Z6152 u74 74) u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3519,(R Z6992 u70 70),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4783 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1943 38),Z5564,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2947 113),Z6477,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3704,(R Z7128 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R Z7289 u82 82),(R u65 Z126 65)⟩,⟨Z1288,Z5094,Z1288,Z1288⟩,⟨(R (R Z2266 u12 12) u42 42),Z5780,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3177,(R Z6742 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4358,(R Z7621 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R Z5221 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2515 49),Z6026,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z6876 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z676,Z4628,(R (R Z7844 u108 108) u118 118),Z676⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨(R u49 Z2706 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7015 u70 70),Z3572,Z3572⟩⟩,⟨⟨Z917,Z4823,Z917,Z917⟩,⟨Z2019,Z5603,Z2019,Z2019⟩,⟨(R Z2990 u42 42),Z6566,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3759,(R (R Z7163 u74 74) u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R (R Z7198 u82 82) u85 85),(R u1 Z15 1)⟩,⟨(R u52 Z980 52),Z4858,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2099,Z5662,Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z6616,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z185 76),Z4148,(R Z7360 u118 118),(R u76 Z185 76)⟩,⟨Z1350,Z5138,Z1350,Z1350⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6770,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z476,Z4450,(R Z7662 u108 108),Z476⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5247 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2541,(R Z6079 u70 70),Z2541,Z2541⟩,⟨Z3395,(R (R Z6909 u70 70) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4716,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u52 Z1838 52),Z5507,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u127 Z2837 127),Z6280,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R Z7055 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7234 u82 82),Z35⟩,⟨(R u88 Z1162 88),Z4892,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5730,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u52 Z3088 52),(R (R Z6682 u108 108) u118 118),(R u52 Z3088 52),(R u52 Z3088 52)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4202 u84 84),(R (R Z7432 u85 85) u118 118),(R u38 Z262 38)⟩,⟨Z1390,Z5167,Z1390,Z1390⟩,⟨(R u106 Z2380 106),Z5871,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),Z6810,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,Z7740,(R u79 Z555 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5271 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6123 u74 74),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3465,(R Z6961 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z5539,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2914 49),Z6428,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3675,(R Z7101 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3903,(R (R Z7267 u82 82) u108 108),(R u1 Z91 1)⟩,⟨Z1248,(R Z5063 u84 84),Z1248,Z1248⟩,⟨Z2230,Z5752,Z2230,Z2230⟩,⟨(R u63 Z3138 63),(R (R Z6726 u70 70) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4246 u84 84),Z7597,(R u79 Z341 79)⟩,⟨(R u76 Z1423 76),Z5189,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5992,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6851 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4548,(R Z7782 u108 108),(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),(R Z5302 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2664 52),(R Z6168 u74 74),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3525,(R Z6997 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4803,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5575,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2956 113),Z6539,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3726,(R (R Z7135 u74 74) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R (R Z7305 u85 85) u118 118),(R u65 Z130 65)⟩,⟨Z1297,Z5101,Z1297,Z1297⟩,⟨Z2317,Z5784,Z2317,Z2317⟩,⟨Z3198,(R Z6747 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4378,(R Z7628 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1483 94),(R Z5225 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2522 49),(R (R Z6032 u70 70) u74 74),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3328,(R (R (R Z6884 u70 70) u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z692 u30 30),Z4642,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1808,Z5430,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,(R (R Z7030 u70 70) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z939,Z4828,Z939,Z939⟩,⟨(R u104 Z2063 104),Z5607,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2995,Z6579,Z2995,Z2995⟩,⟨Z3763,(R Z7169 u74 74),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R Z7218 u82 82),(R u65 Z20 65)⟩,⟨(R Z991 u24 24),Z4864,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2107 u42 42),Z5703,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6654 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R Z7368 u118 118),(R u1 Z201 1)⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2352,Z5857,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z6775,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4458,Z7674,(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6087 u70 70),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3413,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z745 79),Z4726,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1851 104),Z5518,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2847 127),Z6292,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,(R Z7062 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7249 u82 82),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4896,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5740,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3110,(R Z6695 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z305 15),(R Z4212 u84 84),Z7568,(R u15 Z305 15)⟩,⟨Z1395,Z5171,Z1395,Z1395⟩,⟨(R u106 Z2387 106),Z5902,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3265 63),(R Z6816 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4524,(R Z7746 u118 118),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u88 Z1649 88),(R Z5275 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R Z6135 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z6972 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R Z4773 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z5545,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2926 49),(R Z6444 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3682,(R Z7106 u74 74),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3978,(R (R Z7278 u82 82) u108 108),(R u1 Z102 1)⟩,⟨Z1262,(R Z5069 u84 84),Z1262,Z1262⟩,⟨(R Z2238 u108 108),Z5766,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4318,(R Z7603 u118 118),Z349⟩,⟨(R u76 Z1432 76),(R Z5208 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2477,Z6007,Z2477,Z2477⟩,⟨(R u127 Z3297 127),(R Z6858 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4565,(R Z7792 u118 118),(R u79 Z648 79)⟩,⟨(R Z1761 u102 102),(R Z5306 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2668 52),(R Z6184 u82 82),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3542,(R (R Z7004 u70 70) u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4811,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),Z5581,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,Z6548,Z2966,Z2966⟩,⟨Z3733,(R Z7141 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z153,Z4046,(R Z7330 u118 118),Z153⟩,⟨Z1304,Z5107,Z1304,Z1304⟩,⟨Z2327,Z5788,Z2327,Z2327⟩,⟨(R Z3202 u30 30),(R Z6752 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z414 1),Z4404,Z7644,(R u1 Z414 1)⟩,⟨(R u94 Z1529 94),(R Z5232 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2527 113),(R Z6040 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z6891 u70 70) u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z707 94),Z4678,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u38 Z2761 38),(R Z6231 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3591,(R (R (R Z7038 u74 74) u82 82) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z961,Z4835,Z961,Z961⟩,⟨(R u104 Z2073 104),Z5629,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3006,(R Z6584 u108 108),Z3006,Z3006⟩,⟨Z3769,(R Z7176 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R Z7223 u82 82),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),Z4877,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2113 106),Z5712,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4182,(R Z7391 u108 108),(R u65 Z233 65)⟩,⟨Z1370,Z5149,Z1370,Z1370⟩,⟨(R u38 Z2362 38),Z5863,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3251 127),(R Z6783 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4470,(R (R Z7680 u108 108) u118 118),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5260 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6098 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z6922 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),Z4754,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z5528,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2855,(R Z6316 u85 85),Z2855,Z2855⟩,⟨Z3647,(R Z7067 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R (R Z7255 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4900,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2193,Z5744,Z2193,Z2193⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6713 u70 70) u74 74),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4230 u84 84),(R Z7576 u118 118),(R u15 Z317 15)⟩,⟨Z1401,Z5181,Z1401,Z1401⟩,⟨Z2401,(R Z5956 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z6828,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4536,(R Z7759 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5288 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),(R Z6147 u74 74),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3500,(R (R Z6977 u70 70) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z787 79),(R Z4779 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),Z5549,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2935,Z6460,Z2935,Z2935⟩,⟨Z3688,(R Z7112 u74 74),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R (R Z7283 u82 82) u108 108),(R u65 Z115 65)⟩,⟨Z1283,Z5088,Z1283,Z1283⟩,⟨Z2250,Z5776,Z2250,Z2250⟩,⟨(R u127 Z3164 127),(R Z6736 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4346,Z7608,(R Z375 u40 40)⟩,⟨Z1447,(R Z5214 u84 84),Z1447,Z1447⟩,⟨(R u104 Z2495 104),Z6015,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3317,(R Z6869 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),Z4576,(R (R Z7810 u108 108) u118 118),(R u79 Z659 79)⟩,⟨Z1785,(R Z5310 u84 84),Z1785,Z1785⟩,⟨(R u52 Z2672 52),(R Z6198 u82 82),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3560,(R Z7010 u70 70),Z3560,Z3560⟩⟩,⟨⟨(R Z886 u22 22),Z4818,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z2007 104),Z5585,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2986 u42 42),Z6556,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3741,(R (R Z7147 u74 74) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,Z4130,Z7337,Z164⟩,⟨(R u94 Z1315 94),Z5113,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2331,Z5826,Z2331,Z2331⟩,⟨(R u94 Z3213 94),(R Z6758 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z426 1),Z4418,(R Z7650 u118 118),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5236 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6062 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R (R Z6896 u70 70) u74 74) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨Z2806,Z6244,Z2806,Z2806⟩,⟨Z3596,(R (R Z7044 u74 74) u82 82),Z3596,Z3596⟩⟩,⟨⟨(R Z966 u84 84),Z4848,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5648,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3011 106),(R Z6596 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3793,(R (R Z7183 u82 82) u108 108),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3810,(R (R Z7190 u82 82) u85 85),(R u1 Z7 1)⟩,⟨(R u52 Z974 52),Z4855,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6611 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z176 76),Z4145,Z7353,(R u76 Z176 76)⟩,⟨Z1341,Z5125,Z1341,Z1341⟩,⟨Z2343,Z5831,Z2343,Z2343⟩,⟨(R Z3224 u118 118),(R Z6764 u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4430,(R Z7658 u118 118),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5244 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6071 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3388,(R (R Z6905 u70 70) u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u15 Z735 15),Z4708,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u52 Z1832 52),Z5504,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u63 Z2824 63),Z6270,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3617,(R (R (R Z7051 u74 74) u82 82) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7230 u82 82),(R u65 Z29 65)⟩,⟨(R Z1153 u24 24),Z4889,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2168 106),Z5727,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u52 Z3085 52),(R Z6674 u108 108),(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4197 u84 84),(R Z7422 u85 85),(R u38 Z256 38)⟩,⟨Z1382,Z5155,Z1382,Z1382⟩,⟨(R u106 Z2375 106),Z5868,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3257 127),(R Z6792 u85 85),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4498,Z7733,(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5266 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2594,(R Z6108 u74 74),Z2594,Z2594⟩,⟨Z3460,(R Z6931 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),Z4764,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z5536,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6411,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3671,(R Z7097 u74 74),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R (R Z7263 u82 82) u118 118),Z88⟩,⟨Z1236,(R Z5059 u84 84),Z1236,Z1236⟩,⟨Z2214,Z5749,Z2214,Z2214⟩,⟨(R u63 Z3128 63),(R Z6722 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4238 u84 84),Z7593,(R u79 Z334 79)⟩,⟨Z1412,Z5186,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6846 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4543,Z7770,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5299 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u52 Z2660 52),(R Z6155 u74 74),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3521,(R Z6993 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z793 79),Z4799,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),Z5565,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2952 113),Z6492,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3706,(R Z7129 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R (R Z7292 u82 82) u118 118),(R u65 Z127 65)⟩,⟨Z1290,Z5098,Z1290,Z1290⟩,⟨(R (R Z2268 u12 12) u42 42),Z5781,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3185,(R (R Z6743 u74 74) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u104 Z386 104),Z4362,Z7622,(R u104 Z386 104)⟩,⟨(R Z1471 u30 30),(R Z5222 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2516 49),Z6027,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R Z6877 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z678,Z4630,(R Z7845 u108 108),Z678⟩,⟨Z1791,Z5421,Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3574,(R (R Z7025 u70 70) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z922,Z4824,Z922,Z922⟩,⟨Z2029,Z5604,Z2029,Z2029⟩,⟨(R Z2991 u42 42),Z6567,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3760,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R (R (R Z7200 u82 82) u85 85) u118 118),(R u1 Z16 1)⟩,⟨(R u52 Z985 52),Z4860,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2102,Z5668,Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R Z6623 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4158,Z7361,(R Z190 u84 84)⟩,⟨Z1351,Z5140,Z1351,Z1351⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨(R u63 Z3240 63),Z6771,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4452,(R Z7665 u118 118),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 Z1549 94),(R Z5248 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u52 (R u49 Z2542 49) 52),(R (R Z6082 u70 70) u108 108),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3397,(R (R Z6911 u70 70) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4718,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1840 u40 40),Z5508,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6288 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7056 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R (R Z7236 u82 82) u118 118),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),Z4893,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5731,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u52 Z3091 52),(R (R Z6683 u108 108) u118 118),(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4206 u84 84),(R Z7444 u85 85),(R Z268 u22 22)⟩,⟨Z1392,Z5168,Z1392,Z1392⟩,⟨(R u106 Z2381 106),Z5872,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),Z6812,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4515,Z7742,(R u79 Z557 79)⟩,⟨(R u94 Z1644 94),(R Z5272 u84 84),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2609 49),(R Z6130 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z6962 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),(R Z4769 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z5540,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2917 49),(R Z6430 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3677,(R (R Z7102 u74 74) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3918,(R Z7268 u82 82),(R u1 Z92 1)⟩,⟨Z1254,(R Z5065 u84 84),Z1254,Z1254⟩,⟨Z2235,Z5762,Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z6727 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4250 u84 84),Z7599,(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),Z5190,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z5995,Z2454,Z2454⟩,⟨(R u127 Z3294 127),Z6852,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4549,(R Z7787 u108 108),(R u79 Z645 79)⟩,⟨(R u106 Z1752 106),(R Z5303 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2665 52),(R Z6170 u82 82),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3536,(R (R Z6999 u70 70) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4807,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5577,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3729,(R Z7136 u74 74),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z139,Z4034,Z7320,Z139⟩,⟨Z1298,Z5102,Z1298,Z1298⟩,⟨Z2318,Z5785,Z2318,Z2318⟩,⟨(R Z3199 u30 30),(R Z6748 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z406,Z4380,Z7629,Z406⟩,⟨Z1492,(R Z5229 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2524 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3342,(R (R Z6885 u70 70) u74 74),Z3342,Z3342⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨Z1809,Z5440,Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,(R (R Z7032 u70 70) u118 118),Z3579,Z3579⟩⟩,⟨⟨Z940,Z4832,Z940,Z940⟩,⟨(R u104 Z2064 104),Z5613,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u106 Z2997 106),Z6580,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3764,(R (R Z7172 u74 74) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R Z7219 u82 82),(R u65 Z21 65)⟩,⟨(R Z1044 u22 22),Z4865,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2108 u42 42),Z5704,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6655 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4174,Z7369,(R u1 Z206 1)⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨(R u38 Z2356 38),Z5858,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3248 127),(R Z6777 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4462,(R Z7676 u118 118),(R (R Z485 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5256 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6088 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z6916 u70 70) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),Z4730,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1857 104),Z5519,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2849 127),(R Z6310 u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R (R Z7063 u74 74) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7251 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4897,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5741,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6696 u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4214 u84 84),Z7569,(R u15 Z308 15)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨Z2390,Z5915,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6817,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4530,Z7747,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1659,(R Z5276 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R Z6136 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z6973 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),(R Z4774 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),Z5546,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2927 49),Z6448,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3683,(R Z7108 u74 74),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3982 u84 84),(R Z7279 u82 82),(R u1 Z103 1)⟩,⟨Z1265,(R Z5070 u84 84),Z1265,Z1265⟩,⟨(R Z2240 u108 108),Z5767,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6732 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4322,Z7604,Z353⟩,⟨(R u76 Z1436 76),(R Z5210 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2478 u40 40),(R Z6010 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),Z6859,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4566,(R Z7796 u118 118),(R u79 Z656 79)⟩,⟨Z1765,(R Z5307 u84 84),Z1765,Z1765⟩,⟨(R u52 Z2669 52),(R Z6194 u82 82),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3543,(R Z7005 u70 70),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4812,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z5582,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2969,(R Z6551 u108 108),Z2969,Z2969⟩,⟨Z3735,(R (R Z7143 u74 74) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R Z4121 u84 84),Z7331,Z160⟩,⟨Z1308,Z5109,Z1308,Z1308⟩,⟨Z2328,Z5823,Z2328,Z2328⟩,⟨(R Z3203 u30 30),(R Z6754 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),Z4406,Z7646,(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5233 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2528 113),(R Z6050 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z6892 u70 70) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z713 94),Z4680,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨(R u38 Z2767 38),(R Z6232 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3593,(R (R Z7040 u74 74) u82 82),Z3593,Z3593⟩⟩,⟨⟨Z962,Z4836,Z962,Z962⟩,⟨(R u104 Z2074 104),Z5640,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z3007 106),Z6587,(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3771,(R Z7178 u82 82),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R (R Z7225 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z1049,Z4879,Z1049,Z1049⟩,⟨(R u106 Z2115 106),Z5713,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z6667 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),Z4186,(R Z7393 u118 118),(R u65 Z238 65)⟩,⟨Z1371,Z5151,Z1371,Z1371⟩,⟨(R u38 Z2363 38),Z5864,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3252 127),(R Z6784 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4472,(R Z7681 u108 108),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5262 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6099 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R Z6924 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),Z4757,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1879 38),Z5529,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2859,(R (R Z6330 u85 85) u108 108),Z2859,Z2859⟩,⟨Z3649,(R (R Z7069 u74 74) u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7256 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4901,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2197,Z5745,Z2197,Z2197⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6714 u70 70) u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4232 u84 84),Z7588,(R u15 Z318 15)⟩,⟨Z1403,Z5182,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5957 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6839,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4538,(R (R Z7761 u108 108) u118 118),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2652 52),(R Z6148 u74 74),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3506,(R Z6978 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z788 79),(R Z4780 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1934 38),Z5550,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),Z6472,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,(R (R Z7113 u74 74) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u65 Z116 65)⟩,⟨Z1285,Z5090,Z1285,Z1285⟩,⟨Z2259,Z5777,Z2259,Z2259⟩,⟨(R u127 Z3165 127),(R Z6738 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4348,Z7611,(R (R Z376 u24 24) u40 40)⟩,⟨Z1464,(R Z5218 u84 84),Z1464,Z1464⟩,⟨(R Z2503 u108 108),Z6016,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,Z6870,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4582,(R Z7811 u108 108),(R u79 Z660 79)⟩,⟨Z1786,(R Z5311 u84 84),Z1786,Z1786⟩,⟨(R u52 Z2673 52),(R Z6200 u82 82),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3561,(R (R Z7011 u70 70) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R Z887 u22 22),Z4820,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2009 104),Z5586,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2987,(R Z6562 u118 118),Z2987,Z2987⟩,⟨Z3746,(R (R Z7150 u74 74) u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4136,(R Z7338 u108 108),(R Z165 u12 12)⟩,⟨Z1318,Z5114,Z1318,Z1318⟩,⟨Z2338,Z5827,Z2338,Z2338⟩,⟨Z3215,(R (R Z6759 u82 82) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z446 65),Z4420,Z7651,(R u65 Z446 65)⟩,⟨(R u94 Z1536 94),(R Z5237 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2532 113),(R Z6063 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R (R (R Z6899 u70 70) u74 74) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z4690,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u52 Z1821 52),Z5472,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2808 63),Z6248,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,(R (R Z7045 u74 74) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z967 u84 84),Z4849,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5649,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3013,Z6598,Z3013,Z3013⟩,⟨Z3794,(R Z7184 u82 82),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R (R Z7193 u82 82) u85 85),(R u1 Z8 1)⟩,⟨Z978,Z4856,Z978,Z978⟩,⟨Z2095,Z5660,Z2095,Z2095⟩,⟨(R u63 Z3035 63),(R Z6612 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u76 Z178 76),Z4146,Z7354,(R u76 Z178 76)⟩,⟨Z1343,Z5127,Z1343,Z1343⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z6767,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4438,Z7659,(R Z455 u74 74)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5245 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2538 113),(R Z6072 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R (R Z6907 u70 70) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z736 15),Z4710,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1833,Z5505,Z1833,Z1833⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,(R (R Z7052 u74 74) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R Z7232 u82 82),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),Z4890,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),Z5728,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u52 Z3086 52),(R Z6675 u108 108),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z258,(R Z4198 u84 84),(R Z7424 u85 85),Z258⟩,⟨Z1388,Z5156,Z1388,Z1388⟩,⟨Z2377,Z5869,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6808,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4502,(R Z7736 u108 108),(R u79 Z550 79)⟩,⟨(R Z1629 u30 30),(R Z5267 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z6119 u74 74),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3462,(R (R Z6934 u70 70) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z757 79),Z4765,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1917,Z5537,Z1917,Z1917⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6412,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3672,(R Z7098 u74 74),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R Z7264 u82 82),(R u1 Z89 1)⟩,⟨Z1242,(R Z5060 u84 84),Z1242,Z1242⟩,⟨Z2215,Z5750,Z2215,Z2215⟩,⟨(R u63 Z3136 63),(R Z6723 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4239 u84 84),(R Z7595 u118 118),(R u79 Z335 79)⟩,⟨(R Z1415 u12 12),Z5187,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5968,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z6847,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4544,(R Z7774 u118 118),(R u15 Z630 15)⟩,⟨Z1712,(R Z5300 u84 84),Z1712,Z1712⟩,⟨(R u52 Z2661 52),(R Z6156 u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3522,(R Z6995 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z794 79),Z4800,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5573,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2953 113),Z6535,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3719,(R Z7131 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R Z7295 u85 85),(R u65 Z128 65)⟩,⟨Z1291,Z5099,Z1291,Z1291⟩,⟨Z2295,Z5782,Z2295,Z2295⟩,⟨Z3188,(R Z6744 u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4366,(R Z7623 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 Z1479 94),(R Z5223 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),(R (R Z6030 u70 70) u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z6879 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z682,Z4634,(R (R Z7848 u108 108) u118 118),Z682⟩,⟨Z1796,Z5427,Z1796,Z1796⟩,⟨(R u49 Z2718 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3575,(R (R Z7027 u70 70) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z934,Z4825,Z934,Z934⟩,⟨(R u104 Z2061 104),Z5605,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2992,Z6568,Z2992,Z2992⟩,⟨Z3761,(R (R Z7166 u74 74) u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R (R Z7201 u82 82) u85 85),(R u1 Z18 1)⟩,⟨(R u52 Z986 52),Z4862,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2104 u42 42),Z5670,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6624 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z194,Z4168,Z7364,Z194⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R u38 Z2350 38),Z5855,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),Z6773,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4454,Z7666,(R (R Z482 u12 12) u42 42)⟩,⟨Z1553,(R Z5252 u84 84),Z1553,Z1553⟩,⟨(R u52 (R u49 Z2543 49) 52),(R (R Z6083 u70 70) u108 108),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3399,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1845 104),Z5510,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2841 127),Z6290,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R Z7058 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7237 u82 82),(R u1 Z37 1)⟩,⟨Z1174,Z4894,Z1174,Z1174⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5738,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3094,(R Z6686 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z300,(R Z4210 u84 84),(R Z7447 u85 85),Z300⟩,⟨Z1393,Z5169,Z1393,Z1393⟩,⟨Z2384,(R Z5886 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6813 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4516,(R Z7743 u108 108),(R u76 Z599 76)⟩,⟨(R u94 Z1645 94),(R Z5273 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2610 49),(R Z6131 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R Z6966 u70 70) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R Z4770 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5541,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6432 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3679,(R Z7103 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3963,(R (R Z7270 u82 82) u118 118),(R u1 Z100 1)⟩,⟨Z1259,(R Z5067 u84 84),Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z5763,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4251 u84 84),(R Z7600 u108 108),(R u79 Z344 79)⟩,⟨Z1427,Z5191,Z1427,Z1427⟩,⟨(R Z2475 u40 40),Z5996,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),(R Z6854 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R (R Z7789 u108 108) u118 118),(R u79 Z646 79)⟩,⟨(R u106 Z1753 106),(R Z5304 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u52 Z2666 52),(R Z6172 u82 82),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3539,(R Z7000 u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4809,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5578,Z1977,Z1977⟩,⟨Z2961,Z6546,Z2961,Z2961⟩,⟨Z3730,(R Z7137 u74 74),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z141,Z4038,Z7322,Z141⟩,⟨Z1302,Z5104,Z1302,Z1302⟩,⟨Z2319,Z5786,Z2319,Z2319⟩,⟨(R Z3200 u30 30),(R (R Z6749 u82 82) u85 85),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z408 1),Z4400,(R Z7632 u118 118),(R u1 Z408 1)⟩,⟨(R Z1499 u85 85),(R Z5230 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2525 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3345,(R (R Z6888 u70 70) u74 74),Z3345,Z3345⟩⟩,⟨⟨(R Z694 u30 30),Z4674,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1812,Z5454,Z1812,Z1812⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6228 u82 82) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3585,(R (R Z7036 u70 70) u118 118),Z3585,Z3585⟩⟩,⟨⟨Z941,Z4833,Z941,Z941⟩,⟨(R u104 Z2065 104),Z5615,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z3003 106),(R Z6582 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3765,(R (R Z7173 u82 82) u85 85),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R Z7221 u82 82),(R u65 Z22 65)⟩,⟨(R Z1045 u22 22),Z4866,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2110 106),Z5709,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),(R Z6656 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4175,(R Z7375 u118 118),(R u1 Z211 1)⟩,⟨Z1366,Z5146,Z1366,Z1366⟩,⟨(R u38 Z2357 38),Z5859,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3249 127),Z6778,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z512,Z4466,Z7677,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5257 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z6919 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R Z4751 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5520,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6311 u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R Z7064 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R (R Z7252 u82 82) u108 108),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4898,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z6700,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4215 u84 84),Z7572,(R u15 Z309 15)⟩,⟨Z1398,Z5179,Z1398,Z1398⟩,⟨(R u106 Z2393 106),(R Z5935 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3267 63),(R Z6824 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4532,(R Z7757 u118 118),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6139 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z6974 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4776 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1931 38),Z5547,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2929 49),Z6454,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3684,(R Z7109 u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R (R Z7281 u82 82) u118 118),(R u1 Z104 1)⟩,⟨Z1273,(R Z5071 u84 84),Z1273,Z1273⟩,⟨Z2247,Z5774,Z2247,Z2247⟩,⟨(R u127 Z3162 127),(R (R Z6733 u74 74) u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z354,Z4326,Z7606,Z354⟩,⟨(R u76 Z1439 76),(R Z5211 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2479 u40 40),(R Z6011 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3300 127),(R Z6861 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R Z7806 u118 118),(R u79 Z657 79)⟩,⟨Z1770,(R Z5308 u84 84),Z1770,Z1770⟩,⟨(R u52 Z2670 52),(R Z6195 u82 82),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3553,(R (R Z7007 u70 70) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z879,Z4814,Z879,Z879⟩,⟨(R u104 Z2004 104),Z5583,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2976,(R Z6552 u108 108),Z2976,Z2976⟩,⟨Z3738,(R Z7144 u74 74),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4122 u84 84),Z7333,(R Z162 u12 12)⟩,⟨(R Z1310 u30 30),Z5111,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2329,Z5824,Z2329,Z2329⟩,⟨Z3209,(R Z6755 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z420 1),Z4408,(R Z7647 u108 108),(R u1 Z420 1)⟩,⟨(R u94 Z1533 94),(R Z5234 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2529 113),(R Z6052 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R (R Z6893 u70 70) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4684,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1817,Z5469,Z1817,Z1817⟩,⟨(R u38 Z2770 38),(R Z6236 u85 85),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3594,(R (R Z7041 u74 74) u82 82),Z3594,Z3594⟩⟩,⟨⟨(R Z964 u84 84),Z4837,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2075 104),Z5644,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z3008 106),Z6588,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3773,(R Z7180 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R Z7226 u82 82),(R u65 Z26 65)⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z5714,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R Z6668 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4187,(R Z7397 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨Z2364,Z5865,Z2364,Z2364⟩,⟨(R u127 Z3253 127),(R (R Z6788 u85 85) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4482,(R Z7683 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5263 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6102 u74 74) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R (R Z6927 u70 70) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z751 79),Z4758,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,Z5530,Z1897,Z1897⟩,⟨(R u52 Z2860 52),(R (R Z6332 u85 85) u108 108),(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3651,(R (R Z7072 u74 74) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7257 u82 82),(R u1 Z45 1)⟩,⟨(R u88 Z1228 88),Z4902,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2198,Z5746,Z2198,Z2198⟩,⟨Z3124,(R Z6715 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4234 u84 84),Z7589,(R u15 Z320 15)⟩,⟨Z1405,Z5183,Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5959 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z6840,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,Z4539,(R Z7762 u108 108),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 Z2653 52),(R (R Z6150 u74 74) u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3510,(R (R Z6980 u70 70) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4781 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1941 38),Z5562,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2943 113),(R Z6474 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,(R Z7114 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R (R Z7286 u82 82) u108 108),(R u65 Z117 65)⟩,⟨Z1286,Z5091,Z1286,Z1286⟩,⟨(R Z2263 u42 42),Z5778,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3166 127),(R Z6739 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4350,(R Z7618 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1465,(R Z5219 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2509 49),(R Z6023 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6873,Z3319,Z3319⟩⟩,⟨⟨Z669,Z4583,(R Z7813 u118 118),Z669⟩,⟨Z1787,(R Z5312 u84 84),Z1787,Z1787⟩,⟨Z2700,(R Z6203 u82 82),Z2700,Z2700⟩,⟨Z3563,(R Z7012 u70 70),Z3563,Z3563⟩⟩,⟨⟨Z888,Z4821,Z888,Z888⟩,⟨(R u104 Z2010 104),Z5596,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2988 u42 42),(R Z6563 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3756,(R Z7151 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4138,Z7339,(R Z166 u12 12)⟩,⟨(R u94 Z1321 94),Z5116,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2339,Z5828,Z2339,Z2339⟩,⟨(R u94 Z3216 94),(R Z6760 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,Z7652,(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5241 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6064 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,(R (R Z6900 u70 70) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u52 Z1826 52),Z5484,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u63 Z2811 63),Z6256,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R (R Z7047 u74 74) u82 82),Z3614,Z3614⟩⟩,⟨⟨Z969,Z4851,Z969,Z969⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5650,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3018,Z6599,Z3018,Z3018⟩,⟨Z3797,(R (R Z7186 u82 82) u118 118),Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34577 ok34577)
