import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s26269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (node (lf 30239321546759) (lf 7600923328666862616592) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644900102929432590) (lf 1044932977064927282) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347177) (lf 134151828045866) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234445) (lf 7084387486198430908456) (lf 11611234445) (lf 11611234445)) (node (lf 1108003719927611542) (lf 115457848393736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643491687329514818043960) (lf 134155988795496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 79724123619464) (lf 1080958479508570156) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 8855419035764380090414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 1044953867785797712) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 909801897895477256) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 11006509092) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9298140877041540218896) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 945866978798223434) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 13556596792) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 7748515291257270468616) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 1098987168514752568) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 12013756563) (lf 12013756563)) (node (lf 12550758555) (lf 9150666026733141884986) (lf 12550758555) (lf 12550758555)) (node (lf 7852564517) (lf 7748371182666264117268) (lf 7852564517) (lf 7852564517)) (lf 17249050873)) (node (node (lf 10537312397) (lf 138549404860500) (lf 10537312397) (lf 10537312397)) (node (lf 5436399625) (lf 860285395295158292) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930605) (lf 1098968476816965668) (lf 68727060930605) (lf 68727060930605)) (lf 3408175))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580068) (lf 8855211860285916020764) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135158293) (lf 1062970471157170268) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 134153572876356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11611021453) (lf 819744752848519196) (lf 11611021453) (lf 11611021453)) (node (lf 16308920467) (lf 8855364991469339918380) (lf 16308920467) (lf 16308920467)) (node (lf 12839492372788973043740) (lf 8560262102494514708488) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 7969885260326791331908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 1080977167783460942) (lf 16980123805) (lf 16980123805)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663)) (lf 3293443)) (node (node (lf 1269911) (lf 1135043456478969976) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 972867685841567780) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 9002983975657512042532) (lf 15906676909) (lf 15906676909)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 129204227498123) (lf 6715389554328785485864) (lf 129204227498123) (lf 129204227498123)) (node (lf 65426781003799) (lf 738665111048454152) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 15570108496) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 819747502097350696) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 2097372) (lf 93467883945996) (lf 2097372) (lf 2097372)) (node (lf 16980549869) (lf 9003074065242245660740) (lf 16980549869) (lf 16980549869))) (node (node (lf 14563860617) (lf 107215269298240) (lf 14563860617) (lf 14563860617)) (node (lf 1441222253865320504) (lf 8855419057754612645974) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7584161833) (lf 9002956945263654748180) (lf 7584161833) (lf 7584161833)) (lf 3178773)) (node (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 13289119814) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 129753513033766) (lf 16040943791) (lf 16040943791)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 8855301925681393827856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813011087502) (lf 909834883244310596) (lf 113813011087502) (lf 113813011087502)) (node (lf 140753663541484) (lf 9002956957358282653738) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342520453) (lf 105564055560256) (lf 11342520453) (lf 11342520453)) (node (lf 15906218149) (lf 8043645199630836695080) (lf 15906218149) (lf 15906218149)) (node (lf 8120901719) (lf 129751499767816) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 1044932977064607794) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 9298276001523035996206) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990851) (lf 1062926485121597452) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 8560280157574954451026) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 1135020366734786638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1044909887320481800) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 127554355527716) (lf 16040960235) (lf 16040960235)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3293533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 6715371533333206204444) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 134148203872319) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 14764703800) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 963877532305375248) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 783720898799976492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126020867820241098) (lf 9002893888271801679880) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8255135803) (lf 134148203872312) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 1581243) (lf 963875879145603136) (lf 1581243) (lf 1581243)) (node (lf 15638241477) (lf 8560036929110215540756) (lf 15638241477) (lf 15638241477)) (lf 17249018097)) (node (node (lf 990878240020267148) (lf 1080981571400237142) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973352517) (lf 909808494965243924) (lf 5973352517) (lf 5973352517)) (node (lf 13429788193594314407980) (lf 7969876235535350530084) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 127554691563656) (lf 7084333436405832597532) (lf 127554691563656) (lf 127554691563656)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114419) (lf 118760544075846) (lf 16712114419) (lf 16712114419))) (node (node (lf 6346382602072256233604) (lf 878307490923020316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929061901273685835922) (lf 8855419034664868462636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227553884) (lf 7748542345840383574084) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 102265520816186) (lf 5838921751) (lf 5838921751)) (node (lf 16979959965) (lf 9150548944137946316878) (lf 16979959965) (lf 16979959965)) (node (lf 15638257831) (lf 882786896194338836) (lf 15638257831) (lf 15638257831)) (lf 3211529)) (node (node (lf 1564815) (lf 6420169578360718196752) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 765703202493775910) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211047) (lf 9003074047650059616292) (lf 7584211047) (lf 7584211047)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 774711500521963560) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215052822) (lf 9002749773083725561864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 120960372670546) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 981877088682983464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 8043645202929371578414) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 8707628891700623392780) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 945864778902536262) (lf 1056891) (lf 1056891))) (node (node (lf 14496743572) (lf 981891934036115520) (lf 14496743572) (lf 14496743572)) (node (lf 1597507) (lf 9298239996915272777818) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 6272640672762163413028) (lf 132506789404841) (lf 132506789404841)) (lf 3326229)) (node (node (lf 10773348923201055662114) (lf 9150359758868735950864) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129757137682628) (lf 778320) (lf 129757137682628) (lf 129757137682628)) (node (lf 8855513644349823500462) (lf 891803990382542886) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490121)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 9150512881256066826256) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965263) (lf 1044942872669577284) (lf 7583965263) (lf 7583965263)) (node (lf 7986913395) (lf 11946033202) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033271307) (lf 734172510832263184) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 927833887852838952) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 7748434226463977652232) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 7969939293626715226162) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570207763) (lf 878307492130979886) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 8855364996966898057270) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1044912086343876620) (lf 7315726437) (lf 7315726437)) (node (lf 1153058960071049406) (lf 9003074078436385194076) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10477894764999764770828) (lf 117660831105108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575395639430) (lf 891789698409218060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 7748434241857140441124) (lf 16040943819) (lf 16040943819)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 6420241642551826022428) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970752647314) (lf 1044950569250971730) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 108864805060676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 819749695819005996) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126020317460381850) (lf 8560181037701221892104) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846315739) (lf 1098993765584617528) (lf 16846315739) (lf 16846315739))) (node (node (lf 1243039678052057092) (lf 927841589735833654) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1532061) (lf 8043744292016778559552) (lf 1532061) (lf 1532061)) (node (lf 15906676901) (lf 108861583835156) (lf 15906676901) (lf 15906676901)) (lf 17248952513)) (node (node (lf 516129) (lf 1080983768276009050) (lf 516129) (lf 516129)) (node (lf 5973254153) (lf 1044940126843371540) (lf 5973254153) (lf 5973254153)) (node (lf 16175177963) (lf 891802891542118436) (lf 16175177963) (lf 16175177963)) (lf 3326259))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 9297942725255005323292) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995510293) (lf 7231790284410349322248) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 134153707094086) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239499) (lf 963859940924637212) (lf 3154239499) (lf 3154239499)) (node (lf 12013838485) (lf 7084369475098456277038) (lf 12013838485) (lf 12013838485)) (node (lf 16980353181) (lf 8117234002149041668108) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 1044942872669454404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1761431) (lf 981886984287633466) (lf 1761431) (lf 1761431)) (node (lf 516151) (lf 9150666037728258162766) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 891794095449096212) (lf 16577781927) (lf 16577781927)) (lf 3260685)) (node (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 14698504331) (lf 93464864161834) (lf 14698504331) (lf 14698504331)) (node (lf 7449960495) (lf 8707628905994274553894) (lf 7449960495) (lf 7449960495)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 9297933724652820332584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748119) (lf 7453250292487068925960) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 120960775323736) (lf 2039929) (lf 2039929))) (node (node (lf 44531361882121) (lf 819749701120606252) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 927837186387722286) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 108861046964236) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 1098987168514834502) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 1116999922857476160) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 630578720997998600) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 93469494558756) (lf 136904835899561) (lf 136904835899561)) (lf 3473693)) (node (node (lf 11611218085) (lf 7895990169053459496976) (lf 11611218085) (lf 11611218085)) (node (lf 1062970471896088716) (lf 14765514844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722695761) (lf 108863060230186) (lf 62129722695761) (lf 62129722695761)) (lf 3293515)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 1080943082922999824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271052884099088) (lf 972886377539240006) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 9150548923247225389096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961290) (lf 1044909887320424456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521933528) (lf 8560280139982768406578) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094675) (lf 95663149309998) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 9150666024534118629430) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852630117) (lf 6125057704176870785044) (lf 7852630117) (lf 7852630117)) (lf 8658067521)) (node (node (lf 10478164980977407000588) (lf 131952334995540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7047012421) (lf 990868890211549196) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 945846087204667428) (lf 15772246187) (lf 15772246187)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 7600833263271384809500) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327672045651) (lf 1044953867785855064) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 118760409858116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 774704900767768604) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 7600923344060025405484) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 1044909887320621064) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 1099005860212703288) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220755) (lf 981884785264377910) (lf 1220755) (lf 1220755)) (node (lf 1581229) (lf 9150666030031676768320) (lf 1581229) (lf 1581229)) (node (lf 7047274567) (lf 118757188632596) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 188431) (lf 1135026965952036954) (lf 188431) (lf 188431)) (node (lf 7047094281) (lf 12819136548) (lf 7047094281) (lf 7047094281)) (node (lf 16175177957) (lf 9002902910864219226148) (lf 16175177957) (lf 16175177957)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 1080949679992766492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762089264516544363790356) (lf 90169080578056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147479) (lf 134153975529546) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956871) (lf 1116999920441557020) (lf 9731956871) (lf 9731956871)) (node (lf 2007205) (lf 7600896323561772761134) (lf 2007205) (lf 2007205)) (node (lf 17248788697) (lf 738667310071709708) (lf 17248788697) (lf 17248788697)) (node (lf 141304224719069) (lf 8707854102468317904964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1080983764853276756) (lf 1564855) (lf 1564855)) (node (lf 7047274537) (lf 945837291111841812) (lf 7047274537) (lf 7047274537)) (lf 3408145)) (node (node (lf 352291) (lf 756683907872915472) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 12819251250) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 11140726822) (lf 16175194343) (lf 16175194343)) (lf 3227973))) (node (node (node (lf 1140924421) (lf 3359103) (lf 1140924421) (lf 1140924421)) (node (lf 59926403964941) (lf 819747496795750440) (lf 59926403964941) (lf 59926403964941)) (node (lf 1108004270019068102) (lf 107761266884616) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66527500640313) (lf 127558113624156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 927836092177694764) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 855784546461073558) (lf 981880382318870574) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 118756651761676) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 8560280150977884684358) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 113262784577614) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 801715506838388744) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 11006312484) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408159)) (node (node (lf 15369347237) (lf 7084369458605781860368) (lf 15369347237) (lf 15369347237)) (node (lf 61028331806795) (lf 16376127604) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242064) (lf 118758665027626) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 864770298930003984) (lf 56628540153895) (lf 56628540153895)) (node (lf 131405532717255) (lf 120959097602104) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 801734195918815274) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11342520455) (lf 3506559) (lf 11342520455) (lf 11342520455)) (node (lf 15906218155) (lf 8855274917277769089064) (lf 15906218155) (lf 15906218155)) (node (lf 1777753) (lf 118756383326216) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 134156257230956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731948684) (lf 1116987276527599660) (lf 9731948684) (lf 9731948684)) (node (lf 35737953558569) (lf 9150566940944269787182) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 891789696731381772) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 1062977062656868432) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 945830694914506760) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 115459727441956) (lf 7315742795) (lf 7315742795)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 9150666003643397701648) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 972888576562495562) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 655416) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 89619862028304) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 9298275998224501112872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 7969876220142187741192) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 945866977925742648) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 1135002771930857507) (lf 14161240211) (lf 14161240211)) (node (lf 16845856939) (lf 927847081992372288) (lf 16845856939) (lf 16845856939)) (node (lf 6778560549) (lf 8560027921910960783380) (lf 6778560549) (lf 6778560549)) (lf 17249050865)) (node (node (lf 121506572181645) (lf 138551552344148) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159879) (lf 105013293023252) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314408036) (lf 7305793448880598712356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 9150359765465805717532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133264076869) (lf 1098999268176199772) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781798484) (lf 111063962566726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 9150512896649229615148) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810651) (lf 8560280116893024223240) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672658419804) (lf 8117459212916736180292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 878307492936286266) (lf 3691175955) (lf 3691175955)) (node (lf 1417373) (lf 1117005965339295822) (lf 1417373) (lf 1417373)) (node (lf 16040927463) (lf 990873288056438804) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 1269903) (lf 1135043458626453624) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 990882084351082532) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298240007368016167084) (lf 9003001990056021557284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 6862963506918730334248) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426780905495) (lf 7969732104954111623176) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 15838576720) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 837761900606865448) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 7600923345159537033262) (lf 31339772796967) (lf 31339772796967)) (node (lf 2097368) (lf 6567806579146423091212) (lf 2097368) (lf 2097368)) (node (lf 16980549853) (lf 909835981749305414) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563844233) (lf 963875884313002048) (lf 14563844233) (lf 14563844233)) (node (lf 11806492703664705568800) (lf 9150566962934502342742) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032745) (lf 8560262109091584475156) (lf 8121032745) (lf 8121032745)) (lf 3227925)) (node (node (lf 1466531) (lf 7600833256674315042832) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 13557555274) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 134151559610406) (lf 16040911055) (lf 16040911055)) (lf 3375433)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 9150449830861283524624) (lf 100617059377319) (lf 100617059377319)) (node (lf 130855776895118) (lf 945863680263340100) (lf 130855776895118) (lf 130855776895118)) (node (lf 140753663541480) (lf 9003001993354556440618) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11342585993) (lf 13086916643) (lf 11342585993) (lf 11342585993)) (node (lf 130303739076749) (lf 8855301938875533361192) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 134149546344456) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 7748515314347014651954) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908968) (lf 837769591886659638) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990819) (lf 1098955282677432332) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 9003002015344788996178) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 1044909887320743944) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 7084306414808068325404) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970954113218) (lf 972892974609006674) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 15570108472) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 981874338628845584) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 6863008545114027376684) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 891787498379329544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599027) (lf 990907372917112888) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190509587) (lf 837769597188259894) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953542829) (lf 1080969471202066496) (lf 12953542829) (lf 12953542829)) (node (lf 15638241445) (lf 93468420816916) (lf 15638241445) (lf 15638241445)) (lf 2105593)) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 7047094341) (lf 945860935041040404) (lf 7047094341) (lf 7047094341)) (node (lf 13429788191944845590572) (lf 8560172045895129923620) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195187))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 783712102706954268) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 7305541231908302716936) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 120959567364166) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 1466533) (lf 9150666019036560490540) (lf 1466533) (lf 1466533)) (node (lf 139103053766813) (lf 81373255860236) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020088513050675347548) (lf 9002920942854914785348) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237139) (lf 107214866645050) (lf 1237139) (lf 1237139)) (node (lf 1135012671697289372) (lf 9298122896727891165262) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16040911047) (lf 7748515297854340235284) (lf 16040911047) (lf 16040911047)) (lf 3293449)) (node (node (lf 104463940632718) (lf 7084252365015470014480) (lf 104463940632718) (lf 104463940632718)) (node (lf 12175328519691862294538) (lf 12819152934) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 7895981175048344272936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038389123694614) (lf 91268592222216) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 127557442535506) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 8855301942174068244526) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 97865930522636) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 972886377069412422) (lf 1056887) (lf 1056887))) (node (node (lf 14496743560) (lf 1080969474624847936) (lf 14496743560) (lf 14496743560)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 91270471270436) (lf 136904835915945) (lf 136904835915945)) (lf 3375389)) (node (node (lf 88255274378863047984037892) (lf 6862972500923845558288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120959836651660) (lf 14094426194) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974385) (lf 97867943788586) (lf 1974385) (lf 1974385)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 9298086833846011674640) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465169) (lf 1098986074036666436) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 115460666966066) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 756694357259911184) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 1080956277062533160) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040025) (lf 8117369107938839773192) (lf 2040025) (lf 2040025)) (node (lf 141303956185305) (lf 8117513246216660074546) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422740499) (lf 927837191689322542) (lf 3422740499) (lf 3422740499)) (node (lf 67623924949035) (lf 1080963973643927606) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 8117513225325939146764) (lf 7852597349) (lf 7852597349)) (lf 2105473)) (node (node (lf 85837127537679366701088780) (lf 119857706909780) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 909804096918732812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 8117369123332002562084) (lf 16040943787) (lf 16040943787)) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 6715389547731715719196) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972369477) (lf 1062964968028889170) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 111063828348996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887652990688889487364) (lf 1134996725959720976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289920813158002606098) (lf 8855256905078282829868) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1810525) (lf 9002902895471056437256) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 1044956066809086008) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 100066497560630) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2072763) (lf 8855401031261475225664) (lf 2072763) (lf 2072763)) (node (lf 16443547845) (lf 111060607123476) (lf 16443547845) (lf 16443547845)) (lf 2105537)) (node (node (lf 778273) (lf 1080983770423492698) (lf 778273) (lf 778273)) (node (lf 7046995977) (lf 1044916484390510612) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 7969885242734605287460) (lf 16980484331) (lf 16980484331)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 8855301932278463594524) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 7748299118475156291592) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 13556645962) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239495) (lf 981874339434151964) (lf 3154239495) (lf 3154239495)) (node (lf 16443138213) (lf 819750795330633774) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 6272631652368769122316) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 1098986069003206724) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 981891933633462330) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 9298239990318203011150) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 7748524305053594992660) (lf 15503777959) (lf 15503777959)) (lf 3293453)) (node (node (lf 1335331) (lf 6420223621556246741008) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 93464864358442) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 11140530214) (lf 7449927759) (lf 7449927759)) (lf 3522881))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 7084333443002902364200) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 8117333079141820743688) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 127557845188696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 837764099630121004) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 8855364992568851546158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 111060070252556) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 7969939304621831503942) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 666607518017028104) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 765702100364902436) (lf 136905372803241) (lf 136905372803241)) (lf 3490077)) (node (node (lf 95119098552453) (lf 8855220860888101011472) (lf 95119098552453) (lf 95119098552453)) (node (lf 129757137633420) (lf 15570821224) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279995991999184976) (lf 111062083518506) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1116971880478834704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 990900776048754758) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8855419032465845207080) (lf 96218744414351) (lf 96218744414351)) (node (lf 104575551798932480008470554) (lf 1098953083654176776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315186392) (lf 1098986069003108408) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14161191059) (lf 107214061338670) (lf 14161191059) (lf 14161191059)) (node (lf 12550824107) (lf 9298276005921082507318) (lf 12550824107) (lf 12550824107)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (lf 8658034801)) (node (node (lf 10478164982626875768844) (lf 131948912214083) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294601) (lf 1044912086343999500) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 972867685371543588) (lf 1941613) (lf 1941613)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 774704903452196892) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995624981) (lf 1062968266563772504) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306045013) (lf 120959433146436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11610988683) (lf 774708756574732316) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 864785692092792876) (lf 16308953267) (lf 16308953267)) (node (lf 68725718556701) (lf 1098953083654373384) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 1099008059235991608) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 1080963977066709046) (lf 10537312389) (lf 10537312389)) (node (lf 1581213) (lf 9298239982621621616704) (lf 1581213) (lf 1581213)) (node (lf 7047274535) (lf 120956211920916) (lf 7047274535) (lf 7047274535)) (lf 3227907)) (node (node (lf 778263) (lf 1117024662070427760) (lf 778263) (lf 778263)) (node (lf 7047159817) (lf 891802892548751396) (lf 7047159817) (lf 7047159817)) (node (lf 16980517101) (lf 1044925280483409956) (lf 16980517101) (lf 16980517101)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 102816082665643) (lf 8043744272225569259548) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762974726248130400632852) (lf 7231862342004387381256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 14093533264) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 1134996726765027356) (lf 11745239183) (lf 11745239183)) (node (lf 2007189) (lf 837765193840148526) (lf 2007189) (lf 2007189)) (node (lf 17181671640) (lf 9002749775282748817420) (lf 17181671640) (lf 17181671640)) (node (lf 17249050869) (lf 9003002007648207601732) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 1135026961187029076) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 1044916484390387732) (lf 8121032805) (lf 8121032805)) (lf 3457297)) (node (node (lf 417827) (lf 8855193839290336739344) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 1564728) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 115459861659686) (lf 16175194319) (lf 16175194319)) (lf 3260741))) (node (node (node (lf 2751602697) (lf 3383707) (lf 2751602697) (lf 2751602697)) (node (lf 59926403915789) (lf 8855256902879259574312) (lf 59926403915789) (lf 59926403915789)) (node (lf 972895731106496662) (lf 108860778528776) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955258445950943320) (lf 129757136912476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035389081661512728584) (lf 94568939421740) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107989974220161190) (lf 1080959575597416494) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 120955675049996) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 9003056051943247773766) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 963883580894396494) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 105012487716872) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 107763145932836) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473695)) (node (node (lf 8412490009117514285188) (lf 9150404794865009737744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028197556295) (lf 16375513183) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209296) (lf 120957688315946) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 90119) (lf 90119)) (node (lf 56628540137479) (lf 7896071233846752313360) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813078204559) (lf 129755190755384) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 1062942977796014122) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731907717) (lf 3539327) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 864783493069537320) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401685) (lf 120955406614536) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 945853783786061874) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731948680) (lf 1116999921515298860) (lf 9731948680) (lf 9731948680)) (node (lf 66524816023607) (lf 9150666020136072118318) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 945832893065134092) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 1099005860212703312) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 5839118407) (lf 972852292678778888) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 118758262374436) (lf 7315742763) (lf 7315742763)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3244381) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 9298239956233342550032) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 990902975072010314) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 14093533240) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 107212048072720) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 6862972516317008347180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 8117450172732132589576) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 1098989367538040888) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 7896134310629814681664) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 9002749779680795328532) (lf 15906709733) (lf 15906709733)) (lf 2105597)) (node (node (lf 14832345237) (lf 981902379597906006) (lf 14832345237) (lf 14832345237)) (node (lf 5973270537) (lf 882786897200971796) (lf 5973270537) (lf 5973270537)) (node (lf 110016824881924623630630956) (lf 882795692287361060) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506479))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 9297933718055750565916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672078421) (lf 5460866824533992112136) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250566740) (lf 13288210502) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11610988677) (lf 837759151358033948) (lf 11610988677) (lf 11610988677)) (node (lf 133602945163411) (lf 1080958476085788716) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 9003001974662858768392) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619436) (lf 8560181070686570725444) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691175943) (lf 927843788759089210) (lf 3691175943) (lf 3691175943)) (node (lf 2072749) (lf 1135020364117213262) (lf 2072749) (lf 2072749)) (node (lf 16577798375) (lf 1044916484390191124) (lf 16577798375) (lf 16577798375)) (lf 3326211)) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 1044925280483532836) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 8707908128071660404772) (lf 1957999) (lf 1957999)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 129205167055019) (lf 7084324435803647606824) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151174) (lf 8117306057544056471560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 16375513168) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 864783498371137576) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 864786791604420654) (lf 31339772796951) (lf 31339772796951)) (node (lf 876645) (lf 765688906225369100) (lf 876645) (lf 876645)) (node (lf 16980484317) (lf 7748542346939895201862) (lf 16980484317) (lf 16980484317))) (node (node (lf 10067542152) (lf 963877535526600768) (lf 10067542152) (lf 10067542152)) (node (lf 1441222253865320480) (lf 9298140915524447191126) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 108807751488355205487820840) (lf 8707854076080038838292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277077)) (node (node (lf 1351717) (lf 774698306382430224) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 655423) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 801731996895559718) (lf 16040911023) (lf 16040911023)) (lf 3424585)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 9298023783451228373008) (lf 96218610196615) (lf 96218610196615)) (node (lf 130855776862350) (lf 972885278027612228) (lf 130855776862350) (lf 130855776862350)) (node (lf 140753663525096) (lf 11945836594) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 756683911430455428) (lf 117658683621443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906218125) (lf 9150449844055423057960) (lf 15906218125) (lf 15906218125)) (node (lf 16711885015) (lf 7305712368694143107080) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 8117459203021131530290) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1812111379) (lf 837765199141748782) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695592) (lf 864791189650931766) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 8929278100447367282850) (lf 7748515293456293724172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 8560280160873489334360) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 117653516222499) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 1062924286098661384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 134151425392676) (lf 15906726091) (lf 15906726091)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 8855193845887406506012) (lf 57727112241161) (lf 57727112241161)) (node (lf 981902380672499858) (lf 990907379560972370) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 15838576696) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 981891930814890000) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284424723) (lf 7084369473998944649260) (lf 32439284424723) (lf 32439284424723)) (node (lf 1126020867820241050) (lf 7748524298456525225992) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599019) (lf 1044950569250865208) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243008891726479364) (lf 864791194952532022) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980123835) (lf 1116998268757901376) (lf 16980123835) (lf 16980123835)) (node (lf 16443613413) (lf 9932570644) (lf 16443613413) (lf 16443613413)) (lf 17249018049)) (node (node (lf 270359) (lf 1135024764781297750) (lf 270359) (lf 270359)) (node (lf 5436383241) (lf 972882532805312532) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314358828) (lf 8707745998485074772004) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270539) (lf 8855220867485170778140) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327403610133) (lf 6051198663690790535176) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 127556637229126) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 89620667334684) (lf 3154255887) (lf 3154255887)) (node (lf 1466517) (lf 9298239971626505338924) (lf 1466517) (lf 1466517)) (node (lf 2072797) (lf 666609716033650700) (lf 2072797) (lf 2072797)) (node (lf 14020102025498824900700) (lf 945863679390908484) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1237127) (lf 963872585778118714) (lf 1237127) (lf 1237127)) (node (lf 532543) (lf 9150566958536455831630) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 8117450179329202356244) (lf 16040911015) (lf 16040911015)) (lf 3178765)) (node (node (lf 2214830097) (lf 702640712344371216) (lf 2214830097) (lf 2214830097)) (node (lf 14698537163) (lf 12819185706) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 6567806593440074252326) (lf 7584210991) (lf 7584210991)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 8855211866882985787432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441748167) (lf 8117315064743311228936) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 129756465823826) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 1134999476013858856) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 9150449847353957941294) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 9395699724) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 990900775847329862) (lf 1056879) (lf 1056879))) (node (node (lf 14496727176) (lf 1080971125838446656) (lf 14496727176) (lf 14496727176)) (node (lf 581699) (lf 105015306608690) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 6567788577942053109796) (lf 136905372803301) (lf 136905372803301)) (lf 3391773)) (node (node (lf 10773348921001831055364) (lf 7084333429808762830864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129755929673868) (lf 14497079384) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856946257) (lf 11408965674) (lf 62129856946257) (lf 62129856946257)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 963849490866536464) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 909835982755938374) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 118759201898546) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 774708755769425936) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 1116985074618368040) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 8560090965708674318344) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 8560235103986494619698) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 95663149137955) (lf 5570453523) (lf 5570453523)) (node (lf 11584834533905444192282) (lf 1116992771199762486) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258181) (lf 9002956940865608237068) (lf 7047258181) (lf 7047258181)) (lf 8658067577)) (node (node (lf 10478164982626875818004) (lf 119859854393428) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5436399685) (lf 945832893937762316) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 8560090981101837107236) (lf 16846250187) (lf 16846250187)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 6862963500321660567580) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610195) (lf 990910678095855704) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415253) (lf 13153992772) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887652997285959254020) (lf 1135014318145765392) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920815357025861650) (lf 9150404810258172526636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605909) (lf 9002920909869565952008) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 1098999263142838328) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243039678521843716) (lf 107214598209590) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16980074669) (lf 9150548936441364922432) (lf 16980074669) (lf 16980074669)) (node (lf 15369543845) (lf 9932767252) (lf 15369543845) (lf 15369543845)) (lf 3162371)) (node (node (lf 221207) (lf 1117012567442522202) (lf 221207) (lf 221207)) (node (lf 7047159889) (lf 1062954525352886292) (lf 7047159889) (lf 7047159889)) (node (lf 15906726061) (lf 8117459195324550135844) (lf 15906726061) (lf 15906726061)) (lf 3506487))) (node (node (node (lf 1543577607) (lf 3309941) (lf 1543577607) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 927827290783072284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 8117233999950018412552) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 120959835799626) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 8855256906177794457646) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 90169349013516) (lf 778327) (lf 778327)) (node (lf 16980599021) (lf 8117513256112264724548) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642899) (lf 1080966176089964602) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 981902372551442516) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 9002902902068126203924) (lf 1908841) (lf 1908841)) (lf 3326221)) (node (node (lf 303139) (lf 6715371526736136437776) (lf 303139) (lf 303139)) (node (lf 14832722117) (lf 990885382885965866) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 107763280150566) (lf 7449731119) (lf 7449731119)) (lf 3547567))) (node (node (node (lf 1140924423) (lf 3506557) (lf 1140924423) (lf 1140924423)) (node (lf 24741897609229) (lf 783718699776720936) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 9002776794681489833992) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 129756868477016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 864785697394393132) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 9395896332) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 9002956972751445442630) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 1135014321366990912) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 738665112055087112) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 765702101975515172) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522845)) (node (node (lf 11342749829) (lf 9150368766067990708240) (lf 11342749829) (lf 11342749829)) (node (lf 1695823) (lf 15839256684) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 11409162282) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1134986279256752144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 1044943972181205062) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 13153894456) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9150566937645734903848) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 7305793433487435923464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968664) (lf 990900775847247928) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12013723795) (lf 981880387217866798) (lf 12013723795) (lf 12013723795)) (node (lf 12550824091) (lf 864793388674187322) (lf 12550824091) (lf 12550824091)) (node (lf 7315693605) (lf 7231862348601457147924) (lf 7315693605) (lf 7315693605)) (lf 8658034753)) (node (node (lf 86322065875085) (lf 131954482479188) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352519) (lf 738671709124853780) (lf 5973352519) (lf 5973352519)) (node (lf 68727060930667) (lf 1044925280483213348) (lf 68727060930667) (lf 68727060930667)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3260781) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 7895981168451274506268) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 1044956072647655516) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 127556503011396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940485) (lf 774704902311346204) (lf 9731940485) (lf 9731940485)) (node (lf 12550824083) (lf 8855301941074556616748) (lf 12550824083) (lf 12550824083)) (node (lf 1567320846287716436) (lf 8117513223126915891208) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2072701) (lf 891820483728162884) (lf 2072701) (lf 2072701))) (node (node (lf 1286293) (lf 1135007172595253302) (lf 1286293) (lf 1286293)) (node (lf 2072769) (lf 963883575726997582) (lf 2072769) (lf 2072769)) (node (lf 7986798663) (lf 127553281785876) (lf 7986798663) (lf 7986798663)) (lf 3260675)) (node (node (lf 516111) (lf 1135039058432458864) (lf 516111) (lf 516111)) (node (lf 12101532535098593296392) (lf 909817291058266148) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16175177901) (lf 9002956954059747770404) (lf 16175177901) (lf 16175177901)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 9150666010240467468316) (lf 96218878664843) (lf 96218878664843)) (node (lf 102762974726248130400518164) (lf 7305649318299359805448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986667575) (lf 14496235600) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 1135014318951071772) (lf 13892722831) (lf 13892722831)) (node (lf 16443023509) (lf 8043618181331607306286) (lf 16443023509) (lf 16443023509)) (node (lf 1802456) (lf 6272640659568023879692) (lf 1802456) (lf 1802456)) (node (lf 17249050861) (lf 8707908145663846449220) (lf 17249050861) (lf 17249050861))) (node (node (lf 10134659209) (lf 927848738507571264) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 1117024657037197396) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 1098959680724140052) (lf 8121098345) (lf 8121098345)) (lf 3490065)) (node (node (lf 1351843) (lf 9150341744470226436112) (lf 1351843) (lf 1351843)) (node (lf 14832722061) (lf 13154902084) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 118758396592166) (lf 16175194287) (lf 16175194287)) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351139264859291660) (lf 9150404808059149271080) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1108004270019068054) (lf 111059801817096) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445950943288) (lf 134155183489116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512712200) (lf 963864889196724268) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107989974220161174) (lf 1116988373153251374) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 1098989367538090058) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 882780300131205128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465768) (lf 108862657576996) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490079)) (node (node (lf 1368103) (lf 7084387473004291375120) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 105015306289202) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132188991568) (lf 127554758180906) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 8043645186436697161744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130855776895174) (lf 891820484734795844) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990184) (lf 1098971775351849002) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 92918464454789) (lf 89619861889040) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611185293) (lf 7896071247040891846696) (lf 11611185293) (lf 11611185293)) (node (lf 66526426882133) (lf 127552476479496) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 990889780730855474) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731932296) (lf 1135001675037114412) (lf 9731932296) (lf 9731932296)) (node (lf 66524279136297) (lf 9298239972726016966702) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 1044912086343680012) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 8560262143176444936274) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 990866691188293640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 120957285662756) (lf 7181262891) (lf 7181262891)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 6346436651858344083484) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 1044946171204460618) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 14496235576) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 963859940119330832) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 7084333445201925619756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 8560172030501967134728) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 129749620490296) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1135002771931029550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 8855365002464456196160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 91269397528596) (lf 16443580645) (lf 16443580645)) (lf 17249050817)) (node (node (lf 14832345229) (lf 1080981569252753494) (lf 14832345229) (lf 14832345229)) (node (lf 7047012361) (lf 891794096455729172) (lf 7047012361) (lf 7047012361)) (node (lf 13429734148749317144620) (lf 7748515306650433257508) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522863))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 6862972507520915324956) (lf 127554691580040) (lf 127554691580040)) (node (lf 51133264076821) (lf 6051162634893771505672) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 115462009143366) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11611119757) (lf 864780749122306076) (lf 11611119757) (lf 11611119757)) (node (lf 133603213598867) (lf 8855401020266358947884) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 9003074032256896827400) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227619420) (lf 9002902928456405270596) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838659591) (lf 927848738104918074) (lf 5838659591) (lf 5838659591)) (node (lf 2072733) (lf 8043744299713359953998) (lf 2072733) (lf 2072733)) (node (lf 15638257863) (lf 7305793440084505690132) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 1564823) (lf 6346382602065745772560) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 1062939679261450276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 9003056033251550101540) (lf 7584211051) (lf 7584211051)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 7600833269868454576168) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215151126) (lf 8560027915313891016712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 118761349382226) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 107213658685480) (lf 13892968591) (lf 13892968591)) (node (lf 31339772698647) (lf 7896071250339426730030) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 765688907835981836) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 9002920943954426413126) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118757323341960) (lf 981890282822516800) (lf 118757323341960) (lf 118757323341960)) (node (lf 17181450430) (lf 9150666044325327929434) (lf 17181450430) (lf 17181450430)) (node (lf 136905372803303) (lf 9003001981259928535060) (lf 136905372803303) (lf 136905372803303)) (lf 3293461)) (node (node (lf 10773096719422698307588) (lf 8855211853688846254096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906611341) (lf 1564752) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 8560090982201348735014) (lf 16040714415) (lf 16040714415)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 927820693713305616) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071970524325265550) (lf 990899676537126980) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1990771) (lf 107764085456946) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 119857706909763) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 9298023796645367906344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777879) (lf 7453286321284087955464) (lf 1777879) (lf 1777879)) (node (lf 141303956283609) (lf 8560181060790966075442) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3422724115) (lf 864786796906020910) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 7896134305132256542774) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 9002893890470824935436) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 9003056061838852423768) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 117658683621460) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 12818939916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 7305712384087305895972) (lf 15906726059) (lf 15906726059)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 9150341751067296202780) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 990907373118521426) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 16375513144) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888517) (lf 1080953530431176720) (lf 24740957888517) (lf 24740957888517)) (node (lf 63225878470707) (lf 7600878308063751618604) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126020867820175514) (lf 7969885227341442498568) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980599003) (lf 1062964968028782648) (lf 16980599003) (lf 16980599003))) (node (node (lf 1243039678521843730) (lf 878307492667850806) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1532077) (lf 1135012667535818816) (lf 1532077) (lf 1532077)) (node (lf 15906676933) (lf 107762072190996) (lf 15906676933) (lf 15906676933)) (lf 2105585)) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 7047159877) (lf 972858889748545556) (lf 7047159877) (lf 7047159877)) (node (lf 139104396091627) (lf 9002893903664964468772) (lf 139104396091627) (lf 139104396091627)) (lf 3309875))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 9150368772665060474908) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045637) (lf 81372987424776) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 129755660517446) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 107212853379100) (lf 5301739535) (lf 5301739535)) (node (lf 2007219) (lf 9298276000423524368428) (lf 2007219) (lf 2007219)) (node (lf 1810589) (lf 7748299120674179547148) (lf 1810589) (lf 1810589)) (node (lf 139105067245805) (lf 972885277557784644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1499287) (lf 963877535123947578) (lf 1499287) (lf 1499287)) (node (lf 516155) (lf 9298140911126400680014) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 9002893894868871446548) (lf 16577781959) (lf 16577781959)) (lf 3244301)) (node (node (lf 4362346525) (lf 8043483056850111528976) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 801734198536060970) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 765703199876530214) (lf 7449960527) (lf 7449960527)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 9150359772062875484200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804250415315) (lf 93467615510536) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 134154512400466) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 783720904101576748) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258007) (lf 9298023799943902789678) (lf 65424633258007) (lf 65424633258007)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 1044943972181082182) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 1116998271643877440) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 118760074371160) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 8117315080136474017828) (lf 132506789388457) (lf 132506789388457)) (lf 3440925)) (node (node (lf 10773348923200854310916) (lf 783705505637187600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129757137682572) (lf 14496292952) (lf 129757137682572) (lf 129757137682572)) (node (lf 70926084186217) (lf 107763548586026) (lf 70926084186217) (lf 70926084186217)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 981863889644453904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 945864779774967878) (lf 7583965201) (lf 7583965201)) (node (lf 7986896947) (lf 127555295051826) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 783715955024183312) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 8855401018067335692328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284696) (lf 8117540267814424346674) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10134659219) (lf 95668451049518) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 8043744286519220420662) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258149) (lf 9003001976861882023948) (lf 7047258149) (lf 7047258149)) (lf 8658067569)) (node (node (lf 10478164982626875817996) (lf 131948912214051) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5973270597) (lf 972854491702034444) (lf 5973270597) (lf 5973270597)) (node (lf 16846250155) (lf 891802890870915108) (lf 16846250155) (lf 16846250155)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7084324429206577840156) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995625029) (lf 990910671653404760) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867109) (lf 115461874925636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940491) (lf 756694358065217564) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 8855274919476792344620) (lf 12550856883) (lf 12550856883)) (node (lf 51133398294557) (lf 972852292208951304) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 1062977062656868408) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 963877534855512118) (lf 10537312403) (lf 10537312403)) (node (lf 16980074653) (lf 8855419045659984740416) (lf 16980074653) (lf 16980074653)) (node (lf 1892455) (lf 115458653700116) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 221199) (lf 1135026963804553306) (lf 221199) (lf 221199)) (node (lf 5973352457) (lf 1098983322371915796) (lf 5973352457) (lf 5973352457)) (node (lf 139104396091621) (lf 8560181053094384680996) (lf 139104396091621) (lf 139104396091621)) (lf 3178809))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 7896134290838605381660) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762974726248130400632900) (lf 9002677715489687502856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 127556905664586) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 9731956875) (lf 9731956875)) (node (lf 1351829) (lf 7084387489496965791790) (lf 1351829) (lf 1351829)) (node (lf 778319) (lf 738667308461096972) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 9002956971651933814852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 1080981565829988436) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 7748542319452104507412) (lf 8121032807) (lf 8121032807)) (lf 3375377)) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 1044928579018416170) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 111061815083046) (lf 16175194347) (lf 16175194347)) (lf 3178821))) (node (node (node (lf 22541129293829) (lf 3539325) (lf 22541129293829) (lf 22541129293829)) (node (lf 59926403964965) (lf 7084369471799921393704) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211661586583) (lf 9127264264) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 134154915053656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389073414974177288) (lf 878307491996762156) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 963865983540953134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 9002983994349209714758) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 113260637093966) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 12818907144) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 97867541135396) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359007)) (node (node (lf 15369314469) (lf 9297942718657935556624) (lf 15369314469) (lf 15369314469)) (node (lf 44535523139655) (lf 15838576735) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 115460130095146) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 9150566924451595370512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834460741651) (lf 1062958370959122502) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 13288128568) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 9150666016837537234984) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 882780299124572168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1062958370958917688) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 16845856947) (lf 1080966172667183162) (lf 16845856947) (lf 16845856947)) (node (lf 7852564549) (lf 738671708118220820) (lf 7852564549) (lf 7852564549)) (lf 8657969217)) (node (node (lf 10537361549) (lf 136352529055828) (lf 10537361549) (lf 10537361549)) (node (lf 7047094343) (lf 12819005460) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930661) (lf 1062939679261130788) (lf 68727060930661) (lf 68727060930661)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 8043555121041219354652) (lf 92919873962120) (lf 92919873962120)) (node (lf 46734814781461) (lf 1044956066809110620) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 129755526299716) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537279629) (lf 783715955829489692) (lf 10537279629) (lf 10537279629)) (node (lf 16308986035) (lf 9150449846254446313516) (lf 16308986035) (lf 16308986035)) (node (lf 1567303803656110108) (lf 9002956938666584981512) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727732084845) (lf 7748524331441874059332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220741) (lf 1135014320695902262) (lf 1220741) (lf 1220741)) (node (lf 16980123821) (lf 981897974504915022) (lf 16980123821) (lf 16980123821)) (node (lf 7986798631) (lf 129752305074196) (lf 7986798631) (lf 7986798631)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 1135039060579942512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12101532535098593280008) (lf 945846088077295652) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16980484325) (lf 8560262117887677497380) (lf 16980484325) (lf 16980484325)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 6420241649148895789096) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587207) (lf 7453223270889304653832) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 14764703824) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 134152365310100) (lf 8855274920576303972398) (lf 134152365310100) (lf 134152365310100)) (node (lf 17181671640) (lf 91268860657676) (lf 17181671640) (lf 17181671640)) (node (lf 139104664527069) (lf 9003056050843736145988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14563860629) (lf 105564055699520) (lf 14563860629) (lf 14563860629)) (node (lf 1441187619047669792) (lf 1135039055815114836) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 66528037642281) (lf 8117513229723985657876) (lf 66528037642281) (lf 66528037642281)) (lf 3522833)) (node (node (lf 1368227) (lf 6715389541134645952528) (lf 1368227) (lf 1368227)) (node (lf 15906463885) (lf 13154115652) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 127554489745446) (lf 16040943823) (lf 16040943823)) (lf 3342661))) (node (node (node (lf 9731907719) (lf 3441023) (lf 9731907719) (lf 9731907719)) (node (lf 11611234469) (lf 9297978760649094119464) (lf 11611234469) (lf 11611234469)) (node (lf 1108004270018969750) (lf 9127460872) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955258445950812216) (lf 129757942218856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79724190736521) (lf 981879287706239020) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 1135002771931168814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 1098993765584617552) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 981897979403911246) (lf 12550627475) (lf 12550627475)) (node (lf 15369543813) (lf 891787499385962504) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621449384) (lf 111061680865316) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522847)) (node (node (lf 30239724216359) (lf 837748701165731856) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 972875382422962226) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 129753781469226) (lf 132507192107241) (lf 132507192107241)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p26269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c3d1479d90961e72405c8611015204e43088128fcb21843f2485390e221ba40ec8711039202643888088f7f21c43df483190f620c23a2c87b0e89206e43d881a901f21ec40747f590f61fd23dec87b0f7921064208852904f210441347bb90821eea412c85910491fb642c87ec8e9f21643a747b990d61ee2417c869105d1cd64348734900321a440046fb91021bea43ec8850df521e643e86fa906b220c37d483390fe1bea418c8790df513be41884ee905f20bc277477f906a13ba3bec83309dd06fe3be81be8ef71dec0df47778efe06fa3a2c777037d00363a2800c8e831d04006473d8e7a003239dc73b00191cd639a800c862b0d3c18a4317869e0c5a18cc34f06311276269849c88cb1354232446789aa119a235c4d508d511a626a84688803135c20043c786de0f1a1e5c36f07950f161b783c4884b0dc4212438186e60e027e1c1df1f853f161bc8fc49e9b0dac7a64f558a3a3d527b9c34f1ee518361ad860c9ff314a479642a386b60a8a154c35b055109a60f0826884db0784136426b83c209aa1e9c37707a50bee1ac82fa85ff0d6417f430186b20c02215c37908550c9e1ab8326843b077c10e421983be086210fc1df043d09be0f0826e885b0de4216421783be085a1c8c37507210be61ac82f885fb0d6417e42c983c60b22138c1e104e10e4e1ba8392871f0dd41c7438b86ea0e2a1c6c375071910c61bc8430851714c41454fb583c23ed27a9c3591ea53fde0828ff580ce086a152c217043a153415247798ef206fa3b3c82b0ece04c27e6c1511f9a059a40bc82d102d1ece43087b29fe719043ee88549fe33e9442a4fef80ce3fac10d4fed8b5e16dc286429f8e220a7c0e54feb81c6037c014401f89fe007c10d4fe986b219940a782fc885f0de42174fe786b6036c3064fe5839e3f8e0b881949fc3110476a4fdf81ae072a7eec5250af51dd63ea87749fb705d4354841d09390e0602383809fb315242bd4fd78bb2175c2864fd586b2053c17c485f90c2217a7e9cb2b1666107459b4fd18a9215da7d1c5351f453f3e6b38edb087e3c2a217c62b085d3f367908fc31f9719ac23f4fc99c82350421f8e6e885f0494217449b82e6107424d428b80960a2c0fd4fc78382059212ac585011e13bc12a88350f331f1c3cc4fc5823610c27e1c06304393f062a8854d0e210ace0ed82b29f7f0de408d842e9ee31c8c7b84fbd86f210ba3a5c82b0e953eee0a782fe9f730dd42a3838e9f6f394472c83f71cc93cc67638ecb07ee3b4a3cfc1df0a9208623a3cf310f3d185e06682988a7f14fc30b82ed09de08243a388349f6b1664052826e854f0d6c1534fb385463ec62f285e10a190d9e39983669f5f1c5c363479782a211f212bc36f0b0e1e5c0ec809304ad3eb628d837c8fbb20ac3ee4fab838205aa7d4c111007611047a38fa79e8204c27d2c82b0ecd1da63e387689f47014c0fd4fa18dfa3e7e26784e0997b32f4229843b197d32f665e844119893e7627d84fd0d753c862a98f209f3703742054f9989aa1fd43fc887b10961d5c40a80f9035a11a27cbc5cd06a6033414b484590de21c44224f9581b6040a7c9c5cd0b4217e27c8c71906c53e3e30a844d021e04c41598f8d8f521d827c5c73309c53e2622681309f0f024c12a47a990d21ea2770cf870a4214747704f879b5a14646d742f386a20bca7c2c52b03f50b160148f29058a0bf27c1c04b03f53e0643d879e8edb21c43b64f7f82a205aa355c6ad0d5614327bec0db02093dee6c08dd9044a31fa0fdc1dd03f5086e0ef821a9e43077c7904f7986aa0d9a7bbc1b701f13ce60738f389eeb012408b80289ee71aa40ba83169ee3175c3884f6589de3d942d54f6f8a2e07b23a4c78310d61d2234ec5dd0c111a6634e86ff0d313db641d87849ed7168c27686429ed31b042d5402d805a03c40594f6789de3d9641c8869105d3d8e36084530c853d560ea80371ea93d8613d8f5f8be23d762c185a69eb7161413c85a6833b03240ce81ca9eb30c840e547d98fb220ee42c883a9eaf20e42d3473f8e7e214c3214f5584f607ba7a9c66f02b60bf27a8c0971ea11fae3f588690f013d4604a8f4f82ba072a7a6c51f007a11541be4f4b8c0217fc3884f49888204440994f478a4207ba7a2c66f02b611f27a1c1331e831e1c3b2c8410ec93cfe3f588690e993cf6343868d0e213cee2ed86088c1b177415345ad813203222d4c68b0d261c42272c5ad09ca16a2303c6070e02183208cc5830b55045e08c8117039521463d4886910a13ce62f3840a9e6f0d6c1524f358bce103a3c9c14f02c91d1e3a387929e671bec2fd88791e6321ec42147e190d21faa39bc7370fc11e564348794906f05440e548058e7e201239cc739106d1eb639f87ac8f2f0f243a187969e5f1fac43488388fe31c5c2fd478f90d61e3a150c35b05411d0e3a187f08f1b21a43c64f2d86e60e023adc84b0eb53cae0aa815900513ca60ab815300513c9e0a6814b00513c9606680fa9e471824292860a9e4301bc10e41bd837a06dc35383190d923c7e3de887b10d90d961a683648103020404380289e3b02b40794f1b99c209ec6ff4f1999aa362c13c8d709e2f09ec6804f158e020dd41bb840e83d707540f54f138e063326033806b039531167898c45005a00c46644c459e26313401b8c449e2700bc01a803b188d) (q (ReplayFast.packedGroup 6 0x1c2c3025103813e02541f647498e9207b2880c1870d7212b287fc72b0d2d43f606b80d9005143ee0bc817721f3021403f8028a03340641b150f782e243d635383169e271c0478982a6a1e319740a482f4a1a7092c83a45e181b617848698f36a1d339341cd8e3c8bc3036c7ca80990bc243a40f08f790dfe0ca419c826f09f614148788f7ca1e708bc6c450f18082018c7948fc28e5b1cb47bc50ef9b1608c473f50ed98ee38ac1198d78a1d7435c0144f299e5200a415c82fc8bc30ca419c85e09eeb02640f08f74a1d33de41aa8f9501320ce406d8701054e0ca4137808b0a0a08340f080bd0052045c873cf2702c917ce37985f2a1cb33f413d8d88a1c733b413d8d78a1c3157455150df9b0a39d413d8cf8a1bb056c24050db9b1a3c5c74150d98cb219fa86bc123023e072a86ad04d029e0b340b450d38e023de2868cc890736393a511c35702f6072a508ca110826105c5a84a119446104450842a984160aa2867c5e701ce1032866c27517710bce0a482f2a07f092c81f50cb863243263df87ca8f3b02643cdc58f04d909f62e6824b04fa1e6c3ce8f810f9e0a5c0d7901ca14f02b466a50898d52429a2bfc831211115f62be84f10afd3dde0e6875d0ee63dda845d08b01f1431e02080c8a18b015c10450b78bce42da861c2a1038a0c02860c59704dd42fe35286c8a17b056c23f50bb82a211fa0dec24b037942e67f582a689570de41bb84aaa16f039c15350a784963e5c853831885e7197417944af9e723ed480043d187a2061425750ad879a42b27c7c717039a16840568f8ea0cb41943fb50b5829219747c850b382ca42c603880faa15f1ccc27050ad8dfa1c0425781c3081542ae8208196a1531dcc3e150a78f7e1e82821c1710d4e410c0cb50a5809216b2851c0490191097612e8f36a1430d3c3de8745062e050415582fca13f05cc24e509d838612ba84dc55300de0e42800c0e720010b16162823ea133010c0308028a12f070c0825095829e05a2162c105049203642b4821f0a1a19a41625093883a1262848c365032e423e3b987d089a31c942684f638e5e3d8a846c17702f200a2845c75b0ef5422642185f8a10f158403d8ffaa10b1d5441f50838e324122840c6670e210ffe2ea83fe8c4b1894388507f8baa0a5a39cc7390f0541f601c80b4a0f71cd43c081eea0f31c641b25077819a03e283ac1710d4e0c62839c72f09c141c62c7826aa0df14cc796506d8e5e3e7a835c71920d30d94364813b90a61f2a09bc13b026e00a2833c24b063141964098468a0c7123c7bf5061815a4182818c7252061178615082a70bc209ba830c0cd049603e47cb8f810ead417e045904f20bb07140b2505b9e520bfa82cc0d50801415e35c84b0a0ab0e14829c65d029211a2828c5bd0c0d413e0458100a09b053c17e504b819e10041d385faa0930d9480c80f8858f1acc0bf82c7064d411e2e6901f109e17e2822c3d307d9410e36490418eea21da673c27b19cd40fe0ba86a9063140f611280f2a077065c7f780f8a07307140b3503780c6086a7bbcf77032d40d62a4821aa06740641b244d189a21382818c4cd09c13ff62ed80dd0c163c8c7fe840ca05f05f4257502d8b960ffa815c07b01f540a62208ecca04f05cc25c849f8d4a127a812c51d04f63d54811cf6d0b554026353887b0b9a092c4218f810f7a402414b5021817e040a0dec6a70d9206f44368f81052d17f60c386b9095d17de2fe86ed0bed407e0e7901d8e3e0d9280dc0dd020540663ae87d0a02f036c80150158a4e15ea809c8490bf540460b88196a01f172c1c28400a01b1ba41b2484f8fa6213a805c385077940260db8318a00f0184046500582e61a9420e849ca007177479b50018bce3cda7ffc5291ffb151c2bd4ffb81f61d7c2fd4fef8eb61dc27edc8050fb53f36352849c9f7721143644fb3838a05aa7d6c22d1b110d9e1aa83669f531f743be47998f321dfa030c05f00c2072a7c9c7410ef93e460df88349f1f03e42fc875f8ebe213a7c4c5db08193e1e2ed86029ee3033c07d4f6f9af6147c6c64f69887a34ba7b1c5bd0d393d1e2ee82a29e4b1b1c28c86c8853f0d6c14f419d8092067212ac1d904a90b161ac82c4854b077c1524f1d83be3f32442c3591f7514fe0eb853e91070d6c7d941db83b63e3a440c1df1fdd126e269849a90ff00bc7c4487b8e2e3e4a438c5191ec521be28c8f6890d7073478e486989a63f6a356c6ad1ee1095e04982568c2f0d4c30b4861869a3e4242cc1d51f51212e1b58fac905b161c7c3482b80763d1a410c1d51edd0ac60ed82b083cf07540f3429786a60a5a12cc1d904b11f560e88f2485eb0d4417a420983ae0822103c1d7040d0a661a98298852b0d4c14a43c986de0f2217bc35105ed07b60ea81ec83d307540f441ef83aa07ba15ac1db05690d8e1a6836286c30d341b0435f869a0d7a1bec36b06f9108e1b88422870f0db41c3442186e21082213c371084d127e269849e87ff135c1ff449989a612623bbc7d50eed1f4e3ea87d28f8b1f543e247a78faa1e9a3afc7d50ebd06fe41681be901b20b44064773905a1dca3fdc82d0ff51fa641688208ebb20b43ae47c7905a1fa2006c7c700191e2e3e3878a8eab1f1c3aa47b18f8e1ec23a0c82b0e8120a641588288ea720ac3a94849909621223fcc84b0ff11f9e42587e68f47) (ReplayFast.packedGroup 6 0xad2601d0d71f792e8639584e0840f0174103482b84f620aa212c4ed08491d3602380530056106c6018ba118d21d3465e83e107aa32ec6638cb504f61474602cf55176b02442c191688e9b014c0238ba118d2300c088802b00221d3430c8c97176a30b46028cb4976b09cc13d8275198e31d42c78bb4985b02445d080470056300c0298c690e9a139c2768c2d031e33141f08cbb187a331a616c0910056300c08880b502661d943a8474d808e2e8461a8cb500a631a4601811100561d3413d8cc707c233140c78497185a04ca3a6c047174230d465a8091180604440158c41198a063c24b874d016931060238cb50122014c634802b07c232ec663851d0b0630f68b48f548e9b1094400874c986b014c0238ba118d2300c088802b180b0f5c1ea8cc7198a063c7a18f549743300c088804700a600ac008861308822e841eb83e1180a075461e818f186a3d243b087650f521e1c415827304ea31c42c7826f061e0c6c15a8c8e987b11043098111026221643b0827304ea1ea4639858f04de0c3c18d82b5192530d622086130222063c24b8f49185b10944008760980b044462f8c65031e125c2128803104a12fa5d0c0471912014c601804718b21104088802b1741300e0288047189d2ff63608bb789ca20fc3c58f54976b0c6c1374bb1851e0cbc1384bad812202ca5d5c0910b060f225d1c27b10b12e867d38f54961719bc86e4aab89423f12371c7890fba17be01f852306f90c46146835706aa4582100c20117b90ac6290861503da0acc3d4878084032ee46098201171d093e83c87450f9108065ec82010a4600fc5e5824f05620c44228844f086e110c5d88bb717562eb4293861f0d22194c35e86e117462ed411182770b0a169681181ec8623080412782b117960d5c1ac8355173e10fc22584550b4a310c61e8c2d186a149c30f86910ca60d141a386e118063104171827715562ab45198ab50622073c38e90908b4b112c21f8bf317d645e45f642b1973e043c22884550562069c5f842b19796089c291803f03da1e1441d87810f520d5c1ac835505620d2c35e8bf90dc61b846018c4105c609dc2c285a515562ab451985ef06220dae0e79090856315543878703051a18145ed8bcb03fa0d641aa82e304820ac453b8a2914f60c440e7871f21210806100824f979a0936140914684032f645cf820117422fe2100c10f0a4600fc1b58bcb03ae0d5c1ad8615230e20ac0f682731616080410181ff15b609341278f9297432ff45d08523007e46ec5e58b0b05c62e8a5fec523007e2f2c1ab835523862ff4087918d16160b8c60286e1235d2c2e1ab835906b62c2c569824b156146361468bf497fb148c01f8bcb231a2ff28dfc115237d4716291803f03dd470e13b91c18a4646e601f91b8a37f186421251bd85c60c2a8ddc2732373461c0f751b78b0a16aa433c7d310cd46d638e91b38cfe219c3e98362a3631c741b151af8696062c8d6c1330eca1f6c1be51a18a3e00f48d087df06f9468608791a0a2bf457c42a51ab89e646a62818652a107074484151a78a8e459a8d2c4eb0565304e60991a385962ee28d0c7690261467e39a8760a33b00f422a8111232b04c43b287db1e99304e8ca85230a420b3c609519b8b0a169a8ccc37d0fb2169a8cac2cd173e2f6c5ee9151232a465e21f8beaa32b2f2c01f918ca327461c0f55191888204447d3518d844646328c7cbf9087a2faa8c6d18703d92dee5e58223044a2dea8c5c6750c814626164860f0c81461e8af8788a30b09ec0f5516f8122125c1e54fbf83d22f867b685a697972f2c7df916f17c20e7c5f34fbf9f7e2fca8c1c61f1f7946062938f2ca2ff04440984fbf86b22f2c1ad879f04762ddc8bf8bcb22de3efc5ee517f86b22f2c1ad8549043e003c7fc517d8a0609c28bdc6910ae945e616f91578a4e1b8c8ab51778ce215d27dfc39b17c12c561818b148e73187c7df45658e7215928bac599014a09c28aec03110413fc62c383c890ff043c8ae8ff110fd4576289915ca2e714840f6517189ae03540df515d8c2a45728b7c35906b645b62a9806f043d45ae28e81ef1eda04628b4c7810f121e143f0875310760f2405984150b4d423e8478194a2b702448ad516788da45960328390a2c7024c2c383caa2c31b940d3834aa2bf1f741be515d8ce61134320515b8f1245663a980b48c7b1e1c420863ca2af1a448aac61f0ca5454e01d8130a2a30d5c1ac914f824a18ac164514d80a23fe28a5c1e7227b44f40595149838e05928a3c35706b644e28a2c053228714d4796507186ae0d6c83847678c2a043c3b38305227d450630a810f22821d9e15987670f5d4506183913f82623fc4320513d8e9e1e1289dc05120dd44e604c8268a26f04442909135807604c47a081eca267058c11f513188da3efa897c46d225b151c1c8512b8c32045421151298c82449e4208786a24b014479651238a660e02890c6150c81447e2948380842f0d641ad8063042d44761a786a71061446e38f904983a2412288cc4fd071e10a288bc1e103be0a8a214c42909011cc63988f78a22b1ca42b986048c4b18a431251138d4e1b22160c2c1024e187c16f425d80523fac12e5111839a065a887c15109be1bfc23f510d8cb2122433d510b8b9a105c2fd51098e5e138a883c76102610ffe06a83fe82cf05440b351058dfe))) (q (q (ReplayFast.packedGroup 6 0x1afe41886bf0cf54abe32d83051d9d48b638d8b2a9f7f16147df5213839e3b3a794c70f023b047491645e98a02141c2f44eeb81ba1022767c71d242532c66588f28996f164c1384ca3994632dc767839b1dd54ab62939266a557152c1c5529f83c207741474b35966a122494f52a98182041a94ec70f0e0e1c0494e52a7812e02540e5528f8e1e4a3c9268f58a54b01a41c7522f8cb20e149178468a547164c13652a18142072a94fc48516592cd659a848b16514a767e0821ea50b3c9c9428028a53725d44ae896512c2250c38a863909ae1964938529983c2078c4b3921712814a5e93a892ca46f155491b52959e3e444a949c019071d4a461bc910113714a3e2c9826aa51b130c880528b85960922861c1e103be078c861528989264422943c5430af13b1600e838e9b633b146d8528582720592941c1df03ba08fa33fc1cf10c2219c33f52819da2120293fcf8303f60114083527d85fa0bec0ab821aa4f707140825279838a040a924c4bb249149de2c485c2a4eb077c0f182faa4e7164c8b45271a23a1a9c937c86d0d8d49b626a90050d4a49ae40e8878a4d3150c2bb52678a8615d22efc5e30bbd19fe38a86390cfd499632490fea4c736cc8f990629ecb082c931463b8c763d92931c2bb05f5056623e847902b20e3a930c37906ea11e292fc1e306f218ac286525d85760bf292dc7fb201d47e618291f8a4b3130c254525785764132901cdb7073636aa81bc413019e40da8fac55d24051a160f081df23e91a0634286eb0d0141968328aeea4ab05f4218525382fa06a2928c6a7249f18e4363524d813a09b2925cf011d9e0e647755037829240da924c6c720820652832caed0c722b9281bc3850cba4192762cec51dbe0e7c7634ff7a06e3fda265c4cb205d491e3de90d2a48b0c6c13552438eba1f0a920c5b90c0d48fe010801b01d148f615b8f52a477056c18052398292119a91bc071048548d616482dea4670e546d55065a0ca10026ddcda51b7548c610582409b633b147694da59b623692917c1b90801368e1d983a71b451d263a4807ca45b04840e5522b89f213dc87351e78c72479a914c15b05fd489e01f81ec840f150410349e3882e10444f15225839e2182911c81d0f95298e15b8a62a44318d441747eb82e642ac85f419b8fd60f2a0ccc1990356066a90fc455238148761c780e30541486e5ae8b2b060a2c4a90cc31b05bd29ee545830514f501ae035821ca3f7025c8fd5217830e0c9a90ac06f0435484e1b188670d0548460d380c8a41f01b423a8390a41b2cac59b84b5167533160078cc4a3f7067c0644c6398c647ec62d839718b947ee1d283b11b4542ee16782fc9b67123c85d4da981ba0412634d1fb18d1318e6318da9073636ca3f1c385201611a440787e2a40f481c533520b805e316a904c32104dd481e1c28a6aa40b0e1423452038ac629b2900c1c5020147fe01080c8a3fb082c44251fb873636e28fcc65b0d053ea67d48f4ca3ef01947dc51f581b60a828f8d1f114d9467e8cf8132a3e701941c751f18aba29ba8f7c10f2255412e20b904a9f7f14747df425da22e097212ac27904a9462e289918a9ec314747b051eda1ca39fa823c71f208d3bbe2a18eeea30b00dc8c251eb807607b2415c1d5105547a601c837ca3cf146c08c4f5f8a223d7a8b8c35322e13c4e0718f12a3cb074483b500f8822403a802c4b72009126e25b849a9963055c65844298cce10a2887c48f221d41e60e79078905b076441651d3808a474a3cec2850f393e2606e8f88a3c7070c08151e1873e0eac6d151df82f60c9a8dcc52308a246e28bcc515007e45e285ec66f2179477629386911fb1476e2a185450e2147660ea87350f02079a8dec2232379475e11f852b048d475630383e5020d474e11e8f84a3a31c2c383862d1fad446627f84f70ae932be036838c9947328c1d683a11d81328e6578395194543ce0e081a89e0b006c0aa91189df716441e94eef8b1214942864ed18a960e3a65cc069039532c610882fe995708d48794ca79da2329c65c83a71961329e7688cab193e0e7c6534ed19dde32e47688cb09ddf32ac64e4ed199720ee475e4cb199623b4265cc3ad197136c61cc83ab1b613b167628399072a3c12762cefb07563bc265cc3b307363bba658c3b907423b12655ccb119720e646554cb187560e54658482581ba072a401c8251005412e2e580cf0fa21f3c3ae87fb1092412c07d45df8bbe14328e7c4c3239b42b427051cb819e10542e58400a3931ccc26f51c78c42194a8e1c09904dd46ee0e79010a2571854159445f88be44aa8d7c1a101320a048514f4380763d0c0f65199822244d28b7c2370119109624b842522dd46560078f2ca3271e247d2812ca31b11043205187822211040985127a24e07b28bcc23103d94576119915ca2d3026413651618a6a0e0286ec3f710721f845d550918b1e09ba834c051204714bc796474f8e9e02c2809c517006e07ba410c23110413fce33d885f10653e9e7f9837c9f1b185432147518e7e1f6a05ac0b50ea21d9409a4f49814a16641e94cc7807a4652662c019019132ee01f9192996b0bf417f82bb192f084c2864c8f81aa41fa63ac0c1209d31ce80987ce98e304ec3634c5f823610b2621c0650719310638c86a520d130f628d9198986b077c0ee8240985b043c30a81311f1a) (ReplayFast.packedGroup 6 0x4c6424993410172030c267906d09c2134437f92d316822d445a98639196238bc1828b10a5a7133c27087030e0202e40618f272632123c06380bf25a6288c0ce80e5026d4b4e79683d909e248b69a18406a1d3123c249850109f200741c885751e5a4b62805ce351cbe114469a4b2f849248ac594c23f0a9215d258ec4fd0ae92aee97385470ae9288e1b380c7017e02e406180a720da2aec2688b1d1652280c4f28a19114a228c50e84111e4e16845078a2313de0cc413e89fe9653031c98c934106ce41b458e84cf1576138438984930172030c0538b2903a2105c4ce899908263c9c5a08a2306ca2bec3e890e9019a1d740794b29882e2caa58ec4cf1ae92aee2678d7520da133c05380c3017202fc063934126320d9c249922d091e120c8748abb25a6279450c88a51436228c50a855d1e4e0d1c1988a1d13fe168480485f713de211c51187e52016283a55dd06d018602e49a093190926133c063836721d2123c241934f15762ca44b0895f16563c9c2ae834706622cbc58e85a1201217dc572884714461f948058b22a5a707449a550e980e24ac40a5814d25a60dd488c90e8a5a74b4c976522da45a1c7c38e8b5ca45b48b49a74a2381ce288c257534f9aea2cb298cc4cf09b943b698c930921d93b162808ec4a69b19642449204a69740cc07e5341899e4d0426e534989fa4a926bacd751c7639f422a8d3aa68f114471b534589e213ec2e153239c564c8c6bc5341a0da124c2be80bf0172030c26784e10e064d029a1c39100d2102a789cf2704de45a40bd8a231e263fac09b831b024d4d069a08f2d26860dcc27c813d21cd4d0e0cf9006a6834b6497a933f80ca023299eca950aba2a4a99dce3b1cd210fc69d5339839a02b43f553378b16170a99ac7070dfa18221ffcc8f07fe1fec3d246ab8ad215bc355533389264cc639584e2a65f15cc8ccc7290c1504d6291843f233104be09a8003025d4cb62a385789d1704440878e8aa657150c8bd4d519a920e646a852e39b1236041cf8d7c9b8b148c6e252578b364b8a7b2c6691ec941662ea90589e0b199c78251858a3a4612914c66924ad132e35784caa42b19bc91444298aa648520aac1550851421e20b9086a653377c1118d88a64f1b8416f52fb8bfe4bea992c52f07014c8e1138dd2a64338ac1d58e1ca63f4afc33b86791d014c760229316a637397478dc3951c913c6678c93151e3609d467f5319a1da2ac6224844b1a8126ce55881ff155126a64d489b3083a2672988c0651da14c2e73c839f1c95100e2a5840323e534960318ca89a1b11046864d219a424c446924d21887a115469040b1831e04cc00480b09ed34c2c7b48fc8a62f14c40fd4d759aea35042278d2e9aeb114c2288e4099af360473082271bb129e666b8d08905b0c1453c454d891612245ab42198a9a08623ccc5870f3220b26b9cc771c5608b46e94cd79ae609e466b4ce79aea09dc6734d7599b209e46ba4e0594ca29bc1828a609a13367c68482751c094c5678c82771e35213e427901ca587113c1be4ff18ac615845ae484f909e4b0a049c0931fe14c4e28f8dc6955b0c241838aac9edf08bc6354edd8a423a0a6e2c51b0a2a371265fc5170a3a148c76e4ca98a9a086a650ce8308aa34fa62bcf6f0a42148c7204c5199423144629843d18ad32866508455087e32fa650cca908823282988c43f1b794c3e2f88c889a5709dc695530d9bf209dc73a53099cee115469c50ed9c8238e42268d2e9f5b3eb4643930918b13eb68768fad1ad543b611982251bbd32ae8768cab190e08c462c530b9f92110422a8e36a61308cc1138c6aa60f184c3214da79b4e34742208daea60b3224981cc5904ee31ba973d2e71c6a4c0c63c52e7a5ce4c0c1ca8c7aa5cf4b9c63f530387420eb4718530186123b3a97fd2ff076e0ea463c52ff98fe0ec471a52fd9cc609dc6fa46818abe1a0297dc54325f314942bc52f5a5ea4bde63f8e61076638d297ad2f507560ee463c52f5990e0eb471e50e9a1d20e9c1d98e3094f729ec54f52c9a59239ca979d27b02d54bc672e8c83075a38e2977cf2702d53ca60f18f28a5db059416f81e31e4d3a6e3158e9aa26f110489b514b811e09d48a552eb80763142974c51d03d94b8e28d8ee0a5bb4b7497152e787363912868d0d11c7d4b966c0827b19e94b8e71f8e4f072a398a965d2cb25c639341cb8e3ca5c70e8c1d78e30a5c3321c1d88e3ca5bf36246fe82771cfd4b766f8839525b737bc13b8d7a9be335f413b8df0a5b34b649608e3d072a393296cce351c8a0e6473052d78f7a40fa639c71f18e6407a96ac17106d54b4e0ee81f500514b463e087a3191d1a0638e868106c54b3e38792cda1ae10b26afc55d0bf50566385854b02b24aaa6a6cd5f087a3532965ce731c920e6471c52c9875638e2963c71f06c54b1667e86751a014b0e38f85f89ed33da469b52c1873e0eac71852bf9c4e39cc33a8e76a57b193c34a525d8e3e17d465ac84f2039325e93a8cb482b749d40ad922924ba325a95dc65908c94ae606083eca56f1a940b984b909394ad60608102a5671c04433c48f09c507ce0f9808904911a064338680a52b16f494f405d80ba0822817d29520e9131e263902ea1b3219c86c4fef891e05a2794cf29005103d67f780f49d3704942184c9b99360e6c74d52b1827a059291ac32f2469)) (q (ReplayFast.packedGroup 6 0x2e543f086c110722e0c7b083e317222dc48b38b9697332e04611916718292e562c183c51e5e168a5c1cb8718362e9c8b244198be2308460b8583078a2f0c3f08f3910723d847af85a3172a09cc13b86c107c645a45ea437f876a0ee41cf83d9173213c429a8b7909ea143c1bf83d508312de65ba8bbb1782459c5df44198be22ebc5e183cd083218545bc9165174e2edc6158e9b17fd2de65c18e9b16f12f0e1c591f3170a11b45c14baf9722306c13d8bfc883310645c28b8308da10aa20cc5f100ca45945d38bb7172e30ac13d80371f8a10645d7884110e12ede36085f108da2e5413d8bb6974f30bc2368c3697330f642f883b9073e14d427c84f70a1e13c426984d50c260dfc25e83d517322f0c5c38c1b04f600dc03291f308320f3c40280290212109a5d2c40525492aae21c8453181644c45d2480390062fea1e3c4d709a60f1a403c4d326ad108626984d50c261082401c4f11556200c1d683ab07520e545c58c39183a45942368c3109aa184c269843d0842201c3b48163176600f48bf4803955613c4608839f07720ed46038b7d183e303225ec4d309aa184c21c84bd1006108225ec4d30d8210e425e4b6f813600a2555cbdf0a5613e427b84f50a1e0eb41d48395178e2aac5c28c1916de2f048fb8065007e2e9c6158c3b06fa3d342278baf1f8a30dc021811b094a00a40708f4e9877019427c84f70fae1f7c3f0878b078a308c2028c3b175e010c08d83cf005130ee5b784f909ee20ac5cb8041013643aa555c52b09ea13c45558b7516fe00fc5d38b8308da0e44619c01b1f792e9e26984d5174d2aae29584d309aa30cc5dd803f1556305c5d3c43d0c264d544254aab807e13d42878c3b172209ec8e291c1176a113c22a8c1518362aac5d34c3b89a630ec42587d70fb61f8441383c5182a0f7460d93578d8212f261dc45502c62e9a619c4f1183f123c8b24b9d82c62e725e3c52b0a4a143c27884d309aa307c5e38b8d1876459401f846d186610f4309837d26ab3f6c21043c589ae134c2c183c48fff08c48f543c781220f1a20cc4d70f0e1ffc0f58419044203ac0465353823600a29a8c48f168d4d3e39784da8c331864159479983b21e628b7c04500c645ba901c3590cca1c42633c06f18cd43062b685670a19368e664821e98b7316c6d1920298cf154c1c74c5b98ce316c1cc8c5c86470c8c860534189f613cc2bd4c7b872e31ea24ec41b09394ca631386230e214c8e2a4821c9e3f3c7c18c461d8e2a1a9c83a8f1f0d8d186e30e861b0e2143660e8871d21b20d8a98cc1cd015a065a815c1d1082640aa985c7290d394b862928574a1ff198432f850c8ebf105c38f87d50ebe442a7f6c7291fda197c3238694a033074480c4fe9829e19947f4816905aa43fa7fdc1d1019e1c7c2e584151ff53cfe5d68f3f1755406680c80faa1e7176c874c72f0c15284e33d84d18dee17ea0bcc04d1ff105de0bb8c831ce60ecc71c4177a5c20eec1d78c78818f133c063848f09b9031e83684cf018e0d0c09e8347142606a45d090f302ee02248744177899e031c0bb813d035205f40bc90f318862e84836857d09a14bb69919329046208ac6b544d1a5b2011c26850f3899e031c09e90f302c94b4e21d920d887235028d4c54f0e21464e8ed8574a1d3020c846850109f215d461a5033965215f278ac549047d134681983d309e6163479683f282ef43a426784e10e0210340bb814d00ca4ac20bbd0e9099e1384380840b079e103478a84d1018e41b41c88501026e06a4879817700520d0c9a283f3008e0592874c4cf018e070c09e81a8a0670fbc81183ea9937326c7504fb787363902789c489130905ee09e817a9abf426c15385e7255505ee26780c721e6059409e817a84bf445c0148feb00c60a9a0bdcf9f018e133c0d481c302f205f40bd8701054e3cdc26e8701091e357c84d828304be10341e983ee9abf3ed4137858f09e60e041f84d5b802a00740464d5183a2213a5a9c1d106c928960e8871f20960d923a3c5cd05321d1c511c71b1abd284e1bb83730a0a13dc2e183f0930b172c38d855d0bf6211c426881316a5131e6a88d5a833f00ec8c981ec818f04f450984cf018602e4063819f144613841b993191e5a13cc27c848f09ea0f6437e84c708563c4c27892d3071614d429483e5017e41b49718985158a2d0450c841325f926165099319091e030c0cf8a231e5a13d41ec84cf09c21bf4263842b09e20dcc27c92d3071613442948367092602fc83690e914224c2c90689851f6e104c31c8a249427133c06180b9018e067c51184e106e64c6479684f309f2123c27a83d90dfa131c2158f1309e24b4c1c584d10a6a14a41f28493017e41b481992e3235243a45098a110aba3a028d4ca0f13ca104497e4a13a1d210445088639142543a672f8d350876396a819c4cf018602e4063819f144613841b993191e5a13cc27c848f09ea0f6437e84c708563c4c27892d3071614d429483e525c6105c97e8e651a6a216472d42c18a120b02658c81716a71fec9174b2f83a240cc079419f818e4c6483680c301724d0424984d1027a133c58882d9165e05840cf80830582194c2788527091e459489192d88583142c160802896a314b48d485c296230ddc1b9850509ee170c1f44985a0da030c98c90e9099e13843808b1106ee0dd420389849623) (ReplayFast.packedGroup 6 0x296e27d84f30ae9295e85e84292429287e33282fc90cf0ae417c483d9fae1812414c51d17c2461240ec7290c11201634890148e730c0c0ff8dd28df3076404787348d631484893930689633bdc21e8ef288f312d44344185896e427a015c81d1021000e26a84d309ae00ac0c29351030a123c0014477859e3d4a202c4171681000e26181850056000c99990af09aa135c5928b3d09061be45a49031018e13845a58a570dfe109c587814f21750f162a3838a830b12c400183c50a6600ac26b84d309aa2d1c26e84cd09c64cc437f86b10ca506060c28180878f01045b743c5805610141e391f708f106ce40186c4816742ac363402b81661ce41e287010dfa0f34203802b08ee000c16d81b302d11ce60d983c501661c0437e8003079a102c01581c50e7205a20d9c3c5036602cc38086fd00061a3c85683cd0db2101c205802b0ca60384236913109e23ef48b3801324551bd690a86ef847615f21e2c0b30e4a1bbc33881b30dfe000c32986f507891bbe0d980b30dde1bfc37ac48f02a205a47e287968ddf134c26a872b16c506ce05980030c5e1884402872b0e661bd4241848f0dfe1be426981b30dde13545988b6323661354269883d16611bd605987330e4a1cac40280030c421bfc31786f509a606cc37784d510522d945988b6309ba12cc09d883d860a413458b413b8d8e04ec8d8482981661cbc39580030c3e13d427e87010dfe11f42ba81c509ba102c1ea83c6900f1f4c8d848058006187c05987010dfa0f34015c4070056102a059c8670166134c26a91cf16a902ce27084cd09aa02cc43384d3239e2d92059d1cf0165109e182867e8167000c0598671084e194c8e388670c5e1be437a84d30dde13547cf88070976138c24188290c36176c4028b6090531be426984d506aa0d645e58b6d16622c5c171867e884f219c1e2c0030a4e14cc27883c522ca109a402cfaf10e6217c402480789a613548e78a5a900b157433d480390ee1fbe3e983648167473c05944218a8e4592059c86709a6135405943c588420f14608477da24605923a1c49109c510861d584208e6f13e42858652897b149c3294427897a0eac21346b18c3e1e5a1e3c3c7181a0ed460843c787560ea461c4003878e000c258c4c309b906060c0802888f311e46068395183111e61ce83a9180d106638085db0d2e499a202c405181a0eb45c24405876e0ea45be402b83861014258400389a61354001802b01674ccc5b1402b89aa134c358800316ca2fec31c8b5480071cdc1e3841908fa138c3978701266213740e284790d62000c5fd80b30712102c2ba83d500551cde1e386b58dfe138a358c3c709b71c9426684da80570f1c01586b088331cdc1e3802b00062fec20c84e3221240c438087030e56137486b80b308623e6c27e83d50aea1ac661c83a9182110661e38bfb09a6106426d872b0e5e1c9435a4419878e138c2668737078e00ac0018bfb09a61c04381872b0e5e02cc35890d7081a102c20b842d07122d642ba84188e6f0f1c5fd84d32662138c39787250166037435ac6b1082e2d645b3863916d102ce26b84d301662cfa358ca17143e18e45104419883230e41ea8449182116ae20384090e1607142404559880e1024383909c8a1f061c82b43c7a666123c5fd83c70986134c26a8b63099a2d5431c8b64878f123c1e391cd091e2fec26b84d5167a135c26a8b490c7240c45a540b389ae134c05944e98d621ad428644bf8bb6102a25ecc1d072a304220ccc3f089e114c608912517650f1e26a84d317f62e845b18b5509a6135431c903116c90f161d68b8a870f1514333850c81672d3431c8b4e805700ac25f4053821244d2015c38701662fec289800307020f8c79683d50056014402983c707722e045b98b7504f62ed44154387878a0e1c001838108310e1e1dc800317f612f42298381070d12f65fd8513016617c43608807104e20a441e88551ed50f1628784e917f602cc1d585f10a26303c25e86c118162e5460483b916fa459c27e8aab0789143e1d58003073e0ee4603838116fd13a61da8bee897f0eac5ef4427873e301a059c3ab01662f7a210c3b916f90f1626984d508da310c1e68b54816702cc1f283e107ae000c1e2838117f6106422983b9070d10661dc8b86878b000c1c083c5078f0ee45b843c587020f141e383b917010f161c087ef104e0ee45c3838109a612fc0c78387a24a2dca1bfc04d1e5902ce001838107722e32005c72b09b5000e5fd8803000614bc5fb40038a5e14d429484f509e6143c27884d300062f140598c39076e0e745c58c1d23e6002c1ea83cd187e1b042228b5b02331c9426d40b38a6a14a40018bc50a5e13d4279850f09ae135400583d907aa2e6c61f827b006e12f43608c311eaa1e043c487850e6e1d4c414883b100e16ac272845309d2105c5d980b3226200141c38c1c8017309c1e287f30fde1f843c58805104e20e40058c3106fe30fc1f786c1100e0464229827304ee2ecc5eb8fc50bfa470a1bfc3e31eaa2e6a005c4d309aa184c2108427088204545d982cd1801000e29a850f073e0ee41da837f083212f40018b81184a2ef461183e317262e8c0b18ba88007184c1b884d309aa160c1e287f30fde1d0c3c588050842109c220800b00061df42ac92e916ea2e745e044198be214d4279850f09e22de420c8b99078a)))) (q (q (ReplayFast.packedGroup 6 0xeb46564017802e00961b384de802f0fa426689c3098626d43528bc5096626ec0e78017120a1684835401787d22f140e784cd1386005c26189b50d4a12cc1b983772572166c835401787d22f1426189b5099a270c35284b312d20dcc1bb88b1039a005c1f6859b119213647bc906b09bd005e1f48bc5098626d40b984cd13862fbc26784b3004a005c05380c906d62dc21f4d03107d11dde1ba83790cb21dda5fbcded1af209d467644ff89ee13fc3988574926f196c49b4bef8e2e1c544dd49a589aa134c4d243eba0e60faa588c37506ee3baa1f5c37306ee0fac0608b1097bf1cbc30447778cb61dda1f4c37306ee0fa4588828d07d5213e2e5884e978f15cc1224b69838205a24b4cbc716d225a25e3c48512d3120c4b48bc697af0e1482c4bd58e3e17ea5b4c48916d12f1e4c8848b266626aa5e2c4cf11b12dc619c84de96d34ccc4cf4b0ba11e2d4a4bac94f0a1e26924b8c1cf02e606524b6c6a50e321b1a4b4c37506f2167a4b2d0c921ed2586056836a9287250c6c2495da61a36124a1cdf904ea33e2332c523244d0bee33282fa8f1f0b8c3c781148f5703ec48d478f8f561e3c02e4767806a1d9a49fc5bd0af124be1698e14919323241ba931a81eb06640e680f4915326a420b88a89223075401b809120f523de2918cba91930dcc71c489f806214745f081ea90670b5c0b647eb8a4607aa02ec54100b91e8e0f8823e8eef24fc58589ae8bc3029c29ec59b2629137e26f903112e91416045810689bf137c06388c889bf178407d891106a60dcc1bb933312e2137c38a853d0f4620cc418887910da1efc86988f70a0a073444f80c125720fac2cd84b30d9114163d1933312e21c542f0853d01f624441a984df106621e43df90f7055621f40b8850506ee0de43bb87eb12ca0524497894312d2130c25487052099250e07d891106a64ccc4b884df0e2a178429e883310fa1e8c0b885050eee250c3f5830f0d7a12e494d49438fd625949998971239e25a425c8bbd12c120ce26984d712d2473c4ae47a38f46259431ac1510c691e8e4b681ad0f464ccc4b887150a7a03ec48883530bc2137c1bc83771286143c4b484d31066204c9a6496d8bc20de41bb89430a1e25a40b9933312e21c5426f80fb12220d4c29e84d310fa14143bb87eb12ca49b44b047eb828218d23d1c37906ee250c2878969097205cc2f0933312e21c5426f80fb12220d4c29e84d3106a1fa424f86fb0f4620c43b5837512ba06c44b68eeb113e4c6412b8f968bc30ddc1bc86a7178914f607d891106ea0ddc2e285d5080e2572282c0fb12220dd41bb80cd01aa227c775895c83630dd41bb8bc281f703ec5b4903101f62dc42f0834b206203ec5b885e112ea2f1c4b68717081e25742e584d7119213dc282837306ee0de428789690d4a12e419788f70b86168485f886d07da029c3f581b11062137c29e4bc796da03ea5cdc59b014e0fb25b6c5dd16d92dc65b880fa930b032478c40fb86ce03ea3fac14f17360bf23ccc37506f2135426b897d091e167a31ac37506f2123c23d459f82a211ea26fc37506f2196c32c892f1616259207dc0fb113e1cbc26f869d099a25d4261896920da2324259859b0b7a23dc99c87150a7b4ccc4b844dfa0da00941b9801706ee0fa41f585bd019105ee0b886a7069e1c5c2e58415019e135c25d9011208602cc3b5859f0f7a1fd4418863520ea40b48e5853d0f3103ee44f80fb00e2103c4ae896d0b961054067837306ea0de40bd89750e2e329c2aa91190bf62114426925b12c905ee1ba8725099a137c8878ba1090625944c2897081f7227c4b6840f12ba172c20a80cf02f603ec3ab875d0fea21348078a2312ca25c4331848d24c105ee0e6817b1191103e2f3840e978b250c352850f12d1103e1ba837701ce103a5e1c5db080d05f60be84aa97830dd41bb85c50b96103c4bc4bbf86ea0ddc06680cf177d24d649a8b0b13212efe4bc8f35123520f627884fd0ace20f25dec6a5200a1c5431c881b24dd2eee3288698976f182430585471fb92ed617f8bb38a9e19bc8b24baf891e3e2a0fdc33903f52ea66ae843f1dfd2e9e2ed93108b1316242c58710974717042da850c973b43545cdc6ff1ef12e6630f8430972f1c2c380869a8c9b32fc6e28dad0a2236aa323c6470c9a14325cacdbf0cea370206fc35b01be028c0e5409d8b1e02725c9cd9d0ce636824eac9d7060a275204ed09104d602741534b9181ba12fa422c1510cc6124423e42858b1e0a148e145f5908a17d2035c14f00d52e36337923a971715b487f4b8789fa13d42ba4b85843a1e7c0338f369707023c7c94b8184160a9a5bfc66511092df60e880ad26952de625c87ea96eb10fc8e042058f52075c30a810f105e1cd4102912a96e713f427a857a96e3036c8104b6f8e5e16f43044b6d81b6040c397907307ce1822427c415109d2da606d92b496cf184c088913e835f0c7416440fd80864d4a07bc0f7035e03f2268c71b0f9a1f3c42f884909a21a0a5b2c447088a35025b1c71902e612e41b54b61a03e05c48654b5b84d22d5604e92a0969f088c1128c76969b3dbc6e94b4b8cca1a6a5a4c1cd20c12d1e251842a9557147455546199d362c2a08ac1150c312cc628b81e8964b1c2c69282fe962f15ac2b8850c961f4b5c3e445158a2a4c4a555c03704f63012258c4b11d81) (q (ReplayFast.packedGroup 6 0x3ec28484f70ca60da431a8372838303d425a850909ee194c07d80f5002e18e461481c102fa0da41fd871509ae18d41b986a50d8e081443688310cb224da1b9c17d003e0e141bb837912e9081628484f70ca603ec07a80170c7230a40e0817d06d20fec38a84d70d8e21b4418863504090da61ba8ef0840b007c00b86550cb2253c0ddc2b7209906c620e81ad88ce06d47e6417d81ea03ec28484f70ca625a41b9837502fa06c488c8ca71b62492c0b183e9098d05f607a80fb0a1213dc329801f002e0ddc1bc898b128e18e42878eff1302107431a897c81eb03ec00f801706ee0de422c894b1346143c38a899509a61a940be80f512f2103c0d8891b133a173446c40f581f60ddc1ba80f5040a3b8a07ac3eb01f6005c4d1871506f20ddc00f894b0a1e2654352817d09a61164445850909ee194c1b483750786117431b8631040a3ba424b8eed099e233c0dd85cb0ba617541fe899d105e06b448d8b6d0fae22941be91e9006603d20ddc17d06f20ddc00f894b0a1e265435284d3002e1c5422c8969106a205c3fd922f037511764b483751de20fec1cc8ff287d703ec1b983751d7a08161c281bb8c6a26420d6c6370c623ea20bec34d06a61eaa07dc63502fa268c1ba8377018e233c07d897903623bac4ce8417114903ee001899106f20ddc00f894b0a1e265435280170e2a11644b483850822104c4ce88a516da246c1a985d5106a20c43b988170f9211a40d680fb06f20ddc00f894b0a1e26540b984b9002e48944b88197061204a4053905f11cd05f628484f70ca605f41f58205072a10fc4b4837306ea0de40dd84b0840b05f41ba83eb0a1213dc329820487d705f428484f70ca625a41b9837506f210f422a8395075a12c46a98163195908161bc83951de906ee1d68d5502c632ca0bec1bb099e06ec0be833108b906ee102850909ee194c00b837306ea0ddc1bc81bb07d6117423c863911ba4a4425b8ed51d8610741fb89af0b56262a23cc37306f23b6c76b849711aa12ec948445d8a1213dc329801f002e0dcc4ac89530c7212d476d43eb8a1213dc329801f002e0dcc1ba837706f2143c2ac8959128e18e479841bb840a142427b8653002e0dcc1ba837903763b5c75f863907ee262c58881b1116a105c4df41bb86e6142427b865303760ddc1ba8f31098618d422e841d13022c440d883eb115911761b9837706ea3cc44be8b11036222a21f5c417135106ee00f801706ee0de40dd42058a1213dc329801f002e0dcc1bb8379040a3b2476581bb8c72256428789b9083a06ea102c37506ee0de4102843d072a3b92102c50909ee194c1ba8377072a3b9a0e0c3771df900961848680803f031c00f850909ee40c432988cf004a005c31c837306f23f240e084df004a005c00f88cf0c72142427b90310ca60c3c4b4837306ea0b341a588c902c6326c18288c306b2413437f87050e1636c45b791928383007c0128017119e18e428484f72062194c1b9837509fe36c20d5c1ab1e3d023e40f802b08f10096818801f018e237200fc0172062007c04780250e361c744df80fb8e62137a047c37706f21a7c35492591371009600b834f2062007c4d180250eee0dd41bb8379011e262c20781b1239e24a44df85ab134a26e42e688b1135d023e00b834f2062007c4d180250eee05c404789bf20e6130c4dc81c1125203ec2ee8b6d116a25845b789088383135c1a785d5106a1fa40e0408f89ae005c1a79031003e268c01287770b9620d43f4808f116a0fac26189b9038321a40ddc635135d023e26b80172062007c3bb834f0b9620d43fd80cf0c6a403c4d740258eee25a41ba837706f212cc25b89b9095612a48e783eb20e60704382869f131622d44df848109ae172c20a871b135e32c441a401fa0620d3c00b837506ee0de43538715003e12cc25c84bb07d641cc4ca8459114a267425584a9239e07040e1870512f22efc5e0848109ae20d492d8990803f007c0e78024803f023c3cc801f12f2116400b87150376246c07d82050b96173c2e987ef003e267407d888b002e1c54353817106d221dc3638f25222618c42778b6d107622944b085a6840b1c543538171069e21f493887750fa61f1431b81971fc648943b390f683771a9c0b8834f06e60ddc2ea887d10f21dd442981971736444a047c01f08b2005c38a86a702e20d3c1b4840f162206c448d88a5133a073406685cd08ba06ec43e92710eea1e9c3e28637032e3f8c7cb829921ee023c01a810b04a60814883445d86ea0ddc1bc91cf0b56101c4d285c51f21007e28484f72062194c00b801f06e618e438a86a70d8e21b43de90f7055621d43b9818b061e0ddc16f802506ba46ec1a580a705120fb200fc50909ee40c432981710d4e005c38a86390c3a1b1c43a877310e6202c4b48129249211740cc8fe5039a03ec26f82d712d2007c0b188c8803f00e41ba801f229631a200fc221003e13fc7d643e988820fa246cc55d1e6522c6935886888b3005c1ba837908b1207e20e923888b3196432d893487d30dcc1bc8ecd08aa3bfa00bc01720e6133426189b50c6a26ac00b906d11b2267c4e184bb0a1213dc32981b1130e0dcc1ba8379083a401440f880b07d211641c28ef508aa3afa22cc37506ee0de46ab8d5907ee354a1f4c0170362261c397899f12d20dd41bc812908b2138c0b183851dd2) (ReplayFast.packedGroup 6 0x60212fc01704bd24d600b908c8d57005c3554933802e3fb2494c01720b5249600b90c09243005c977491f802e3ca248ec017192d056e00b815a9237005c94245df802e177a48bc01723a1244e00b8eee921f005c87c490d802e43ea12ec01704b9242e00b90fc826f005c09b4909802e3dd2482c0171f6123f600b9098858b005c1624881802e220247dc0171fad220e00b888291e3005c79348ef802e3caa040c017010100a600b80288a1b005c28648e78aba4432272c6c109c923760f181df1faa24b246cc3391139235619e8906919f2324466c3450b5624f2464c5ab11e1230e065824b1256232419883790652230449c88c31259232649583331279230e0e784b916c609e462048bf83ba078453c48b58e0e182a458c719222522b62e68bd49153033c81548a58a4e4caa3f5c03f0fd5228e3138b46912f2dec5dc41af8bba2e02090c121035d145629185148fff145c3ff486783a24b1a0a9c15310cd223e2469330911b000c5f4488b80062f4a434c0170522032c7f540b1806a02c22c9c593251d218638c9250909f47846d2481f8c3e300a405c65f24c91fbe38e91f88f8b05f46b58d79045231623dcc1dd03c21eae97e8d80896312c46fa4799867623d23c1c51b0b451dde6b88dcb044a0234637476782ea4222390c1dd03c235c2366c1dd03be4bb2365c1d124b91b164a08171118d06ae3538719222606ac83546898d3e1a9435392988d031f247c087d106a603340e886170c6f0bc40df46358e322d4c83c88908a7f0c5c29f83188beb032c4b589670b9a1c5c2fa4631896a233230ec1cf20d517d62fa90be8ba72314056889a8b9f13e428085788a7f094c29f44c7814e131a2d5c1e303be3f522acc27303ba008c0f080151309143e424875b03ba077c2e58f71246e17ea284c5c31e3113fe0f181df02820bac17c88f086270c4c17582ed1f2113de32a830089df1c645a944df819e406224bc1e303c2477a231c89511f2240447a88bb120e1c7c0e8904b20f10d464c988cd11f6257c4d0834f815a2d8a065c0c7019505ee0ee84f903be140411f85788197125c88b870109c2125c342911703be42dc0f08f470542032c38590c303c6070c3838327038a1c042e2850b004e007401180150966138c2419031098610c426f84ef09ee118c05380c904e60d3c4c789ad129a2234468817b134d0d3e24b911703be07847a382a10e16430c0f181c30e0e0c9c2e2834f12a20d44462434f84e6135c24b911703be07847a382a101961c2c861834f09fe236c4de893d039a05c420a8149211513fe1a784d7092e445c38590c303c2077c15080cb0b8a3d1c35384ff13262664466893302ea1c5c0e690b489ff125c88b870b2186077c0f08f4709fe223c46989b102f707340bd44ff90d2023c0ba882311821dd488844f79166226444d88ab1146023c45344ef931224c44bb897b128a023c4bf446389de118c46088c511a6233404788da88c7118c4a88351925625244aa895706a2197438b926c88c713e428384f70b36170c231893b136226f4047899888c707344278463067225ca231c171069e073426b86a70e2e444c43a886d0ff606fc4188463239513de0ee81e11e324a7c47f890711e223ec047c65d011d13be0ee81e111a207342778f19253e23f2277c9a709f2141c2cd85c3109e0ce44b144df8e164a0224bd031092d12c667a82751b01125e27b84ef092e2474264813d24a5125e4928497096a245a24bc925092e243c26f84f7096223bc62085a120da247a27bc4b1092e243c45f892506960de448e84b909be13dc2cd8c4089ef12c447784ef03ba078478c44ef89be12c424b84f7206213bc1bc834a89ef0d1c05f889709be249427784df096223bc24b890f20da473c48f89130b42213a26fc497121e073c26f44ef924a247424b890f014e12c447784ef0b42247c8368b63117d13be24b890f0e32029c5bc84df818e22fa258c4b1068a2492258c4b10e5e125c48785bd1e764a7c48980a70182225c06784132105131e2cd929e89630d144928343117e137c263832f121a125c48781cf10c21f443b981e303ba0b7c09484b11fc9137e24b890f03c6077c7ea890b060a4ccc49044c7898e0d0c45f44c7868a24943178497121e137c48e84c70955137e24b890f123e0d14492862f0e3e0de448686a709621b1c263c8770fa641e2258c4bb122d12ae25c896c892f078c0ef84971faa242a24bc72d06722484398891f0e36125c194890d067a249435388ef0b421b1443687bd09f2141c2e1833b1c5a0ca448681df117e43dc1718de0892f125c19e8924892f1cb44908639122d0de60c3837889031c7480c4479812e040a233c6cd0dd21b2a22ec0170116439a22cc54904763f0a207c46d21350ff6344868f0e210fee5d9888487d334e45b28d3a86c31c6463883608787328c1f483c318f50fae00b86b30d6e43021f4c3c3193a0e7464f43c3874a0edc1d88ebc86f3078c0f086b9064d0dde0e781cd11390dd600b81c501c203940b580fd02d10dce3e7835e86d3124c7f4424f8cba207a00bc01712d2124c46440f58b9a03d2102c72125790706056824b19c105f65a78b4c81f71ee43c140f583fa0a6200fc34d02e6093a00bd031002e0de41bb801f12b2143c4dc80f50c6a26bc20e817d01f60dd41c28ee8802f070407a80170c72))) (q (q (ReplayFast.packedGroup 6 0x1fa442990271e4a0cda059d1cf20da176c00e850105e21a244638967039a02b40b984b926321dac40d902707820bbc4b78715016618e44af42f18d7a0d2c0f181dd03c2074438c83650f96214c17888d3065625841a4816f0d3e0c9a1a4c53d0d910cae35e84bb06a10bc60e8871905e231044ba863085e307740f0853c84fb0cb435e80d50196078c0ee84f90a0e07842e1832b1e32156405381a1034e062c8e78f9f1f421c4c24b83490b9a16841788d8b1c3234fc73d827d0d96043c4a88517096a3d0a1a4c0cb12d626c44aa81d1161e0d92195c90111ea074480e87cf109207740ef82410aaa0caa196c32d11be032c0f181df03c216ac4708349116e0cc4471824b1b9637ac1718dec869316ac470834f11da0cb446f88930196078c01181df03c200540c580ad01920d2419488e30496338c66e82e319c90d3e19688df1126032c01181e1002a0ccc1a388e30192070445b434983161af4472834b16c60de4474432d868622dc1a288ed067223941bb80d5239e0cb447443418196224c0ff8898867f19642448ece866f2eac7978f5c866b18dc43e432b8e2e442c06543198b861562178c97b11e90bbe395840709c612341c840d581aa0bc44be82ee81ab40c483680d505de0c6420988ca8633035417783190826262218cc0d505de0c6420980d5039a032c06682ef00060d4c4ad863506561f44197894502e206fc0a08b6f09de1f2438c80cb03c6077c38585c5060244743408930865b12e45b184c718810cae1a5837911f2232c4c4895b069e25fa18cc0d505de008c00a833b06720ca406484130996251206ac0cb114240c445980d506ba0c6444888d90652225449d889a81ab035418cc2f120da22ba06ac89d206222cc45080cb11220ddc06a889506960de431a88ab0f9212e45b189811881035681888a1065e2244459889d0e32032c2ea80d511350bc6177841708222282177c32b0632032c17880cd0eae0bbc2e680c7118e236c6a8911b0b361684053929f11750cae18c875705de031c19c85eb03ba13e4011850703c20054064850911750c6606582f1019a1d5c17782910bd617a418c835506820cfc1968727119622ec46287670496234c1ff8f970d5e13141e087a50e22472425487fb08de403c468431981960bc4066875705de17340ee81e10632232c4ad83491aa2446c2f088f886330bc43ab82ef0632289446343198d7a1d5c512833685e30bbc063889085df032c14887570bd617a42e68023003a03a419582ef1142226c18c8895066a22cc38b898301ab05c406580d509ae078c0ef8377113a0d943e887c922e23e0488e814105321954178830111310cd61a28894863305c406585cd2012092c45983ff191e1c941e087a11f021efc3e488430632407c374869f0d5222742fc88ab06aa166c26284a90e224724373846f103d0bbe3ab832b05de0cd41b380cb11ea2d244a043358196033438f8599144a23e2177c3450672073406580cd0eae0cac0c585cd066a25044b9895b0d8a1c5c177908711c90bbe26b87170d4e073406580cd0b9a0d4c28788dd0f821dec37d82ef21ed0cd63ab80cb019a17346a884c722350cae3ab846310f6261c195833512e628944c449878eae118c43d898711f2241c1968a2511e9261e3ab846310f6032c06680ad22360ccc194897290f7062c06581dd0046078400a88b3066a0cb40648895113a14f4823446386f21d5c231832f10f5118e35e80cb0eae17340668f8f065e062c2f5832908c521ee38b80cb1156225435284b90b423eec43d498591e60de447f498386ba236249dc24b25a2434a265c0cb03c2232c0e088f8866f032c4ad8973066e0d244a088f504960ffc64783c10f42132c3df903f12cd1d5e063898513061d5c4de88af11ae0734065898713620de44aa86a702e224ec4b58339120202b4833924320ed24ee45788d7039a032c2ea84d706a6078c0ef87190c6a1f443e491711062050432a8681060224ea4c3c8af11ae073406580cd02e61a9425c898712d61c645b1906b0b32029c2cd929f1201261e0658339065224044aa80ad20ce3ddc3e14757930a22bc06388d7039a260c0658345120202b483b87571f02323c125833312a9261681881dd03be26144c38d5b1ef6224a4c3c0c70e6226144c589871129262e4488377113a22cc0ee802303c2005413980c906960de445586a50972339c8354985818e26143988023002a261c064834b06f2032c06681e303ba077c0f0888d1bb237d47088d8119ea09d447f88bb120e23d427f81cd003d261e11081dd03c209cc2de8df51b023efc73149858e6207740ef8d5b130a3dec06580cd11da239484180a7252926166ad8023002a03240ee81df03c237d46c08cf51ef609d446f49819f0209e4647497d915e104c4c1497b819622744b38767128125e629285c292ef01b465c497589724ce22ccc0ad20910296052859904d925a6072802892c70c9c0e5829b1fe925662148f3918cd000600080070261254e28084f90af5253e2b683eb09d206224a6c70b0e021a52404c50d0d5a15d2323c54903be149c3468f3d0c36165c286454b8a9646a224cc80910b900ae95d802b0931005e00b86469297005c5d1483d802e20f24a4c0172171251e00b8b8a81fb005c07e4937802e2c5a1e3c017078d13a600b84e8870f005c1c34181802e) (ReplayFast.packedGroup 6 0x5d4189805b137905d6053800d0196034c06686350fa21d7403d80f281a702bc45980d311b20cbc1a187190c6a226c44887d10f96073c3b988530602166c94f80a705da4042069c0d3015e22cc06581dd0046078400a88950496226c1bc8331065222ac44880c9113a1a9425c853d0c39034e006822103be07840ba40af868a02bc00680cb03be07841998347117623141258dcb03fe16ac46040af801a077401181df002a062c1a2833d066603241bb80af02e21b1444d88f30ba6034c8538cdf0eb6088c1b940af801a088406581df03c20d1419980af112a226c12581759b9616ac1a040af8d7a0d1419e8333015e1d74011818b002a032400680cb03ba077c0f080cd01a607040ba8253032a35aa129c3450d7a03443e48f81019603340ef82ad052a185c12985cd204a24042dd8de0855b032c0cac1ff119105d666a903d19bd034e06580cd0046062c00a80c9001a07740ef88f30ba6429c435822519bd02be011818b002a032400680cb03ba077c3e880af019a034485380ad066a337c4a0822306bd03460ca835f0606233a057c7d10f86032c44a889d01a2226a006c0cb001a05d4459833d06660d1c1a2889d1136224444a81cf02e202bc3e187d101a3403483340af82ea0034459833311361dcc06880af055a16ac44c40d182ea00344598345112a032c199889b0496078c0f08dea815f074c0ba800d11660d1444a8347112207840ee81e3110e008c00a80c9067a22740e780cb0666226c125817105ca034c06882e7015e1d043d787910e6a1e040ef82f1062a45cc0f684e705660c6468482e31ba10c660ba800d11660d1444a80cb0666226c12581e10dc2380218ac175001a22cc1a2889501960ccc44d824b0e410bc60ee81df03c2166c13d8d69117e0b8c8d2820885cf334c6718191025200ec08793270e6a33a43c092e885cb05d400688b3068e2244199889b02e20cf41a28895066a032c125889d039e0d4c0f181df03c20bc444c82e51b9a2f3c17342e581960d4c0ef81e1062a0b940df431583be07845e482e317a10bc60ba800d11660d1c4488333113605c419e8345112a0cd444e81cf01960d4c0f181df171a0be4453814109aa06fa14bc24b019a1e943e8829682eb40c40ba42eb83a207344634175801a05d40e881cd12e60cec46d417586560034483832d09f2141c0ba895706f20cc41948319136e236c0b98907015a25cc06580cd05e221ac03883150fa21dcc175431583ba077c5a9871d178e2702178c9b711b605cc48380ad0eb21db4175c197096e0d420bac32b001a241c175817505e226da14bc2970dda2d4a175c0cb049603340f083351116032c1a981e303be06fc0a082eb05f224f2175c1df03c20c54172c2e505d6373a19ac0cb04961e943e182970de6419a18ac0cb06a6078c0ef81e1062a37343e182e7837e0b9c701432b801a032c066832d01aa0d4c0f18343065e0d140de895711b607440b88313137a176c446932f13821c745a987d1037e233419583051c190cae0ef82e505d6374a189c17103a2032c066835303c6077c2e6871f203e1f443e48f810f7a185c7cb91cf136e134c7b986a9037e0c4c418814109ee24f20dec339068a25ca0cac8d511e902ce1a18798801b078c0ee800d016622bc0de88d906860cbc44886351136073c3e887cb0d4e05c43b98853032a0bb617680d48603035488982ed8972473c45541bd816622bc35e80cb09f2141c0f088950b8616842ac8dff0662092c44d40b3837a029c05988950e62227438c80d503ba078483691cf112218d445587cb0d4a12e44298348837b1cc444e80d520da473c4488b63115502ce02d80d4801b0354059800d00b7176c5b7400d837a02cc13980d507ea0d0c197800d12d6235c4aa81d100b6473c4d8405b8e320d943e588530fa21fa435384b916c6409c8358f251eba3cbc195400d816603540de832f068609cc1fa80cb001a23144a0901f0fa21f243f48f81239e3e5c4a88257204d003638b80cb0b9a02cc06a81bd065e0d0c13980cd07ea0d4c0f181df0d4e0bc400681d1203a1f443e487d31f02185c02d88d309a605d40df8831066a050432a83011181016e06585cd03a240743e48f810c2e1f4c3e886a70e2e03340b8805b111a032c1a981e303be06fc418833502821954180893880b705c480e87cb10a61f243de87d10fd21a9c38b80cb0b9a0d4c26984b9003e409c4188f2500b60dbc29f400d8e2e032c066835303c607740e981df1112231c3628967039a134c25c82ed0ee61fa40df90111fc6409c7e6810b015202ac19587f30f621e2c00681e700b6051408a8d6c8657024c5d5902e85db1a9c38b80cb0b9a0d4c3d287c3106a185c87b865505da4a5a178d1cf01a906f619c80b381660cec39880d5019609f419481bd0e2e240446b8955039a02b486990a9202106f617891cf03790bc606580cd06a6134c352832b120222ec47985cd039a05cc19b8f7305e23e043a284ff0c2d0bc60f181dd0ed60bc219bc1e303ba1f0c3de877305e321b40cac1951f5e04a4178432b81960cac4ba81730b424c644aa92470ed50cae06588d70ece23120dec0cb1362254447f85cd0b4206f213ec4b3215d02ce059827c85e318bc16f40b38bd603541fa8023002a41b48e780c9016623d445d88ff03a21c641b28b6309721a943e887cb20d6)) (q (ReplayFast.packedGroup 6 0x1bfc44348898a3a3b72443d2730c111896312892490fb0d6c17e487b8c4a186c16f4875a3b63f72439ced320523522436cc51075a31441d08ec71a8e110475f486b81424822428c4c318bd213e261904490870fb41f984c31e911ac67e387930d6120d60e28168903f008413447578eae1ac411f48198a4a1f02233d16909e6119a403c52b1f05020607f811701011b7628f852324ae3722358c5491b4516c609f891a858b022c93d86b1254e0414941905d05ae01242d882c48dab149497093450dba1b548c947ed856e0d2a3e1c70b0e021a5a35bc6b30d6e24da1c3c5471f9509963908f4b070e19bc10f8265202d1e6e3cd86c920e23f7a3e0c5890b851e96020809b078e23bc86b847c8d731ae490b47a1909e36ec9198db68f33198410f45b38b7e16cc1ad4727816e02fc014834b02fe1c9a283c50709f2170a3c8cf5321351dee9948fbc8ef30f3c20547778c0e041c84b879d0b761d9c3b8928b064d1dc6398834a8ecf1bf445a476192ee0e42213c65b084d1d6e1a387928eb30adc4b1406780ce08723abc34b063641323a8c4fd1f791d0622884551c151cee22884551b850a8e1518f108e731144196472d865a11547e74727857a0c9a390c58b0d661432335d0810cd61432160c8f105810b1e16383270d7210aa389c43f08aa3452376c1a70b591ba62a5838e8cdb350c75a84411d550d6e33686690a19098e14880cb06b6098c19088f103951b8e28182c88b2b165438842a388aa114c76c409d813a0a8a366c58f0a191b2e14880cb06b609bc4778f588d930c8405090908d8b1b5436e87108d63072408246a99a060e9c68346058e061c3c302465187ca0f7c7cd86508d3f057c0e54689812e0322340c94d222919466338ca68c6f036c7e1825f02fe0d2231ac023129918c60b081ca8c3b49fc29592408bf333e41d18cf08beb23c40b445e993c2277c18289e88bc34b9473145d38392040a2acc56900a913a627484a88a831bfc38586088a7f497c16f450f9be2393a284cd871bf609dc73d44ff8a4247aa27bd0e31c59135e28e8f5d1eda07aa265c83b09c9131e8c284979eda1392195c58f06550b9613d82e48337160c0cd409f8146027c7a7446784da4d043cd826d254613ec40e8578803b006c00e80190ace253a231cb7f0af6151444240b58122063c01a80b4884b0b8c0ed43ff8b060dbc28c86131ece3d721f5c35707d61c42129c111031e00d4129876102650b9604882e487ef0fdc79f43798206478c093890a86ef49e40b443739d0e043c6a14183830605fc014435f8bb64a1a1a8d2d926224bd20d4c5cd144504de03f890d0396035c07f813703510d3e82a8305100e20621a4c359029e072a1a3c139027e21a21a0c0db03950cee294857a862712ec18943378c7212ec233433582a23fba196c32d066a35842278d4a866b10dc21c8d4e865b35346b3432b8506491218cc521007644848a088570f1647aa18acb1d0ca50c4e38a924e860325dc1c742f18666194a0c6c10d031a04ca176c62305f90bae22a8cc685cf018c11d903485cb3d5401b913c855b13f427a8578852f150441742758ce23e9a12bc61505c647bc428918a83a714b40e942538fc22004212424b806208bc358422584ee46da0fac5490af1074e2c786e10506170a0dec5211f1906ae2ae8561145d0656371866482eb0c2458a40d5831604ba069c01901190346067907e8167008c34b40afa462082c7b281f503ee054c482894880b721d43f48873102606c202ac5b10b721432011c6510c92143200ac51f089e1b043a8884a801b003406581df00aa005419c832f015d005602a800d01a6077401181df03c2005402d80d501660ca419d88c50192174c06890a681ab0034110801d03ba077c0f080150eed02ce02d800d019607740ef80b304ea35ac0ff85ab118502ce02d8055001a077401181df03c20054059833101923354068ccdf04462fda059c0cb03be02be4a085ab0e7224aa02dc05501a602bc06a83f503c6078448388f3130a0cc419488bb05d623d45b184b902e61c6431a80ab16161f443e587e910a6409c7e684ab04ae11046168dea80ab0784065800d01a6016c0118055002a062c06481c1015e0c3c1a581df016607fc3968dd3060e240a059c1e10196034c02d802300aa00540c580c90382232202dc055001a032c0ee81df03c2016c059824b1b9635c41118dec816702cc45d405b801a034c02a8175019603340e8805b014e03cc3ad875d0f9e0a5c27780d082eb032c0ee81e100e206540ff822502e906560ee81df169a35aa02dc055001a032c0ef81e100b6372c12587391191016e02a800d019607740f081ff00b605d66b8824b1191016e00680cb03fe034c0e88055015e088c1af87c90f7a0c3c1ae834b019607740f085ab027a232449e824b0a7a40fc0d589390966494a02ac00d06720d0c02a88c70196077c2d5873911810156069833906860bac00680cb019a03541fa835303a6077c0b8805b037a22240ba80a7032a404481d876b0ee21db400187bd10361d6c3bc907521ee03cc089825100aa01dc39d87ed0b56024c496902703fe259c1e68dd6832b12e48e7896682eb016c94f859b067206f400680d503ba077c2de91cf12ce12e42fa855525d9016e006822109f2140402d929f127e1b3202dc0d306720d0c17580af01aa) (ReplayFast.packedGroup 6 0x1ce476b46258e52078c2ff862482771c5409d461da4ea24a2302ca95105a2a12130c261051d165e5e5822916ed14c65d690851eb902ce2b38729128e02ca264cbcb04462ee224cc13902d11176197917507d90f7e65b801925390d46387866286833f3c3968fe10659097e02580c1252901ae954804b868201ac025825f206229c212fc04b0e6201ac532834d11be1c64839910916da1cbc944848f04be120c52f8ffd14de29a4535814f14ce0d4431c84d50cb217542aa93411fe60c843538a6284bf01ac025873114ca097c5308305251229ba12fc25f0683022c132d283020a035c06c85b120b9097e035804b25124424247872f04be3ff490383c51c3d097e397825f06a241ca12fc60717220f7c80d42058ae630d41028c350e461814882883d0d021ab400b421791f61c42036c66b0e2101ae036806b020e041406c80bd1b523ee47fc92e680db01ac65582210c3901ae042807f044201b4035821705ce4d04991901701b6097c1a44217844201b435990e880d7088403686b3042e021403f87292332159c173932300d6405c1a092030b2e097a036d10909324a24036873123a6012c22e872704ca04da22ec1610442126423182ff0a4a1502036c7310442254c88f8fe7010a01fc0258f892036117421084730a8e058c236806d100a3da439389b31ba511764a980dd17223e2480d84211ffa1bfc38187a4873b13241ce845c8437332410d4265a23e47dc1328e1c86a3181c30583e106a11266110860725da14c493f44578932115a3a4c13f027200a2393caad157e0c0c55a46c98612484a35dc7b1107d1ae62148bb4840b24cc33082048c6b175c2ec86348c6f440421786b88b272f2c7e0458f8a961d8205fc6031f0e3bea025c2730096187405f42538876094a1bcd27906f10a96229866c84d3186c32940bf84d202fc8ea92f484d302fc134804b04e616ec31b804101fe02dc03f858f03be085c478859303961b24152458f80fe09a41ef8b9107ca01043b385bb04e63f9c3ce87310b1e1c9a359c5dd1a49198e48f802921ae245a31bc269010a408c80d80bf06a243a22c9c0850e62060c1a444c99c8a38d41cb8e5c826f36046ec82231c4502fe9998731026e09a41398593009602fc1f283318bfe180419840bf808203fc4a98183017e02dc1a588f106ae072a198cbb725cd04de398859304d2174c93c8107009618dc331858b16e6254c09b84c906621aea331c269009618042e988748c6f09a402581070b2618042e9852504e60d2c43a86b3063e040c0428953121604e431b439d87520e7471846378ca60b7a2c9c5bb04d309a4303446789224aaa1c9c0310e910a8e22882a2813728bc5148305145501b690a82ff125201b404d8b910725060e03f890d03060d2a1e9c4f109fa194a19dc3d3094e0fca134c04b04e6164c403833b0ada4c2c1348467103a176c9398ed12622362c3d5800f260a3cb41d692da88cf09a419d930b04e6012c2c98807103a49cc6be87ab07420e5462c911f1129100e0178b6684d3164c23386630c6e09a41ec881d080632241d68e3e903b207419d426984e60cec9858663172209a47dc800f23ee18dc233856d0096164c4038c89075a3cb444a42699f72006439492a304d1198e23386370cc6393c1d08c888cc7447c72783951c7d18de731846786764c2c2c9804b0c6e198c3948f3b08cd198e19d930b1142164c04d8662914318dc19d930b0b26012c5c888a108cf3ee400c800f23ee09dc2b6827308ce31bc79683ad1bdd228619d8fb900324c2c2c98663809609cc40384670f5518de13b863706761ca4139804b0b26201c304930b24e6143c63783a10f5518de19d872904e6012c2c98807223e182498592730a1e22843d5433b809609cc2c988070c6e0cec3d5930507420eb42878fff11290cee398863704e6012c2c9880711224cd419d866323b50cee31b82730096164c40387ab0676198c79d91f325b922861ca88948cc7164c139804b266a01044a9872300fe1c9a31bc04b268209cc2c9809922d2470c2ee80db1fce152408280410c6d045e4788029022e05a2134c1e10ace09a41c5866307d5164e139810724f2474c78c88a10e524c2c2c98608914309cc08391d31e32174c93c91e300960d049a0924d020522765c78bf504f62ee244dca7f151e0c1455148998766322244ad2db1c7d224e28790d125b60e6c9814891979a2fd413b8bb8911716c40b2425f814209bc136817f0bba097a134c26b04d213ec949477798b20eb46bd46cb98ce4b9a328cc890a0b398c1d08e4e858b36241da8d84810f09cc83880868097022c282804b202e09cc32885050096405c2b782c50e62022c282804b04e640c484b8105266a036405e80bf0d96078c39346cba66a40c419387708ca302fc3bb458f9d8a4b6222ecf1b1c710a1670e8e2304cb0e5470f420d9bba39dc12b8e14810f2f348668b8e80971174025879d1fce021c2ee865104e61174025879d1fce021c1f2820d041e0a1483881e10ade099484d92e6810f1e7410780db0132163c139808704760f943658887a2ca4b6222ec04b04e611723cdc03d1a351d5e1da8e3c88bb022c827920101b61e6a190c2fd10fa1bfc3858f228097012c7f38f7d0476181a025c73104e61414303809903c20c8416b804b08b90c8689c833106660c848a3808b0eae))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc2898daa881b03842064779805203843bc47578eae22d20f4c63d03d122d672e88b51c69241e7288fb7191523a64748cee920b00c403e4903854245b2480c44f0329239e68d91c11a5d228e1cc8c8c8543400415040e39abe038c073838c85430a8463384f12439226e1a390388f3b115471a476f8c2a33aa3b6d33b08764d1a389c033007a3132331c409080e0394654464588da10ba150d00118ce1e749a482a08c6b3604730823318fd163e6c38e7904663212070c0e112d1072645181c90b1e1294966458d94b2105c4e645678dfa1382233c5150a42145c76f40b3a1c22a8204dc09b0166012c0068635233102ce23385bd0165119e04d8467221102ce04d8573016612443228567262e003c89692e68acf026c2b986450bfe02cc34586910922159c2dd86630b1a240c025800d0bfe0fac3988625069604f416f46638b264b9a322c09b0ae602cc233c7290c123cec23392e68c1b13b42d146059ed205d22d8c7131a1a343a0bac1750c0907260e181c90b1d152e00c909088bb152c00c801b0c89026e04d92f48663198c402409b81360b5c198856902da4b9c90781648663026c29581938af6151c97340b986b6221204dc0b90b7a0cc409c813f0e4e1174198813d047e02e42de91090252120c2a08885009600341a287c50e62029c05d85b111ce238c04d889b0c0a073425d890325ce0e0c4bb816f03261dbc3b688130f9641e453b906320a62a1a198c0b90b7a4174306845d0172012c00680bb018a240205cc23f009602cc05c815f027a04e409f8727120623e4198490397ba2f9c1d68b76817308fc82e860d01720cc6198823f0f8a240c47340b9847e012c00680b9198a0cc411f873101661f142a0888511ce4b9c2a38391100a11b47b4860492071cc42a083ed110a029470240b981724ac2480c8f102c9030e00991fe8173030c05c88f091ff057c47cd2a7214523d67828301071e00640c448f3939a285c25c8a1c8f07113c360878291df074495741b38e3206ca476c58510a123a667e83b318911e0e3c1884a91cf387463b83ad1c45234e2c28c3c90b7216c33d47838fb21e0a428c51d17c207ba3a6c61b09791876037861c8e4f17743d844978a3a125c0f5465d8b06227a2c9d343078904069998100816702cc884857909b625e2080d109016615f42c940b3a6660404059865d1f4632ac1b38a6514de418c7d58fb3069229ac5308489060a389a374c01b11a5197605981768baf1c9c702446b8ac22b2a059c0b3266215f2059c72f0d5a14a4304804b001a175c2ec80b30af50c36624874d19010406999810081f70c3407d81ec82030404235859389ba0f840bb446ba21215f2080c36720c63eac0b68fb302520b5c0b583490282164c08084f721be04f416d90db0cee1ba465591ed01362a6453e8a9513ba19742228435015a0664624876f10260e9c23546e989ee437c86d867702da0d9c7d98fab069204f4080816b029a418c99187c501362a544ee8445086a02b467d885119ed164e0b5814d1f6605b416b88e712122574982859307764b7a2c9c57d00961cbc4748f3b198a4d3c99a86e907c64b9a10dc59304350bfe63382fe91d341b42be48ad996a22b2473c1c702d523961668f52833b07840248099228e23c40ce48e393aa2772470c40d01ca40d246ecd8118fe08bc71148dba3b6143217fd215071632bc2a782fe91b315245c248d7a60a23561d8889491a700640c48cc891a314a40fa48cfa4fa1e7a466cc8918b209ec62448cb919631941118c6c919708bc1148d6e919304741644645831225da192c325031118fe32284e70c7d231e6649034918b14a499645df8bbe101a2a5c54b0721230e6908da69167089c0f4454b9f3a152a05fc0bf07d920a61f184e08cc71b4c8ed43418be234fa196c341065a114c33146cf8e562d2a34ac70d0e061a522e1c829116514b629685890d9e170a21bcd2f086e34da41ec31b1e311d5e3ab92c88b2b389c70e844b1a5916462c88594814b09cc05244a1894210b201cc83d007a00e466548c1898610b245fc905164922de1138de28eaf22dc3ab8e34916f0ea445ac3af1cc120a62b18829167122ce4148a8a915f2e7c5ec88ab88aa4682453c32522fa0b22416c03f105915e627d84f30af11fb63f682de914313cc5d848839a6a114c732445d88ba0a3a052c0a51e31213e42783f290fb349c6ea843f1bb521d65b283e9089a39f20d5c1ab14ba158c516483fa63e4afc71586731c5d20f667780351a5d20b601c8cd4905315842ae8a8c903b389c70e83af1c551bb67128ced1c4238a41298d2c87d71ca41f544038882100a02dc4b500b5007e0e7801e8ab30a0437641a9882e06a212fc25f0ab1063601a818c85db18ac17642258a3a0892403c71b11cd1ec688b89488f4b1044789415b8cde056a3cec6851105165e2cb8bda899313245ed405580aa097e12f800c8d0b1a14006459383fa164a3b0c1cd16151ce61b78910803f134c00f472d88822d9a20cc70b08311c3e25b8bbc83f701140fd46b384f620a2356d2ff25e11a066bd8e3f04f633ba19dcd1b1a7e09ec66542558c2a09520bac175161a0c1c596412186760fb2069c12105bd01ae00880d28097012c828804b0b7a01ac025911f0182012c839872f1e762f7c08180d72572130c77d466b90fa077c17c46638876) (q (ReplayFast.packedGroup 6 0x107401540a19476009451b85cf00ea01fc4e385fb108e21343f287e90ff64ccc521848b077a0e0c0738a39019e403c51e848f0142136c49440e79476141c81890af175e101c52284b309f102863f2885f077a19ec1c186551b65009603f89c703a2173c51d80750a0e4ccc8188a43148a122c2ae863900f200947fd875f060a289c51c8a311466473c073820b055202847ea40d183fa42da03ac07100ea418c51e407580ea29040388a3b206201fc4e3807b144e4ccc5218a450c7201fc4e3880710c621240d48a3110ca203440b848b01a2081451991fd0dfe1382102c24f20aa28fc8e78a3881a3130c0688a3f0252093c3c98a3281a312cc26185d308b501e6268886680eb28ec22b807100fe271c03d807500f2289c0688a4506b60814521435b947601fc4e3807b144e01c422b807500f20344522834f06c628cc0388a3b00fe271c03d8a2708ae01d403c80d1148a141c0a788bb06b62f7a1b1ca3d0cb201fc4e38731146e1c7424281d1060a05241b187cd1026217c23483a70fdd0d3e24784da81a3418c06881afa666290a068ca3b147a121426a8731146e1c6435e807f138e07441a688bd117218e432c840d1472033c1a78385146606bc51890590baa1fdc3fe87f91f32204c42f87a70df6119433d80d10d461a8420f85570ab62e0a206ca3b147a1214397807f138e141c45d910909c21034519830521b110361ac8793027204fc070840d0d3e12fc84d84a71faa0adc22e4457a666290c2e78a410e5e44242708483091e12cc1d68499077228f451c87312062473c51b8a45147e1c7431c841d08ae44320d7c20b035e054c3ad808910d10d6e2d785b706b5174e20e8a3e8a0f4ccc521850709124acc51e45078a0e29042ee8a310bb628e402589c70ba6171438592b3147a2f5c81b87fd14661e9c30b81fd1109141e2e99333148617143858a23109a1fec03f89c70a0e1e948e58a3d070636ca2e9c4991472176c52085cf882e01fc4e344998826104424c45079472179c51880cd0bce28c41a985db14821c6c2e2870b256628f42448a230aba1d1c26a8659108e3ccc0fe885f110a28cc3f78a3706520cf451a86a7148913e651e83c1079a28fc35290928933290402589c688f31f0c934445f88be3f6c2f7442792ca41e20f4c52103d10de622a819486ef0b8c15843159c3a23dc6bc42f18a4e0c52163d12d0dc50b0600c8011011b01fc04642bd9e8a11f4498916c8573120c8844233847208f404d41e3806e07aa0f0c01300360232074c05f01d1077666a8c49046633f20e1cca11c7d060e2b08b6a820f226471f40c198fe02f61d38e44811711c460140858a76082203fc0c700fe021438184e2810b030405e804b020e022c2e7808500fe052c0e140bd820e0304025808b0b9e01fc0b480bd00fe0dda0a5c14b0931041e0608085030604e4083838109f2070e485890f08f23d3a0c1c0c100fe05a4083838109f202f493c410780fe1d5a06bc48b084d0306979807f80fe03047ca85d301ad03667118e610456376206bc07f018249e48f188250926035c06c804b127601fc06081070207123c62140d780fe030408180d7020e02148a2838120462282082c8af17f103fe8a282de81bb15f444581751c55036606e80d901ae0714045893e81bb31d403f40db9ed202de21782de80ff124c082816101160214025857d06ce01fc23580dd016e242c06d8e2b0572175a06ec1df03b901fe24781050116058c042807f016e035c06e80ff03064c747d1927f09e6213a0c1c367009640c41a5818303c2141c78c41839216036c06b81c305820af41bc82df058e186417840b7820a123c025808b0afa02dc7d1927f09e2221a05bc103014e04140b180b7040240c40c181e30e6e0b7a0c1c105010a40c43188367030502de081810506ce058c891837f016e40c427c890f127a047416f488b9fe24cf20eec1dd25da237a30cc4f32499099630c8f52820b124c132804b0afa4bd493d810520ba036406b912509f2222a49fd283111524f61ab834a8dbb1b7477048f18d2215f21e1c3c3225a05da05ec0b7017a23c215cc2b905f20bf42a88ff6927715f496c426b84d613ec907446ba3e247d423546fda1de38b2296c7050dfa14b249cceb31a8a063c68340a186b20d2408e80a08dc7426c122432586361b8c92240a181420c92268c55d09a11a160e5811d0d0924d671a89351cb9049e0068029024e032249ac44b1a69094e67a8e531a6a094c72f49339cc236041188e2292631c2c79b492d896a273a484c7150d8522ce4848e5e914f07141a381688d632d0c50d841516b9049e49a812685cf0b9c358489d8a2e22ca342c0a1114d0b1e21782c6815f1a140574087810e2272366c1e10d9923ae006804b13311d66006804b11d50d3e244834e8d7f1c5435f450b86b21d62160c50b05811ac68a486b0858f048c163492b8b8e172441749298c722912492ccd11a2e1104689466989fa19a493e47c599563f443e2491d829e0d6e1ad891c90eb0c2418389f88bc7102c20485e307210fa643a83e91cee114c73848839106397a331cf390852198a129c2531cb5247e50c8411141d245e72883a1191524461dc8e56921b243401a803b19b1243668f80371999242664280f119f522d67348d3b088239f212ec25d043d14567328e5f0872396a233c4670a2a) (ReplayFast.packedGroup 6 0x1a941298a15091e2ebc0a884e3042a1bfc3e8847d0fd21272129c07f143227bc2e68353206228749998a1b0e2a031c4e680030cb221e441887bf0f9201fc4f78a1d042a0ca419c89ff21a6279210ad0790d4103ae03f813301d627ba099c72f0bba182c1b39109091e120c99980c700fe04cc52a8b3d15222d0c5918a0f039a19640c7c563260104ce8399109091e1cbc8678f3921360f541ed8f870842026a075d073266603ac0068af1016b176c3978f3b21e6182c791873707b62dcc2ef409d95f618ec5a0407399ea34d472f818f0a42079434a87df23d238d41c78e630a5e0f5c729825306de02440398109021e384431580b504e612c4366831b06560b242f28215013901ce01d81d51e8604cc8cf876300e61d3a1c7c6c10c8500468a28d811a6a18bc1f2902307c233d41eb800f0022004c72f88831ca6094c04886950fe60e3c276860f07961254218438f90ae148401d81d50c8219c41c785810b0e37d4141826f061e0c6c6168e10871f021c3f9836f0efe0f241e5853707ea12541c784310a72189c3118f4b170d1a560c788128c8714843178f55204a1e1c27685831082190c72983d51105039e0738b951b3514e673085391c890d663ff8787108219d422986c10c7d0d5e33a8d4086ab1e1c42085d28403449427a9130838f02a439a408797b608045f98355010e071c88f816486ab45340434201810e071c1008bd9059a1df41008bd9059a2e7c8a88beb17f2144c33a85d310ae1e2c3ff91a28403021c100913b17960b8c1158555010e07f41ac8bf90d2a19d453e9145048108061558087229203fc891808797ba021c1d58be6820b020c0448028810f219c5cf8bf30402029c0438bdd06ae0d548a882cf17d6463c5fc81110a3e3d343ed88410c9e4c1c0c586bd069609cc165921f1771021e5cf8bdd020a2ee4043921f238246e45fc86ab0fee455c5f84105820a2f72100cbdd18260804082c2d90209219e5ee8be7075a0ea45bb816317d9213e22a8256909b043c09648478a92233a414c46d230510260708408904b33fc0788e62903339940788d0090271da409747fd839e46c23fbcbdd08962fb22d6c07f0b590a5e1b682968fdf23cc4e884b714411f9e45382a6843b13f4914821c8f8b011c20647a7870213c48b347a580fe45ba3ccc01b00260232126c22f2269001e89a800707250206126808086c709341b145ab8b5624720cec07f03391dc61268f508ebf1cbc79d43df853a0f7a10bc04b001a07f45e58723042d1d6e27e88f48e8f08843e243318db60cc239bc60b176d1c8612688f88b27151c2c946cf8e561a6c36787988c17182c386c06d0c110d4607483508873249421c8d410876345221cc43908a6333a384c43918a51c0e23980e28df7065471a46e796520922052c0a507d91b8e64380f11cc11b462c18bab1e7e1f8420b8f568d432cac20b8a028cd709dc70345fb863e0b7a2dbc5fb1b390c4616f9219229d097e023808c834b442497c406d862216dc88486a10cd6097c18883db0a0616f418886e50d4244240d285ff0c020f842b48525009600343b8872100da164c0b192e68d57465c5cf46a18b7616f483686a106aa24f2350c6010bfe0c442db887b04bd1a5e1ca8d7c8b2f38d40ca8d80899338ec0ca8d86862318042704067838a0bf4033428b849a0a1c09e8363228a0a1c09e90a3012a0124344824d1e9e1ab20abc15705f105de8a28176849b165c5f686a105ae2ee41458311049a2f7416d889117f2132422488f68b2f1a845ee82d7177200fc1458311049a304c16d8bcb02c60f7444b88910fd61e243c387850fba1eec41d8bf917b22fd45ed8be3237a479c425428b8d422f7416d828b05ae2ee45fc890117e10a2e11086a118260b6c5e587090e060d6438684c905161b9c2cb816317da1a5c5fc8bd917e22fd45ed82e30d8219dc58d46a18e0620a2335cbcb03fa44ca109cd8719f609ec73d40b9842602e2327c03d2359186e29293450c3615d231ed2ad0a4e187c47d463b81c6433a30dc6930d1620620c0c181086118662c28f67233500de01b827b227a46122fdc39f1b2d0aee15d86688bdf01fc218842b1f8a07840b345d38c2646322e7c6330c7516de1f082328b5f4514119455b8742320a2abc6010a4a012c0068f4b23b6251c2bd454b8b7a3e8a283d3230a9623621bfc53306fd13e6117813489ab149c8bd44d1825205b224cc521006208bc0f6446980fe4cfa232c22323d5115e031841f80820232206c06301190d8e03f88fe86b701048fd9006849f149c348824f09790aa62f8865c84d31b64368864f23b615da127c6d90da2186c46d42058cd6087404d40f383a203ca0f1c03722b6078a0d7c037006231220d6c5210c7a07b2073cb930cf219dc6e340a18492040203ac5270e221aac134405b80fe011411e933e804b06bc51d802514821cbc03a85070916028451c8499206244242708a45091e12cc2618639147a28fc32c83850d4a107402d890908ca166c40a86030fce15541de40a1947600945209109091e28f432c872f09c212cc2458507239e40c451f8a450d4a107402d87150c7224242cd86030aaa19ec015c865102e1fa40d64025804a4ccc521871b0aba0282012c025146e28ec37985cb0b9a28e451891cf219e3ce49998f8b215e2ebc51f83830782290c24184b3147a))) (q (q (ReplayFast.packedGroup 6 0x141c942b98eee36020acc1590ab616bc11f911f0d2d05662ad85db0ae6149c8aa91c70442056415c8e491cce377470a878f1c4d156e2ed823b18ce16ac15c8e490ab639722d5c5730a4e17748d585ab0d2e4a7400791808d2f176c348852722aa471c2d7822105b61a8411d8ba7050a1a5c7078e371baa1e3c71846978d561a5c6c046ab832a199443e87810f1a1aac1ca805d05c63842355ce47087e34c2350c6cb01351a7e34888a514b62e1c12746958a3e4b0a346c099218d1a1e3ec82248d0b012c00688fa8aff22342bf4669911a1afa32bc88d1fe5166644690a0837f22340df4577911a1d121e5c6db0da60f2a0d0c1a121bd15962b2879b1af5159601f803b1a5d0a7e0b1824884370a7c10d44378eda10dc99d45578bba19a410c809a846f08dc6c044e380ce3cdc4234489822210ec89a43db8f22240a1dfc9130a4e4b841df850c812f025404b84d2877f162c1ed431784460652145c07f051509560368556831f149c348857682af31a46d740fd82c6064a07bd2cf247e10b2075c6750aca208200fd333003d01e604f80fc803f01e457e801f15fe0d9c572807f13de2bc4067871d018e292c2098599068a2aa2065c1d1031d007e57e871500fe27bc03c8af1019e104c0638a4b06ce2b942cc8a2515f61cbc1e484e120922be4259801e80f32bf403c848309122bdc0658ae509ba138c26d86ff15fe1e5c20d84cf239e292c57c907924464ada065c07909063e2a03cc07915f60fd4075407980f20d9c572407980fe27bc20b8afd019601e4184830514ea2b4c32b80f70f2604fc09c80e10692095410882cd02ad095609f80cb027203843a480a30bc503de57e807f13de105c03c830515a6195c57b80c700fe27bc20b80710aba1c6c48c8a4b16fa2aa41978adb203e31cc3e687d10f921f3c37985c90fca217c3ae87bd10922d841df910d01ee0c5c2fb851f04a9195e4728334823b047416f45a58a3a1692323c23f0201188e45a8623241a34da321c83b1ebd0c5e0b88316813b027448f4631997a35043848c548c4b1c942704623916a10ec2298e6e880731fc7328d351b02396c2908402810f021c464461b810e186a04fc087013d180e0438b54849f021c1274269810e09a22abc0870aad01d6043807486b7021c1ad408b810e022a2f2c0870d09072604381c88bbf021c3ad4331810e0cc22eac0870e99086e043821a8b9b021c46345a9810e1dea2c9c0870dd10476043811c8a5b021c2964591810e300a2c6c0870b21162604386248b0f021c3624537810e1a7a269c0870c6112c604386d48603021c18044ab810e20221fec08707f9127e04385a8893b021c5ad447d810e4a9a230c087200d117604388368847021c7a74405810e476a1ffc08721ad0fe604388fc80c3021c03043db810e3cf21e5c0870e21072e04381ca87931cbc26184e0871f021c39186af23b50d4e5ac8b5f16562d8c52c429d810e0a74323432b96e612f2138c08716aa09c208bc08702da022408b42c99b1a22dc7404253808e11a210ad2ed042a45841294279810e01fc803425384420854022807f04534cfc96c4215842a35cc11a82291bbd08566358c87045635ca00bc0870a4a1a34343856b0b12005c3e041338bb6433c47040b58106059200fd0790f96214c3e887e90ee61f2438c81cf069a134c62086a512e2409c95b84ab1e4a00d41b780911eba184c088853110721f844008bab0846033c00f8461028e20c439a85d5122902762098404800701fc8189333001a02748398003143a104c05a8b448007094c10a809d2212123c241872f266601fc00185dd0266104c305838e8007027483984c300fe00349998003142e104c05a8b3e8007094c10a809d20e612cc884848f0e5e4ccc03f83c900060b2438c8278859301fc999809d0e5e442424790730966085412983c90006003405a83ca84f30734352817320f22d8c83589610fa21f2c05587e910a6104c164902680071a941a98003143627bc50a89e514061c5432c81cf20f22d8c83587d10f9209e42cd87e91f0220c48138c8f0b8a0f04507832b0c050f2610a835304a6027483984b32212123c2f5933300fe000c13985bd0ebe2dbc2e283db1436280c0e783c887b7000c0e683cb0792104c5a143cb88262c8a1e4c7150d4a41e483587d10f921f2c3f4883110a6409c95b86590cae12ac4c683fe871f286c50a89d9140619642b186c88657164c5e14253813a41cc03f800d2666031c4e68413016a295210ac731013b0854148825306562ebc20b841301390cae063807f0b1a094c818832b082e2d7a195c32b071e41e4595438f882e094a195c253042a0cac20b825316b2473c2098b4086571f2c42987d10fd21dcc3e4933300fe000c0b986a50972127c95b931907823ce43588715082e265c5958b41069a12ac1fc90bf1062195c1ff4253810e01fc1c78a172062287406389cd042a247c8678f390782409c41187d304a61ccc5d7832a84a701fc50e825313990e3e03f91cf123d094e03f90791405085603f8215143210441294353869a0d4c5724215a66640c4063807f082e104c2c68b4116be2d748e7871516b20d9c10a432b8652117210ac4b90d4a05cc0e684130d4208545b18c4112c21f443e580ab0fd2214c24f82c99e4a1b42129d031018e01fc4e68a0f143a473c4798a1702e6) (ReplayFast.packedGroup 6 0x1e043c4878d0f523e9402e81150566391472d84eb234e082449a800084e33844022823d1cc209c416c8e6484e3213c8a18e3484cb1b7c00b8b50842314942bb420b84ca256490a41f5a21207d2095c12b25c107de2a485768383152426b41539af2389489b8e2e817328645ae8b2b11d60c2490d8a93029e02e40638a5906ca4b842bb852903ee164c10588851faa054c38582b7163e475c04480830f6200a400f827108fa07042d1420b829e23ac105821104760b9c84d874921a211f4301853d0b470a3c56245938dea418a2b3cb5902e62582202c03f0e250e4e01e803b24150d9627d84f30aed078e7ce8404838f10bc90a914e831b127c202857682573c542be40ef83aa0164038836d044247ac1d083930f020e6c1d280ef03c600d40c6819e806b00d409581c683c709340c6c10f1c2103be338822123d61e1c3dd830b0f123e9401a80fb069a0e4c07680ef047e07f415581e3049a063408581bf0f6a1f4417b86eb06c9078e2b381e31031159e71c8f690c56049424841e388a6088445983e107aa20942f08e5303c604ac39c429da2da0a7448144a98ace12a2091c12324a916066de82771c1115ee47987ef097624b22a5c54b0135144e47188750a2515de2bd806d0ae911e646c82190bba11e2209c9e308262b02244c521091115ce1178e2e8adf426c11f456986be101a29fc78d0f52469486245319b1a4704720449189223ef2289c9dd14160c0c4fd41e38a3a09ec0f145078f8a085227cc54709ad02e603f800d09e213ec05c44d789aa01b440244cd86d2141a0ffc1ff0c2e1bdc17a44c988aa38f224bce830cea39fa177c06d0c0d039620580e505dd10de86e8f5e86df37941138e88862b160c1b785130a76075c417878111390c062c1836f03d616949108780857f398411a8c7e856b2ac498442a380c60852130ce2318fe34d471a84f91cb508ce00c861c8427010499f41a18bf233f20acc38102d901b6036910881ef02ec13040a58aee1f2203ac1a121bd01b615f806d062a150403a8159056a088421b8195014901d607b85730096003431e8074814b0c5411980a5057103de0ac8315046601b4110804b054603dc1098509235e35d426440f7856a056418a823304420c040ca80f71ae90cb674182771c010c0603682b5062a08cc05285eb18b2362c6c680330f0613b400a42a38bd601b4052831504660ad4151830118b2362c6c6803309ca1f6434a430f873636d2180c31504660a8c0ac8d8685470ad411088f7057e0a8c036831504661b7415a81590ade15a419682210fd61e1441d85eb0a7e169a151c06d062a08cc0ac82a3060203dc6b2430184420ad43f587890fba00fc34a82a3062a08cc0ac80f71a810a8e11082b502b20c5403682a311ed0ad618a806d056a38fa15fc3150466056407bc0f722650ad60ac8315046602942b7857300da15a411085eb1c7635ec63c851d00620afc24b8301113e07ac2c28def05020ad2180c22100da0c5411981591c7635ec0528c7900620afc24b851d0ade15cc2b48273112a07b415ac04b235e34bc6bd851d1c7600342f587810f0a1ea4400883b056a168c35e9155059e10dc71b8e0f1d1646fc25c8300856b34bc27685810a1a470c310861f061e383c74582b4892f35ec28e804b0bd639043608497112a46bc69784ff0f0e1e14420883b0c1a21c215fc31502b20afa25fc78709da1cfa18ec03125d50c067a1864f1af505662b7806d0ad2012c006872f0ebe182c2a0933511f6130c83684cd02b212fc1c5846d0602177c18e862c897f029418a92e687ef11546c64315862a0fdc25f80a5190a12fc1fb856f09ae46547dc44d79cbe0e8472543f78b264534052856f00da08842f583e307aa4514796800f1f720fdc26b85310bc203c41d08cf08a6314c40788e530cba3602298ccf30cba335226bcc7d0b0631243598c5887ef0294622806d044217ac29888cd09ae160c1fb8c5d0d66312a26bc0a518f90fde26b8c4707ee3182298c0a5188a08842f585308a7f160429f45318b5635f46788e4304f6147429845ab8b560e8472945ab8b060e8467a86b31b01164e052856f00da3cb40078fb90ca101d62b785730096003403a872322a912fe39784b30e1a0d4638084e0862b01b43af42eba0ba12fa052c56f06620224041816100da08f40528315051e180c175431581060224198856f012e0bae175872f0c150bae025800d0bb617741a840a580da150411d888500da0cc411e84830476058c2c9911f0dba1cc404180890442012c00683150b5616bc68d8d7b1b1a0bac08480290e4e025c05245af8aca07b47a085ae8b573da46ba83110b563c622d7c1951a5e1a0444a812f03161a3218ac23d0ae601b4110804b0aaa16bc2f483148b5f16bc2ea88ef08261d7c55c45d588261d7c56145af88261d7c5574593a23e058c11e82210b2516ae04b92108b2b049416f43159a5a35e470e921f062a38bc19885948b2738d46c08d35032a24d422a83311cc912ae6c081351a6903de07b914d057f01b41f940f78956057c23e80490ade08ec036804b001a123c063875f06c62dbc7b183c920621c2c38388fb02b203dc31682bf0b26246a0d0c273034242944ae44aba29a08ec35643318d2212ac198832a89571a4439784ab02b21752255c06d0a8215a4025800d0d22149c32584aa8ab7)) (q (ReplayFast.packedGroup 6 0x4405e914d25cd000602b80110002036410092f5006b11b462f84a5225e01a429b4011806a451402b8d35002203647118017003610ba01ac0d900ae34d40088e23002e10bc23692e701b20044124823f0a9201b46c08057000234d47118017085e11b47228c7f02f214a41f084d719ea40cc44480ee800300048a28034800300d402c8d350022036414e8e610472376471182cb000100d600880d9006a3994039c24900da021201ac0351b0203ac0608e5f00b234d422980d900e631fa075c0351cbe016469a84531b02004402b80d918fe103c121807382f201ca02cc059017b03ac008805701b2090c20780c080b3004406c806d05ae016473280858d22149c819405985ae453401ace351cbe113c0e0401b88da4b9a008c0d918fe015c04280bd022a391402c836d0036009c73280ff229a05e48a28d351106004467a890d07aa360473185e11056394c0ea82e50f021e24048803522b103fe02b80bd022a036497340278d22135c1958b99071e15f200dc05701fe11c404280bd022a004c08480270036046c09281551a6a04441b28ff91c6a402c22a8e650c7a093a07fc0d900ae02f421780ff0026042400d811f0236077c2158111079215f2088c0d918fe34d40178e11017a1a4450f8e650222388c9918d8111ba0ddc6ec41df89fa140c27a82ad1e5a081207fc057085e02f406c91831f7a189c5b982ad093e155c8a680fe822b151c236912f0716006c7de84f50c4e2dcc1af849e817b021402b8e61017a34d4060846d085e38440758d81022a399444184550c2a38d420783e107c60f546ec8e630bc20c54729411581b2015c414801320de4bda088cd35010a39948a2879c817b398402b80d918fe03ac15f8e35040202f2075c0d90411030673080d9018102160428115228a03ac69a8085022a01447308d811c4604448378e648223145c02b80d918fe126433a8787108244841d381111c21045606c92f6810b03ac69a914d010a0702088c6451c8903ae02b80d918fe00bc07587650262043c708848f085d03ae075878700ae036463f8d810222399430f81df0a6645747308691230215f4329801309ae0e3c5cc41119b021e1c06c88dd09fd03ae8a2808580ae036414e8e6125ce14ac207809b2659015e72d80d918fe044473281151b0200c402b8d35232204546c081111cca036463f84991c45015e72d8111022a098402b8dd91cc239946c0861301b231fc71182bf0492126471a87871082462c1d385151c8a0f544ac405781b218d47308e651b02148463f803103aa184c1b88be50a76015c71184990cea03ac3c081ad12561c5c3c6882f010a1a8c2ce82e90afd098672d81111cca453471a843d022a070606c88dd0b2d04560888e6501b2451472d8e35087a0a747308c7f0c264b9c295851f0066151c13a85768223396c088811505ba099469a41159c46396c06c8d8111ba098469a8301229a38d416a8e110cca1e043d4811505c607046ec4301857e44ec71a426181b231fc6c08e230222396c094843b04c2397c1738e6104921ffc3c087a9074e0b3c7228e11022a0f5417189591bb104460888d352276077a088ce5b0222036463f802f02621d943c382e71cc20ecc8ae8e35228a3602173c69109ae40c41e941df81b24bdc27c92e681b3036488f80d9224639940ef8d810a42058c69a803b03aa388c73089330ffe19d43c388410ba6396c1c087a70a5e14e473183591cbe0f8c1ea85e11ca60c0426183191d3638420efd14501b338d40b18d3503be398415f8045046e088420680d8857f0dec09a816306f64bd209ac933026a34d214ec5551c460afc11bc55505ce34d497a92d900ca0de47328e23026a0794022808d046e0a746ec43798aaa0b9c69a92f525b20194711813503ca0114169808d046e00046ec42e78aaa4bd4158c1630ead0a7671a884f04e30b2c7084265887e451471a41ed8a56079e2a3857683bf04a40ef8e5b03ce39948ce8e3483cf38d434883310afa088411e84aa83bf077c29384d70d22150c2a283cb22a9077e711807f1c6a399422a81df047a14ac8b781fb2666118c0ba41df9c6a399422a851f1c4601fc01e8d8103be08848a0813703c2384422b85490c56124410885e1243d077e6c08e3506f2399209ace351cc20ebc72e92f7026a360471a8e61075e397437d843f1cb6459c96c41359b0238d433287890fba04d47a68e64826b360471a92d900ca154c120808d002604d44148e5a802f00046ec8e11021e04a41108271049236040368549002e38d42919135126a115426a8e64802f00046ec8271049215240368d8118fe04a429480172066135c3388e65080605e4290840f19ea03bc722401784e2092429480011bb215240368d8118fe077c708810f044239740f682e1002e44d42268e65074a391414e9032802f38440008dd903be31fc13882490a923974294806d1b0200bc08782210a3a14847318e6504ca1e240f38273002e15d2132cd811f4a454c22383e11cbd07b60368d81005e043c11082b11cca0b9c0f681e725d2139c1398e63056609943d78e5f1f4a111c8a942e78a5201b411087870f7645dc18542718002376411c8209a28a4bd2000ce11021e08840fe82e30002091c63f91d7047e01b429f87b7061619c48a28aba800338440fe822104e209046c0911f05c6043c0948e350cca) (ReplayFast.packedGroup 6 0x18e40eb813a84134c3c6434205891e42f2100c043066907d6001800081d703340e690790fa203ac3ae90b083cf197c31641e388ae335a0efc46d186644ba0c7c52704d2063a0edc06d085204ca0e5c30f18c901ce8918072816f460c05b418183960ffc0c0418f8d220f4c0c741d98a8e08420eac6a706c1016e02d8ac700fe279c56281d5018e4ccc0128acb20622b3420991cf0e1e2b220eac1d5018e00920eac1d520622b320ead33315962b1402d8ac7090a075403f89e70cb21c3c56491cf1582481406783851022205442987f906261bcc20041d5958a01fc4f3805b158e06e40a081b502922acc1b48acb03aa0d9c55e41d58e2a12ec0e690790ec21f44094875d2165016e562848f00b64724259873300fe279c0638025039a0cf41948acd066a2adc3a181290d4e3f8c56590410625016e02d93331595016e55e834f018e0d2c02d830503a9016e55e805b069e031c0128acd20f21f2c429807f13ce073425d86390d8e075e378848b2369075691e8ab2838f08d411682f4838b3a042648d3c80af149402b41c19c7a34bc7208dd504ae383a019c033007e31620a6c32d1b1903de2da80f6826701b409940b5829a02d20d2c1d7052d06760078232833700fc18e408b838a022a0b9c1e51e31055603f800c82a7076430c4137857a11ea08fc07f06b5043e0678b40821b0adc17c40ff8bf60d2a074d325092602f408f807f03c2058c1b3810d263a03fc087848f01d21d448b2410f817a4b62074c56508ce3da40ba8d2d1c5e38ac71281530ac61cb205ec10d017a4a2408740bd821a15f41b28255023e116403f806b017a0c8c7a340bd8afa16ec0868fdd0a8e0d9412a860116e6149408f931d01fe058c03f806b017a15a41e685fb03c502f60b1807f01d202f208fc161023e01fc09b8063001a16cc2df821d117e161a09bc07f001a16cc442411f821a0d9c98e80ff02c6031c3f641119a5a0444118822b1a31044669182231a51043e25892fb0c361a2c2c3410d86724c942de80ff02c60a24087810d02c20b7c1978283054210a435c8493038e1812087c28900fe07840b180ff25b24be4156857d0a922dfc91a410d80fe0434022933f228a0a12086d32502c634b413980ff1c5e35e490f8e1c81ff448c00880ff0926123c085c3d3110d03fe36f86d709c103ee9628cec81eb03d407d906d145d03ee0c58a95145e012c4ee80fb079240c48848a9d1546123c0b98a99200a208c3ba87d3263241e45378339151903ee25b83c9153903d603f8a9f13ba03be20b800081db190c3c240eb819a074438f8b53115a1f242aa8f8101ea091206cc79105f503060368248817b034c26940a5808a09e2051c1632211027e775800d0811024604f8748810b440c05181ca81031a4425e4069801e01fc8fd806080b71c7438d8abc80b31c64401896c802f0d5427f4011866223c2003c68f0db24552000c0111cc2000472e8059000e3994891801680b30eec63f4011802e0044000911f02d9015e0f3839c802f005c6c080071cca015c29380111a6a38d401e8001126a01643b28131021e0b3c70840598f0e199411081f5026d005e02b80690002016a003c001000e1ab400380010eae0164110807f000e38d400b8d81002234d4000839d0a8e084c90f81a50bc1001e00b800700b2447c4994059802234d400b8d810076000472e8e230a4219dc3968e5b0c5e0b7c155844d17ca13fc07d91350f021e243c38009021a042c3ca8fa510821eec097863f0c820c2c21381cf20f213b430882e10f9a1f4418887b3037e37d417b829304b1001e0088d35000239747118677002e3604290803b089a2f9463f88dd0776001c24c824d01f639843c48787021a042c0e881791f4a210467a812f0c7e03b40529078802f000404086ad002234d40408c7f005e01646ec80011cba388c31785350596384400b887f03b6040473082e104fe11e2040c0590f4a376202cc0111a6a000472e8e23089a020463f8059007a38d488f8e6104ae09c202cc0011cba004469a80591c45016e02d839c8103004469a80011cba388c0178059884a09c2008c2d70021015e0008756802301648348059002224cc02b8d811cc2145c0008e5d1cc602147328673059a384489088570f1646148ae8b31074633d463f87b90f5639141298099010246ba042d13b00b3004449982371cc1015e000805700221d5a02bc0011cba015c72f844500b1015e02b8e5b002224cc6c083e107aa449427a8fc5092a0f8c7298e6319ea4614048819a80af000472e843500b100460008e5d0022396c042843300ad02160088e5b1b02000472e8e23017a399430985210cee02143208c7f10ae010c03f911f0f1638d4332839d04424cfa05ecd810022396c0008e5d0a4e0b5470880bd1c6a117c7228547076231fc21088450aed02f62939124810b148433b91290931016689d8e64802336040008e5d0022397c02c8e631c460b6c73284450cee1b0431f88550fba015c03cc03f109501a600086ac80b345340008e350a4a01fc0068059000239740088e5f088644246c0861f077e152409b81948023000416d80110a4a0f8403f8059801a1ab41ce806523ee10641ba8079081500460088057a29a38d2008c2db1cca360408d80011cba11240ca91c10442237409b82730bc21eac021854911020672000c00101b2)))) (q (q (ReplayFast.packedGroup 6 0x1c43c9408b814a2d7c05580c714b22cac022813b26662d74184871500fe28640e680ad158a022c83c87cb10a61f243de87d10ee61a9c21381d520ea3f8c8898f2523de1aec7ad40ab808a031c52c8b2b20f21f443ae813b00fe286425c80aa814b4ccc5ae80450276031c52c807f14320cf4595871d061202ec589814f014a0d1402d80ad12c233b425980b9015d02ee5ae865b008a04ec03f8a190196120c26d40a986722b12022d3330089020603f8a19165613bc3e8875d0d7a031c52c80ad01510116040804501761af40638a5900fe286402d80ad039a0d7427783530fa21d7400191cf021e03e205dcb5d008a016c5af833d16561c7431280c714b201fc50c84b3098a159a022c04501030d9c5954045808a4ccc04040a38ae22eea022d33316ba03342a6933316ba1c7405d87cd10be03345ab86590d0615540638a5900fe011405140cda666123c06684db16bd0336247833516ba05440638a5900fe23ac0f8813902d601140828387042211f4062c603051d02ee06387fd14b1020603f808081730d8c08c40af80fe11f4863816481572d6445491cf168102a6595835301e6473c08740a582e20ccc58f40a3868a2d7a022ca19244a1f343d980450146196c0dc80cd019e0bd400f80d11681028e05181710115028e02292250fa21dcc50c81d1069a07c41108273037e028c0a1814916ae02940c88129066902964cb899b015602a439e91d90eca04c469682db091e039a051c145008b0114589408b865e2c7a040c34314b20d745ae80b924360c14022c0af029e286400f834516be02047ea810d05560112040cb5f20f21f247c087d10eba033413981d1069a265c4cd81fd052a0a6437985d1065e2c7c213817104a216640df866f02262d5c0a3808101561be439e88390f5a0acc89584e70b4e06ca040c00323c901162138b1e804f0114143828d050202042f5817901461b741398d750aca239c298802703de487c3c28e3b099638fa040cba10af901161ee80c5050e05e41398001008a00040408469073a0e540b18d311afa487c7284081857200048e086ad25ce0eb408a8c8b087a3202022c287051a05e436e828104e635ec71f8def1c66011447681ef0f021f84033c4110125011614381790aca0cbc0d38179006200fc63c807f001a04e405d83f909860622013c2731b1635c44698d7a80233f643cf872905761a149014007807a1da4097884d0896002470a80270ed204bc22a803d109a002470d8157025a042421f82130f1604a40038e13002203a45cc8829008a1294052837b0c9a08ac332836f08ca45e46f340459d320e64746400780220424022861f23062e64045846f0f4a001c6c98e9922f20dca003c4a3094a134c10d806709e2001a022c0111d2a01143d28d90808b45e474240278ed204bc22a803d109a002470d8157025a042421f844b0426072c0138e91008a47740bd404599220dec1d980451d29009e3c5803d0ed22134097844b025a04240ab800908aa386c16c8e1510520204013812281031da4097803d025a042422a884d0012386c2258157042610fc0e5861f1732128c70a8829230611bc0ef818f0101072e74b8c931d2620a41cd8e8c831f1a4429382171fa1048e7d6837b0cca316a022c09b031d00261678157007a1da40968009025e10fc22a82130f161d54094837b008a072c11680e91d06048c4618f0b238a3d542c085b1008201fc2ac412388aa072c0748e83046a0fdc7aa845501d23a0c13b82731d3618ac03f8237094a048c68b868d0e8108de0748e8304f2010478b42359d3611548e2907d0e76336c252804104f108b63b4812f008a11546c6878b0ed204bc22a822d0cc908ce3358eba845b15cc64540458ed204bc02281cb82520ad2022c769025e04a41bd8f69008a1da4097845506f610bc2368906808b055c3b4812f03960dec0948e9b008a01fc6ba84a508c1072e094837b1ed1055e01e8769025e1154426878b02520dec110866502ae072c1168e1b1ed21154217846d0596371c1cc8db8845b0b643c582210cca08b43b4812f087e360a116c1cb02ae1e2c1108665007a1da40968109109a20a4167822b9b2a0e646c7421d8c0604120e5c78b044219943b4812f089600f4426837b0252072c6c241df83be228c64a41df87360ecc747417b99220ecc74a41578ed2084c097844b0f160884332815700fe08f46c2800d00da11546c6869f1b0d055e01e8769109a084c0978455087e1e2c110866500da13440ab81df073605ec22a821d0596386a10ec4f90d3e0b4c74641df82f6322c34f82d31925072e49790ec82af0dec0e58e1b1b7a18ac0ef8156839713e426b88a509f613f4280824f0395084e228812e840b01b40aa81d70ad61b841e941d7842219241df41bb884215ba0ced3330af9061e084819e827704ec0638a2c8277061c541817102762a5c99980f5152601fc4ed836715161c740dd8a9b096e1c3c4b0819d154106ee999836701ea2a2c0c38a8300fe276c54981bb154212ec43088770fa613ba0ddc725098a13820c3d031154204ec54b933301ea1964549848706ce2a2c33f8a7b0e1e053c0dd810d15361c142a881870a1506761a28a6c82774ccc1b3848f02a21d6407a813b14f60cd410292290cde295c7a2819d027e0d1c0c0413b80fe276c0e6836715160d3c5508a930976) (q (ReplayFast.packedGroup 6 0x4862f3929c81cb002c00040df848200e4123409b833634f2045c0e510e5021601c822103c501b61ab8d2c803b3acc75c8d2d1d5a12246ce401180da058c8a6815f01360044331813303b601bc06f81ca80230074008806d02c6453404d854902be04e409f888106ca14dc1f680850241020629b815f027a0fb41f98085094e022a00ec049002201b40b1914d013615240af8365027222042a4806d059a075c0dc900304320202008c06d02c6453404d813d0d2615b434e85cd206a0074008419b86820002054c405033602a20efc1ef0f021f840ef86c1097238048b18e5883bf07bc3c2883b22d646dc6f9415582aa0872082c155020906060aa818081230554048407f80fe1a320ebc07f235d01d603f8074822f055408b41d582aa1ada0e5c1550e91049e03f8126838f05543bc40e182aa0382061c07f0185070603f8720837f01fc28941bd80fe33120dcc155064106de0aa85f4836b01fc344402382aa008a0d9c15506e9069e0aa8936833305541e3419782aa24820c9c07f218d064603f90a2831f01fc508418d80fe27aa014c1550051061e03f89d282ff01fc4eb417b80fe27820bac07f13d105c603f89fc82df0554286416b80fe27220b3c07f13ed059603f89ec82b301fc500415780fe280a0a9c07f1411053e03f89f0829301fc4fa414780fe272a0a2c07f13e5050e03f8a04826301fc505412f80fe2832096c07f140d01de13b80770449042e1198da0807b38746bd822f18f100e68188039025a451401e82d7025e0cd426c80010006042c7b481c925b104be2498038825b0b6416b91451aea07d2064c07f012e032201ec23d2666012c2be4039a6661e941658fd505b20b5c8a290ed007a08f429591d30afa009c0fd827304fe0a242f5803902ea38746f688d31c5900f640e90ed038204b401e8d39075e34f2096c12d1a7a377c7398e81084a385a096c3af041a34e207fc4212136090201fc03f0d82113c07f4123814a04ea005c07f0015047e0068f3a822b39fc74086c11cf103ce0e880f2801700340054113a2be448207fc687109503666be83a31b1102fe1d5800080d709cc08f404b81fe1cbc006804b00aa01ac1e4811301b202fa089c04b00aa442424781e1079210b40b190310002000c99980ff06563da2087c4c307a103fe0238f2d0a524902072cba9087a11546ac40e38316061a06cc041045103060068608817b1a9c18940a5801a181a04ed09b0722153c442405585de003688485bd001a015496c83e106a243a4006c5bb0b7201b42ff860105ce063405e800d229a3e8c836836701fd0036382806d0bfe16e4025800d0136064c1f584cc80ab0154633809d021e026a04ec05523ee4c44874408782fe134a02ad10900aa03a403690f280ab021c0368247013a021c884909b08e6103c2a9806d00aa1d9c16582d90c59027606080878bb6021c88485250c0206340ec858b0b120364790809b0a9644940524087810e10a404d852f224a0f5c1754087a2121c0c07190b708ea0e2479082fd20a212bc1618054801740c42979069228a02941f080c707ae42bc0439277266e002c04e84a90bfa1fb48a7409d87c2021c2979277266e002c9a290af20d24514052838107ca0f5c74d809d01ca48b437386230dda082c0ba409da4ee4cdc00586230139002e5a883fd0015021e1f0852f1e5a41a48a280a50702031c1f283d7215e004c007800302da124c247879320ba3f1c8e3842f0bc60e3491a8087087218c45c3811303e603c428941138c6219b42bd80f10d51029616f80a5021f0f8483940a580fe003429783810dc20294296934524ee2d440eb83fd01410296297838107c2043c05282e7001615f2052c07f06860ce42978381021e1b841eb906f00260f841f28cab0276044c5cc80a5021a0f4a089c4a909ba45542469182814b16d4006894b09d2008c08988b3138a02940678938822715ec06784170dc63442087c2050491021e25691010c52021a00bc521002d0436249810d0d3244ec2998158821b124c294912502da447c891869881f31bfc23785a881e732d42fb40d185be486440f8324819f15742b080f4819b14a40fb40cb8a5215da05dc24901e902e636081bc815f09ac24e40ad85be0ca48a740ab9a56346a054c3931a3902969148512811714dc09c81888103150427140779eda07ba022c0450276031c52c807f14324ccc5ae80a516be1c54045865b060e02a45ab8149015e2cac83c87cd0fa202ac3d9885f0ee60bcc05c80ad01024b540cc8077038e30b433e40b9811602a45ab933316ba011409d8307014a2d7c05780c714b22cac83c87cd0f661f24878820305e61f2c42987bd01561c544cd8ac5065e2c7c353907511620abc7928152815f4ccc5ae80450276022c18380c714b201fc50c833900b602b42be888b00f6326408f8cfc81534ccc5ae80450276022c18382e1014a2d7c38a80c714b201fc50c848f06ce2cac05590790f9a1f443e487b30eba3e0400180a90ec204a478e816700e2137c3ea8b41216e007a054c307036e06d40b7848103fe1174038889b003d022e589807f1432031c52c808b015202b413e80c714b20ca458f8171014a2d7c03f8a19039a065c3b587bd21ea0aac3fa408b96264ccc5ae80a516be1c540638a5900fe286459590790fa21dcc055808b06d606640db8129165e) (ReplayFast.packedGroup 6 0x12643c48fa5006214842cd800519fa01341ec83e31cae045473c8077003645ac6fe8d3d04e616b422980d4800b3a04000859b190e12643c487531f4a029c3718aab000a013c72b83d51cf10306006808103ca32ac12480bb827602960528000817309ec360886f09da07a2058c699107e01f2052c00b0be2005a040d14500cf003400080670016005c2f88d8d024602040b18d1b25c61e9c6c1844100890206162800080fb32ac05d4067a28a3622027ce811a7a114c058403f91ae01d201ac3b5000100ce006857c805b36241dc8c58802b0b9c8a6802d0066005415c4033805a0a2c8a683ed229a00b4145804f00660b447c2803f0d161a4c2c681a705ce15ac9738ba507e600d40f381d5010100fe0f692e680674ccc07e402d801a0b5c999812a802b00040b1801519160eb47204005805a00140198c8b007e0294720403f991645340658e80806744ec17392f4805b079400b827b005a00cc86d913b11d100ce006802d002e09ec0f281dd035e18bc07d829f027616840d682cd0edd00b60f282e7229a005486d40058066000400b8519035e07bc3c2883b002a0f5400285f109ca0ee4642400583ca005400080170a3206bc0f787890ea61d2c8a68c8719fa1b8c0168005195601f2019c001002a45340f28017024617c467e80791cad006e00a914d03ca005c0008033003632142c78e7905523952019c27303e5006e00b86c1000200548a681e500360824091401b806245ac4884015802e005400d8e3b0d8231e4018851900ee37bc0eb83f28037005c00a8c79003633bc7aa87890ea61d2c0f28681000203c40168005007a241200dc031002e14640d183dd00020d8c71982730b0607bc42887810fc2075c0338dee802b005400d81a300020d8c13991c1087a4b9c97a83ad006a320200dc015002e00cc21e803f00f20294640801b18f901e65558000807f33dc624839b11d200d4678401b8236006c2504033802e07940ca91c1119a08bc871401583ca00cc00b8519002a00fc1be91c107e21f6c139827b0a7a21047da831b0171005600a803f889e02946424015801a07940198017008a00fc00a91c103ae142200ac079002a1b048e087db0c1e09cc4138fc506c612540c584c0807f079401980170182005401f861303ae37da060c0171cd232148e085a1049638a200bc0c11912005c0b18107002e030464480431cea043c71f911f023a393c032825302ba037c07f8c670272072c1c080e10c0613d40c08136823b03046448e75021e38fc88f83a31cfd043e00b810f05b63a0a087ce2d021e37842248107062e362a087c017018232240218063075e023411d8e7e820f030401c8c888183005c0528e3f229a041a052c3ad0001005e0528c89002e39d41db8000802f03048a280a51912005c083ce7f01970ee40004017801a02946448e2d1b1608bc0608d3f05ce14a474190330ce2005c7368f2d001e44bc28240c19c5a02946448e3f020e39fc17381c30182362c1178194818334fc05281071cfe0b9c7418e3f11560b2c70c40a5801a029411080391b1638b437e82230afa37841b48458814b00e46c580c11c7e34fc0528e7508960652052c0c11c7e00e46c585231a7e47ac0528788818334fc88f8e7f0072362c0578e2d0ffe1e1c3dd91231d06125c0868017061603d416f8e6d05c204948a7862b020a10c418f810e814b1f7471f8d3f1e9a3a0c17380bf1cfd01563f38bb080970ea4000401184c60d2a006c72f023e0004818872f00aa003499980a516e6000c1e49109091e0cac0258011078a10ac43680cb0bb20302085d1230239040e0638a48813f039413987570a4a07849998576803b31dc01c8c7703d60074000809f18ed02be110911f0a0d027e71383b5223e38aa00ec01d0002027c88f80af1b3a0f641ea8d071d6603e40b18d2c81f31b040dc40af813e447c05782530f8a0f642f8839f0b6e0f546f4822701f102be2f8911f04420e7c1ec83d5015e03e62db8d031d3a09ec26340afa246058c3d381f90005027e891911f1d723aa41cf83d51d423ad40b187a71d624b4c001401da246447c00e8eb91d52027c1cf8ea0813f448c6d081631a5a3a94754809f1a16025c01d911f1d72011c992846900ca1e9c110816101da040c139810b1e72049c18d80ae813f160c88f8eb90be209ec35984370442094c750401d803a058c8918595070213d427887a7008e027c069c0f924c63ef200ec1631a5a4c9400e83e30002034c6cc84410005034e0698ea315563412069c4f710b1021616f82b701a50076891816303f2447c99283ef003a000c042401da246447c000801d0be2012c02241f9854a34b20f5cc77264a447c75b8ea703d60ed471341eb98ee4c94753911f1d6e448c741816303d6094c1cf8e9e83d74c946cf8d2d0076088427f87891f4a07ac74f87a7230e3aba0f5d11f264a0e7c75b40ed8a2203b40f541b988a606e2091c2491956048a07ec1f903e203f2100cba1269e15f478641ff8ad6198434d41fd8be204ea0edc04703b5045e41a811681930104064415582c205520fdc00d0af907de00684b0836f04f40db40f98e1603e20f9c13d06c5078e006852c83a700340e941e1801a4d120edc04d061903f68a680fc822f02d408b40b999d602e467d41b98a3a3d5425f902483370804234415f801a2d42099c00b25b1))) (q (q (ReplayFast.packedGroup 6 0x1c01e802d03ea008400490db005e006c00bd11f0015002601680070042002417391ed002e001c0168681017e47b200bc009002e00b4891853300e603040854021802e09cc01086e102bd0086004848f04e6005c0fb80e503ea00f46ba8f69038a000426c81c92581005e01b8007800e09cc063807f0015001e00c8273007e00240168895000e0b9c96f80c70051001e01e8273007e005c03a802d003222540a68f4d0fbe002401092df000e062c014c0c907664c12010c01904e600fc004802d018e123c24981bd019200cc163889280330dfc00c4009805a09cc004803f009201040348021005202644ae806b223e00d496f406b84e6002401f8017005a01240208069004200a404c88950a3600f42b2895d00ea112c1be87d70fc206640358221032a35c46bf83af072e024c96f850f07ea3ee2010c021036e030a03ac02d0155012601e816c807f031c1f384dd0192002a01ec13d005a09cc01e83630092075c0c881b5012a108c050809f00ea4c1401f810d11a900fe0168273007a075c09e8363009206d40c880950846028404f8647019a00fa04fd33303ed00f600a8008806f124c004402d8072002a004c273006e00f4054809f002e437c78c90db0012146433883690d321f0c059810d059a1a040168449105a044a059c16d106a034422c82a6801300f401b801721be436c28c80d90d0211244168009016e0df43ed8841224200b441e8b9d02964622004c037007a436c86f8017016600dc06c8681105a00f486d90df0892005c28c80a904e60df43ef87db10824484016883d059a0d2c19d818b0011036601e80050a52447c01b80fa815302a401b80d90d0200f4139801b223e14a4080810d020d03660548017007a00dc86d851921be1af4224882d06fa1f6c420863f015202de00b8037007a436c86f80b38cee438a054c6e5023100f616d8273015200dc01e8b69106a05b427b8017066a0d2405990e50cf202dc076823101b20852076d33301e9036679080d8816f00dc120909b034209ec06c40b38676447c340844b03e902a61b386e103c6074c16780c705b60d2c5b48326807b00dc86f81d3128500de16b8273006e474c0b64037807205da017c33b08aa1a02016cd7704f633aa00cc179003500560b1800a802702cc2b180fc801f003c00c8083032d002e009800125ea002c00a8209228a048a00ac01325ea043c000800b002e0ee467e80f1228a00b428e8cab0ab600da009c0130d5a14a400a933101f50056419801380264b9c00a849303d9005600982e7002a00040178d75000500be00992e705ce005405482b90002136401783ad007a34bc72084ff0f123e948c38e3708da0722017cc8b189e31e422a8195044205f4019888f2135004e17380150002002c2948017228a03ec24681791ff2003c009912d122e00bc0ed88c1016d00be294914501f612347fc800f225a005400083a1005e34c205bcc4f190a316407c8c48805f00041d082e7002a14a48a280fb005e123448b81bb01d900be00580170a3200bc29480fb0ce212343968ff9001e004c89680b71c8d043e1bf801a80a344ec0288ff90035042e0678108801b00340ce4045801a0112084c00d0275041e00686e681fb00340c1405b801a016a07dc00d206503b600688c481c7003446840e1801a0bc206ec00d170d035600681aa81a700342e140cb801a11aa060c00d0e8d02ce00680b2817700342bc40b9801a1bba058c00d1fa502b60068b20814f003457540a5801a2c9a04dc00d15e5025e0068152810f00345294081801a2ce203cc00d166d01de0068b0480db00340a2405d801a2b7a029c00d1499013e0068ad4809b003458c4047801a2cca01dc00d167500c60068b06803b0034580401b803600141f184dc800b006c41f8005015e01c400e808103ca00c4992888923d61e1c3dd830b05c21a6407a8083048204a441a800d015e04a49928889008e00040c78121038e102c02983d507d100c6006801b107e1a6400293250102079405780f5010600c40ae81cb0c0605cc147805b01de05d2018c01b1a7200d469e401b800a4c9400b808103ca058c057810d003600c46a0806d01ea0b7c01d833b1996404c3c2883b017234ec1ea80791a6500ee006932507c6025c04d8105008a04943114031801a006c00280af264a005c018803b012e000408281fc80770034018801b000a02bc01d8155017500ee0068081000a4c9400d81e502e60172018c00d010200ec00d81e5000a02bc9928889002e04240108799033e09040c5838109e600c4026804f00bb0a3c052805a809f0f641f1800103be03b472a404d810200140f2879904820e04279804d0502001404081e50f320904992838109e60134010804f05362ec2027c005010207940b1810a809b0084136826f0536021a018d325002e09cc13d827703263384136886b0536134a00dc08103ca00140b180af264a222469e801b006209cc8f692df0192038c0aa403181020794002801b01063a040b18d3d02c2011c42c8e6b070213c427a81810b2a0384069401b801a00140578e810102058c69e84ff0f021e340f2810d02c24c94444801700e2007412f87c504a603d402f8ddf1c9a017410382e305c20a4470b85e525be37f442c85851cd60694056863301b9001604081e501620304715800501ca005a002ce81190e) (ReplayFast.packedGroup 6 0x4ccc001800080170114005801d006a00f200ec04500e602fc01f400b849200dc022803b0062002c62b8675007e159402b872d075e03fc00e846d0079006601e804b007d001600c80730009007e0ae801f0395004624980528017002c03340098022002202bc00b0f41015600580e680a70a44367404f914e0022024c00b18c5011e1338008808b002c6c44043841e002201fc00b1af500f60058d848077002c68d4037801635e2018c00b1b1900be0058d7c80533cdc00440278bce002200ec00b1b05006e21380ac8017002c00d80510039007e3b880c4803b006c0b18043003a11a41ce401d803a007c04f801b02ba04f40e0808301220fb200fc2b10035007600d804303ca007c014801d0582023401980bb00c6058c16d87c3004e0152014c01f0036058c0ae81e500521dc4301828f2666015a00fc01f0036058c02184692595007e00d816302ba079401480df0ee203dc301828f0b8200bc96c401b8062007c00d403186ce4ccc018801f000e0cd40f2805b026a4b6420b932101fe426c1fd81be8063000419781e5003e0cd496c803700ca03fc20f8030806f04cc07f80e90ead00c614783ed108618ec8ba402fa136056c481401ba246006a00fd33303ca03748188003097a007a001c3352062005c00180e101b5007e19a81e505be005c217808b03e9007699981fa80130d9c00f802f001240c457780a700624ccc5769065003a2b9c403886510ba1fa44068853020612ec80280bd08b62ba4022841b25190076004801d0316040a00ec00926662bb4818906500622bbc52484bb02a2123c00480a70aba059420b802f20622bbc38b801d007a003c8318071011200dc432867b0caa196c6d9879715a20bfc17681b3030100de3e3880d077a116c1c1841b08f500c6004848b26662bb2017c00920622bbc01f8129003e00bc5768ba106d20cd419784c315a22b9c0228ae9090a023a017c00920622bbc00f8639007e029c0818031091e2b9c403885d10a600ba018c009014e059420b801f09161574094801d007a4254568816d066a20d40b4800f022e196c0388ae702821f8c57183cf0bc500be05e80308013002406380368013007c245801f0076031c004816b005e41e2004c4ef0c72002438f87cd0f9e217c424855d082e284a017c7cf10921f2c42987cd10be1f24004834d06260cdc37886f3005e288a01dd03100121c7c0038167124e248c06381d114a2157420b848b203a31cc07987cd0dee171c2e4885f0b9e19ea01bd031266600240a48a4f1612074401d8af5239e00dc581403b8e3e2d4c3e788490fa21fec3ae81d1082a472c7b883a7007500c619780448013002402383450061011e02480c700a601dc023801e809301241b4804e8093016403b8049003d01661708009003a00f4395849303fe003c10f814b1016028c0b781f10f4603dc082404981ae031c0294047a0f21f2c4298009017a0cbc02e4045808e063402e903115c2011456b81cd006e2b748e78a2515b100de01b801e808b0ce40224047818e291a022c007154900fe0038aa6803b08841b3802b007a007401f8561018e4ccc0b580330292073c10a8309067e10a4024814e807f03bc00ec02b007a01b40e890310062031c02990790fa21d74454809b239e00740008037000500f6000803f030d00ee2e587f0806f41e43e887e90ee612ec352805912e211040c2402b806e001c818802b007601c4063807b025e055c0a3817b266604c431c90630286201c42e8853017a0cbc0b8403ba66600f4022803b06f600cc01b848f25b2426c10a4045807a00ec02283350f3200e40698033000e2cd46df8d63243e3c3c8c18b751e0d011601e8033006e010c020c2a3011900f601980d3190d00ee01d9331006e02bc06980331c7900ee01b803b02c6124c247803301a638f401980c70f320b0401c83812246097c3e281f509ea017c03081110592164404281890882114c2618f088077120c0159031006e158401d80410986133c0008411082e04bc0ac8157025a124c24787170d4a00cc0988143007a2e2431c86590b8a195a020cca51986038c63b9145119500ee0159031007603bc097403b818e000420b80030976051a015c02b00f2473c05284c3012e00dc03d90310076031c5d080870066034c020848f008e01141c284bb1df2310c6614041805601e42618ba101a602040638087206200ec02284bb09160802015c045266640c401d84b5092a025c01b807b0102034c38a86390916010402380b1221a196401540418066123c6608f0f0f322e6435a8796807b1c5c0a1812d0262051c32c8487007a157c31c885a807b1074243880f10364aec24d83830782101a01bc037151e001c1a28a64806f05fc084841701da19c406980370b3600f454380c714562a1438d86390976443442e886310a621242f986c2807b123c7bf819b009100de076803709162a1201bc069150e042402085a114ca03b433880d30e3605fc0638a2b150a18e425d910d10ca217443188170fd2214c424803d017a06a45448a8114e6130c01b4069821205fc20b80ed0ce2034c019848f1e010126247815108fe443c2cf8667098617ba020c17f0212105c076867101a600cc781403f882e0422010c671004100f632c8487036100de12d8636805f17c42f686688053003c0e540218ac6042a004c05b000f)) (q (ReplayFast.packedGroup 4 0x400e8001000e00e4022802100720114001803d0d32448c00440038006000400a80070f26124c00f80211c55000e00080070072011424980208003000c0008017001e001483183c2800b000400b800300720062000c0030056001c06380250006052c818802d007202240828037008a00f433c80110016004c00d8417144a03ac002804f004e00040144011801e037c34c8011172e013c0218029008e008a015c833005500261d7803e8007000c00b82e7002a123c05a912d001200e4973400981b607d2000c001001100b6000805a80570004050402580020092010c0010195007e00085d6803b0004080401b80022b3a009c001157d002e0008174800b0004561400381be123c84d8003007245146534003800a015a000c001067200ac001933300660b6401b80450216033c010821519560c0c0578063009a015c23b809c800700b499980010066000c09f801500aa03d4020807c80070b7c155800106860d1419c832f00564ccc0008033008a035400980cf0042006a000c1f10016000c0008015003e4ccc00e401f8002005402892ca803b005c05c8048801707c4001802f0002005401e80df002e0e5c01f40038006154c84d806f000204fc166832f07b63d4c1ef813904b9000e0f8800126661e8c06f806503b2007a000c1f10016) (ReplayFast.packedGroup 0 0x3670006000400640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26269 : (runProg 6 (evenMask 217) (s26269,get4 s26269 0) p26269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z4851,Z925,Z925⟩,⟨Z2002,Z6439,Z2002,Z2002⟩,⟨Z2896,(R (R Z7410 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z173,Z3884,Z173,Z173⟩,⟨(R u94 Z1110 94),Z5247,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2241 u111 111),(R (R Z6800 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3095,(R (R Z7565 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4302,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1393,Z5500,Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z7824 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5999,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2700,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2700,Z2700⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4897,Z970,Z970⟩,⟨Z2104,Z6607,Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5311,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z6842,Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R Z7659 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4362,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1481 94),Z5705,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2550 49),Z7047,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u94 Z714 94),(R Z4670 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u36 Z1825 36),Z6118,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2768,(R Z7237 u92 92),Z2768,Z2768⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5085,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2146,Z6694,Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R (R Z7530 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 Z289 102),Z4138,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1271 90),Z5394,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2373 u38 38),Z6875,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3194,Z7736,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u94 Z1542 94),(R Z5820 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2610 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3325⟩,⟨⟨(R u79 Z747 79),Z4730,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z6215,Z1871,Z1871⟩,⟨(R u102 Z2798 102),Z7286,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1059,Z5195,Z1059,Z1059⟩,⟨Z2205,(R Z6757 u104 104),Z2205,Z2205⟩,⟨(R u127 Z3049 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4202,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R (R Z6932 u24 24) u88 88),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u94 Z3221 94),Z7768,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4528 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5854,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u36 Z2666 36),Z7162,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4788,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z4856,Z941,Z941⟩,⟨(R (R Z2025 u104 104) u111 111),Z6539,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7478,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z181 76),Z3931,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u94 Z1120 94),Z5263,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u36 Z2250 36),(R (R Z6804 u24 24) u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3100,(R Z7575 u92 92),Z3100,Z3100⟩⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨Z1412,Z5508,Z1412,Z1412⟩,⟨(R u113 Z2537 113),(R Z6980 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),Z7837,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4646,Z669,Z669⟩,⟨Z1808,Z6017,Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3747,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,Z5060,Z978,Z978⟩,⟨Z2125,(R Z6649 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z4028,Z249,Z249⟩,⟨Z1181,(R Z5320 u106 106),Z1181,Z1181⟩,⟨(R Z2342 u111 111),Z6847,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3140 63),(R (R Z7672 u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5732 u106 106),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2570 113),Z7065,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z719 u80 80),Z4684,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1829 36),Z6139,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2777 u38 38),Z7252,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5091,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2150,(R (R Z6717 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u90 Z2995 90),(R (R Z7534 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z294,Z4148,Z294,Z294⟩,⟨Z1287,Z5409,Z1287,Z1287⟩,⟨(R u102 Z2383 102),Z6884,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3201 u30 30),Z7742,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1546 94),Z5826,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2624 113),(R Z7130 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3352⟩,⟨⟨(R u79 Z754 79),Z4753,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6235,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2811 63),Z7292,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1070,(R Z5201 u106 106),Z1070,Z1070⟩,⟨Z2214,Z6763,Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4234,Z349,Z349⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨(R u49 Z2514 49),Z6944,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z7776 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4536,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1659,Z5867,Z1659,Z1659⟩,⟨Z2680,Z7173,Z2680,Z2680⟩,Z3420⟩,⟨⟨(R Z886 u26 26),Z4797,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2855,(R Z7334 u92 92),Z2855,Z2855⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,Z4881,Z951,Z951⟩,⟨(R u36 Z2036 36),Z6559,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2914 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3978,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R Z5285 u106 106),Z1129,Z1129⟩,⟨(R u76 Z2278 76),Z6812,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3111,Z7618,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z415 1),Z4328,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,Z5629,Z1464,Z1464⟩,⟨(R u49 Z2542 49),(R Z7019 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7851,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4652 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1815 u100 100),Z6067,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),Z7221,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5073,Z985,Z985⟩,⟨(R Z2134 u106 106),Z6663,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,(R (R Z7522 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z269 u38 38),Z4044,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1256 u26 26),(R Z5345 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2347 u111 111),Z6853,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7677 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4438,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5738,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2574 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z729 15),Z4698,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u36 Z1833 36),Z6158,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2782 102),(R Z7258 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,Z5101,Z1037,Z1037⟩,⟨Z2154,Z6738,Z2154,Z2154⟩,⟨(R u90 Z3006 90),(R (R Z7538 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z314 15),Z4166,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1322 90),Z5432,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2390 112),Z6897,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3209,(R Z7751 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4494,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5835,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7138 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3376⟩,⟨⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),(R Z6303 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2821 63),Z7305,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1075,Z5207,Z1075,Z1075⟩,⟨Z2219,Z6785,Z2219,Z2219⟩,⟨Z3071,(R (R Z7557 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z366,Z4262,Z366,Z366⟩,⟨Z1361,(R Z5481 u106 106),Z1361,Z1361⟩,⟨(R u113 Z2525 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z7781 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4548,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5955,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2688,(R (R Z7188 u24 24) u88 88),Z2688,Z2688⟩,Z3455⟩,⟨⟨(R u90 Z901 90),Z4807,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1975 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2871,(R (R Z7402 u24 24) u88 88),Z2871,Z2871⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R Z4886 u106 106),Z965,Z965⟩,⟨(R (R Z2054 u38 38) u48 48),Z6583,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u49 Z2932 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),Z5301,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2316,(R Z6826 u92 92),Z2316,Z2316⟩,⟨(R Z3121 u92 92),Z7627,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4343 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1471 u30 30),Z5650,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2546 49),Z7037,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z696 u30 30),(R Z4662 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1821 36),Z6087,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R Z7232 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z5080,Z1000,Z1000⟩,⟨Z2142,Z6679,Z2142,Z2142⟩,⟨Z2977,(R (R Z7526 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u102 Z282 102),Z4125,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),Z5365,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,(R Z6866 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7686 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4450,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5750,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2597 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3320⟩,⟨⟨(R u15 Z735 15),Z4708,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1837 36),(R (R Z6178 u24 24) u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2791 102),Z7264,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1049,(R Z5175 u106 106),Z1049,Z1049⟩,⟨Z2158,(R (R Z6750 u24 24) u88 88),Z2158,Z2158⟩,⟨(R u63 Z3024 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4184,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5446,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u112 Z2492 112),(R Z6910 u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3215,Z7764,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2657 36),(R Z7152 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4777 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3880,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1086,(R Z5240 u106 106),Z1086,Z1086⟩,⟨(R Z2236 u111 111),(R (R Z6796 u24 24) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3091,(R (R Z7561 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),Z4282,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1388 u92 92),(R Z5489 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2529 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),Z7791,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4624 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5979,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),(R (R (R Z7203 u24 24) u88 88) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3462⟩,⟨⟨(R u90 Z908 90),Z4827,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1980,(R (R Z6398 u24 24) u88 88),Z1980,Z1980⟩,⟨(R Z2883 u24 24),(R (R Z7406 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z4852 u106 106),Z926,Z926⟩,⟨Z2015,(R Z6478 u92 92),Z2015,Z2015⟩,⟨(R Z2906 u104 104),(R Z7411 u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u76 Z175 76),Z3885,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u94 Z1111 94),Z5255,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2242,(R (R Z6801 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3096,(R (R Z7566 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4306,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1399,Z5501,Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z6973 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),(R Z7830 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,Z4901,Z972,Z972⟩,⟨Z2107,Z6611,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4022 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z6843,Z2327,Z2327⟩,⟨(R u63 Z3126 63),(R Z7661 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4365,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1482 94),(R Z5725 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2551 49),Z7050,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z715,(R Z4672 u106 106),Z715,Z715⟩,⟨(R u36 Z1826 36),(R Z6122 u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2774 u38 38),Z7248,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1019 u88 88),Z5086,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2147,Z6698,Z2147,Z2147⟩,⟨(R Z2990 u26 26),(R (R Z7531 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z291 102),Z4140,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1274,Z5395,Z1274,Z1274⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6878,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3198,Z7737,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4472,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z5821 u106 106),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2621 113),(R Z7114 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3326⟩,⟨⟨(R u79 Z748 79),Z4732,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,Z6219,Z1885,Z1885⟩,⟨Z2801,Z7289,Z2801,Z2801⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z5196,Z1063,Z1063⟩,⟨Z2209,Z6759,Z2209,Z2209⟩,⟨(R u127 Z3050 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4206,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5456,Z1343,Z1343⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z6933,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u94 Z3222 94),(R Z7769 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u76 Z606 76),Z4530,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1629 u30 30),Z5855,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2667 36),Z7164,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4791,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1968 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R (R Z7319 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,Z4857,Z948,Z948⟩,⟨(R (R Z2027 u104 104) u111 111),Z6547,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7485,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z184 76),(R Z3946 u106 106),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨(R u36 Z2256 36),(R (R Z6805 u24 24) u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3105,Z7591,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5591 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2538 113),(R Z6981 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),Z7839,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R Z1812 u100 100),Z6019,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z979,Z5062,Z979,Z979⟩,⟨(R Z2130 u106 106),Z6655,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z258,Z4030,Z258,Z258⟩,⟨Z1235,Z5340,Z1235,Z1235⟩,⟨(R Z2343 u111 111),(R Z6849 u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3151 127),(R Z7674 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z466,Z4422,Z466,Z466⟩,⟨(R u94 Z1528 94),(R Z5735 u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2571 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1830 36),Z6146,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2778 u38 38),Z7254,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5095 u106 106),Z1025,Z1025⟩,⟨Z2151,Z6722,Z2151,Z2151⟩,⟨(R u90 Z2998 90),(R (R Z7535 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5415,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2384,(R (R Z6887 u24 24) u88 88),Z2384,Z2384⟩,⟨(R Z3202 u30 30),Z7747,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4488 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 Z1550 94),Z5827,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2632 113),Z7131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3357⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4757,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1896 u38 38),(R (R Z6238 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1071,Z5202,Z1071,Z1071⟩,⟨Z2215,(R (R Z6765 u24 24) u88 88),Z2215,Z2215⟩,⟨(R u127 Z3061 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4242,Z353,Z353⟩,⟨Z1355,Z5461,Z1355,Z1355⟩,⟨(R u49 Z2515 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),(R Z7777 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4542,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2682,(R (R Z7174 u24 24) u88 88),Z2682,Z2682⟩,Z3451⟩,⟨⟨Z887,Z4801,Z887,Z887⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6378 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2859,(R (R Z7398 u24 24) u88 88),Z2859,Z2859⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4882,Z952,Z952⟩,⟨(R u36 Z2037 36),Z6566,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2920 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R Z5295 u106 106),Z1141,Z1141⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6814,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3114,Z7619,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z420 1),Z4338,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1465,(R Z5635 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z7023,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3264⟩,⟨⟨Z693,(R Z4654 u106 106),Z693,Z693⟩,⟨Z1817,Z6071,Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z7223,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5075,Z986,Z986⟩,⟨Z2138,Z6667,Z2138,Z2138⟩,⟨Z2968,(R (R Z7523 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R Z270 u38 38),Z4046,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1259 u26 26),Z5349,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2348,Z6855,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z7682 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4442 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5740,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2575 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u15 Z730 15),Z4700,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1834 36),Z6159,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),Z7260,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,Z5145,Z1038,Z1038⟩,⟨Z2155,Z6742,Z2155,Z2155⟩,⟨(R Z3012 u106 106),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4170,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1323 90),(R Z5436 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6902,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3210 94),(R Z7753 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5836,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z7139,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩,⟨⟨Z811,Z4769,Z811,Z811⟩,⟨Z1923,(R Z6323 u104 104),Z1923,Z1923⟩,⟨(R u63 Z2823 63),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3619⟩⟩,⟨⟨⟨Z147,Z3876,Z147,Z147⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z2223,Z6789,Z2223,Z2223⟩,⟨Z3085,(R (R Z7558 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R Z374 u24 24),Z4266,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z5485,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z7782,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4550,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5959,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,(R Z7190 u92 92),Z2691,Z2691⟩,Z3456⟩,⟨⟨Z902,Z4810,Z902,Z902⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6390 u24 24) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2880,(R (R Z7403 u24 24) u88 88),Z2880,Z2880⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z4887 u106 106),Z966,Z966⟩,⟨Z2083,Z6587,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5304,Z1167,Z1167⟩,⟨Z2317,(R Z6828 u92 92),Z2317,Z2317⟩,⟨(R Z3122 u92 92),(R Z7651 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4344 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1478 94),Z5652,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2547 49),(R (R Z7039 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z697 u30 30),(R Z4663 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u36 Z1822 36),Z6091,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,(R Z7233 u92 92),Z2753,Z2753⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,(R Z5081 u106 106),Z1006,Z1006⟩,⟨Z2143,Z6683,Z2143,Z2143⟩,⟨Z2979,(R (R Z7527 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u102 Z283 102),Z4126,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1265 90),(R Z5366 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2367,(R Z6868 u104 104),Z2367,Z2367⟩,⟨Z3175,(R Z7687 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z496 76),Z4458,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5751,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2598 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3321⟩,⟨⟨(R u15 Z737 15),Z4724,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1838 36),Z6199,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2793 102),(R Z7275 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1051,Z5178,Z1051,Z1051⟩,⟨Z2159,Z6754,Z2159,Z2159⟩,⟨(R u63 Z3025 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5447 u106 106),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6916,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u94 Z3216 94),Z7765,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2661 36),(R Z7155 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),(R (R Z7314 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1095,Z5244,Z1095,Z1095⟩,⟨(R Z2237 u111 111),(R (R Z6797 u24 24) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3092,(R (R Z7562 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R Z378 u24 24),(R Z4286 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1389 u92 92),(R Z5491 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z7795,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4626,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z5982 u92 92),Z1712,Z1712⟩,⟨(R Z2697 u100 100),(R (R Z7205 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3464⟩,⟨⟨Z913,Z4836,Z913,Z913⟩,⟨Z1989,(R (R Z6399 u24 24) u88 88),Z1989,Z1989⟩,⟨(R Z2884 u24 24),(R (R Z7407 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z937,Z4853,Z937,Z937⟩,⟨Z2016,(R Z6486 u92 92),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R Z7432 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z178 76),Z3886,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1112,(R Z5261 u106 106),Z1112,Z1112⟩,⟨(R u36 Z2244 36),(R (R Z6802 u24 24) u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3097,(R Z7572 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4308,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1401,Z5506,Z1401,Z1401⟩,⟨(R u113 Z2535 113),(R Z6976 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),(R Z7831 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1770 36),Z6011,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),(R (R Z7210 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z4902,Z973,Z973⟩,⟨Z2108,Z6615,Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4024 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5315,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,Z6844,Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R Z7666 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z5726,Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z7052,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u94 Z716 94),Z4676,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u36 Z1827 36),Z6131,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2775,(R Z7250 u104 104),Z2775,Z2775⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),Z5087,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2148,Z6713,Z2148,Z2148⟩,⟨(R Z2991 u26 26),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u102 Z292 102),Z4142,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1277,(R Z5400 u106 106),Z1277,Z1277⟩,⟨(R u112 Z2377 112),Z6880,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3199 u30 30),Z7738,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z529 15),Z4482,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5822 u106 106),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2622 113),(R Z7115 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3327⟩,⟨⟨(R u79 Z751 79),Z4751,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),Z6223,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z7290,Z2806,Z2806⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,Z5197,Z1064,Z1064⟩,⟨Z2210,Z6760,Z2210,Z2210⟩,⟨(R u127 Z3051 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4210,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,(R Z5457 u106 106),Z1344,Z1344⟩,⟨(R u49 Z2510 49),(R Z6934 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3223 94),Z7770,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4532,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5856,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2669,Z7168,Z2669,Z2669⟩,Z3417⟩,⟨⟨Z864,(R Z4792 u106 106),Z864,Z864⟩,⟨(R u102 Z1969 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),(R Z7320 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,Z4858,Z949,Z949⟩,⟨(R (R Z2028 u104 104) u111 111),Z6551,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z190 u100 100),Z3951,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u94 Z1122 94),Z5266,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u112 Z2274 112),Z6809,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,Z7601,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z411 1),Z4322,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5601 u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2540 113),Z6995,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),Z7843,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R Z4649 u106 106),Z676,Z676⟩,⟨(R Z1813 u100 100),Z6023,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z5070,Z980,Z980⟩,⟨(R Z2131 u106 106),Z6658,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨Z261,Z4032,Z261,Z261⟩,⟨Z1247,Z5341,Z1247,Z1247⟩,⟨(R Z2344 u111 111),Z6850,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3152 127),(R Z7675 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4426,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u94 Z1530 94),(R Z5736 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2572 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z727 15),Z4690,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1831 36),Z6150,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2779 u38 38),Z7255,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z5099,Z1031,Z1031⟩,⟨Z2152,Z6731,Z2152,Z2152⟩,⟨Z3002,(R (R Z7536 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R Z4162 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5416,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6894 u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R Z3203 u30 30),(R Z7748 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4490,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5830,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z7133,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3372⟩,⟨⟨(R u15 Z760 15),(R Z4761 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z7294,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1072,Z5205,Z1072,Z1072⟩,⟨Z2217,Z6775,Z2217,Z2217⟩,⟨(R u127 Z3062 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨Z1356,Z5462,Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),(R Z7778 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4544,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5903,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z7175,Z2684,Z2684⟩,Z3452⟩,⟨⟨(R Z888 u26 26),Z4802,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6382 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2862,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2862,Z2862⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z4883 u106 106),Z961,Z961⟩,⟨Z2040,Z6571,Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R Z7496 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1150 u24 24),(R Z5296 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,⟨(R Z3119 u92 92),Z7620,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4341 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1468 u30 30),(R Z5636 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2544 49),Z7026,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z694 u30 30),(R Z4656 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1819 36),Z6079,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),Z7224,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z5076,Z990,Z990⟩,⟨Z2139,Z6674,Z2139,Z2139⟩,⟨Z2971,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z272 u38 38),Z4048,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1260 u26 26),Z5350,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2354,Z6862,Z2354,Z2354⟩,⟨(R u127 Z3164 127),(R Z7684 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4444 u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u94 Z1535 94),Z5741,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2577 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3317⟩,⟨⟨(R u15 Z731 15),Z4704,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1835 36),Z6162,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2789 102),Z7261,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1046,(R Z5165 u106 106),Z1046,Z1046⟩,⟨Z2156,Z6744,Z2156,Z2156⟩,⟨Z3018,(R (R Z7542 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),Z5440,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6903 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3212 94),Z7755,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4502,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z7144,Z2647,Z2647⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4771,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1955 102),Z6335,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R (R Z7310 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3878,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1082,(R Z5215 u106 106),Z1082,Z1082⟩,⟨Z2224,Z6792,Z2224,Z2224⟩,⟨Z3086,(R (R Z7559 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z375,Z4270,Z375,Z375⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z7786,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4552,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5963,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R Z7195 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3458⟩,⟨⟨(R u90 Z904 90),Z4811,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1977,(R (R Z6394 u24 24) u88 88),Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R Z4888 u106 106),Z967,Z967⟩,⟨Z2084,Z6591,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z5305,Z1168,Z1168⟩,⟨Z2318,Z6839,Z2318,Z2318⟩,⟨(R Z3123 u92 92),(R Z7656 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),(R Z5656 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2548 49),Z7043,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z702,(R Z4664 u106 106),Z702,Z702⟩,⟨(R u36 Z1823 36),Z6103,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2755,(R Z7235 u92 92),Z2755,Z2755⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,Z5082,Z1012,Z1012⟩,⟨Z2144,Z6690,Z2144,Z2144⟩,⟨(R Z2987 u26 26),(R (R Z7528 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z286 102),Z4127,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1267 90),Z5370,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6870,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3177,(R Z7734 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4466,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5817 u106 106),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2608 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3323⟩,⟨⟨(R u15 Z738 15),Z4726,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u36 Z1843 36),Z6203,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u102 Z2795 102),Z7282,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1052,Z5190,Z1052,Z1052⟩,⟨Z2162,Z6755,Z2162,Z2162⟩,⟨(R u63 Z3037 63),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4188,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),Z5449,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6917,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨(R u94 Z3218 94),Z7766,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u76 Z593 76),Z4524,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,(R Z5850 u106 106),Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R Z7157 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4782,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),(R (R Z7315 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3882,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5245,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2238 u111 111),(R (R Z6798 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3093,(R (R Z7563 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z379 u24 24),Z4290,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1390 u92 92),(R Z5492 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2531 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),(R Z7802 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z5991,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2698 u100 100),(R (R Z7206 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3465⟩,⟨⟨Z917,Z4838,Z917,Z917⟩,⟨Z1993,(R Z6402 u92 92),Z1993,Z1993⟩,⟨(R Z2885 u24 24),(R (R Z7408 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,Z4854,Z940,Z940⟩,⟨(R (R Z2024 u104 104) u111 111),Z6535,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7433 u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z179,Z3895,Z179,Z179⟩,⟨(R u94 Z1119 94),Z5262,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2245,(R (R Z6803 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3099,(R Z7574 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4310,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1403,Z5507,Z1403,Z1403⟩,⟨(R u113 Z2536 113),(R Z6979 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),Z7834,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z6015,Z1791,Z1791⟩,⟨(R u49 Z2719 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z5057,Z974,Z974⟩,⟨Z2109,Z6619,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,⟨(R Z1180 u88 88),Z5316,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2330,Z6845,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z7671 u92 92) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4367,Z455,Z455⟩,⟨Z1499,Z5729,Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u94 Z717 94),Z4682,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u36 Z1828 36),Z6135,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2776 u38 38),Z7251,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5090,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2149,Z6714,Z2149,Z2149⟩,⟨Z2992,(R (R Z7533 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z293 102),Z4146,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1280,Z5405,Z1280,Z1280⟩,⟨(R u112 Z2378 112),Z6883,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3200 u30 30),Z7740,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),Z4484,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5823,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2623 113),Z7128,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3328⟩,⟨⟨(R u79 Z752 79),Z4752,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),Z6227,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z7291,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5200,Z1065,Z1065⟩,⟨Z2212,Z6761,Z2212,Z2212⟩,⟨(R u127 Z3056 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4228 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1349,Z5458,Z1349,Z1349⟩,⟨(R u49 Z2511 49),(R Z6939 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3224,Z7775,Z3224,Z3224⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4534,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5866,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨Z2678,Z7169,Z2678,Z2678⟩,Z3418⟩,⟨⟨(R Z885 u26 26),Z4796,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1970 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),Z7329,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R Z4876 u106 106),Z950,Z950⟩,⟨(R Z2029 u111 111),Z6555,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2912,(R (R Z7491 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3955,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1125 u88 88),Z5267,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6810,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3109,Z7602,Z3109,Z3109⟩⟩,⟨⟨(R u1 Z414 1),Z4326,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5626,Z1447,Z1447⟩,⟨Z2541,Z7000,Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7847,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4650 u106 106),Z689,Z689⟩,⟨(R Z1814 u100 100),(R (R Z6046 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),Z7218,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z5071,Z984,Z984⟩,⟨(R Z2133 u106 106),Z6659,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z264,Z4038,Z264,Z264⟩,⟨Z1248,Z5344,Z1248,Z1248⟩,⟨(R Z2345 u111 111),Z6851,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3153 127),(R Z7676 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4428,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5737 u106 106),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2573 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1832 36),Z6151,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2781,Z7256,Z2781,Z2781⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5100,Z1032,Z1032⟩,⟨Z2153,(R (R Z6734 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u90 Z3004 90),(R (R Z7537 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4164 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5417,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6895,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3208,(R Z7749 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4492,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5831,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z7136,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3375⟩,⟨⟨(R u15 Z761 15),Z4763,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),Z6299,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2820 63),(R Z7295 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1074,Z5206,Z1074,Z1074⟩,⟨Z2218,(R (R Z6779 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u127 Z3063 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,Z4254,Z364,Z364⟩,⟨Z1357,Z5463,Z1357,Z1357⟩,⟨(R u49 Z2524 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),(R Z7779 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5935,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,Z7184,Z2686,Z2686⟩,Z3454⟩,⟨⟨(R Z889 u26 26),(R Z4806 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6383 u24 24) u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2870,(R (R Z7401 u24 24) u88 88),Z2870,Z2870⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R Z4884 u106 106),Z964,Z964⟩,⟨(R u36 Z2049 36),Z6579,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2927 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3990,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),Z5300,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨(R Z3120 u92 92),Z7623,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1470 u30 30),Z5638,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2545 49),Z7033,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z695 u30 30),(R Z4661 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1820 36),Z6083,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2744 113),(R Z7229 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5077,Z999,Z999⟩,⟨Z2141,Z6675,Z2141,Z2141⟩,⟨Z2976,(R (R Z7525 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z277 102),Z4122,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1262 90),Z5360,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2355,(R Z6864 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7685 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4448,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1536 94),Z5744,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2594,(R (R Z7089 u24 24) u88 88),Z2594,Z2594⟩,Z3318⟩,⟨⟨(R u15 Z732 15),Z4706,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1836 36),Z6166,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2790,Z7262,Z2790,Z2790⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1048,Z5166,Z1048,Z1048⟩,⟨Z2157,Z6747,Z2157,Z2157⟩,⟨(R u63 Z3023 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4178,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5443,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6905 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z7758,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),Z7146,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z6339,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),(R (R Z7312 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3632⟩⟩,⟨⟨⟨Z153,Z3879,Z153,Z153⟩,⟨Z1083,Z5236,Z1083,Z1083⟩,⟨Z2230,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2230,Z2230⟩,⟨Z3087,(R (R Z7560 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R Z376 u24 24),Z4272,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1367,(R Z5488 u106 106),Z1367,Z1367⟩,⟨(R u113 Z2528 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),Z7790,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4622 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R (R Z7202 u24 24) u88 88),Z2695,Z2695⟩,Z3460⟩,⟨⟨(R u90 Z905 90),Z4812,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1978,(R (R Z6395 u24 24) u88 88),Z1978,Z1978⟩,⟨(R Z2882 u24 24),(R (R Z7405 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z4896,Z969,Z969⟩,⟨Z2087,Z6595,Z2087,Z2087⟩,⟨(R u113 Z2946 113),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,Z5310,Z1174,Z1174⟩,⟨Z2319,(R Z6841 u104 104),Z2319,Z2319⟩,⟨Z3124,(R Z7658 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),(R Z5690 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2549 49),(R Z7046 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u94 Z705 94),(R Z4668 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1824 36),(R (R Z6114 u24 24) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2764,(R Z7236 u92 92),Z2764,Z2764⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5083,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2145,Z6691,Z2145,Z2145⟩,⟨(R Z2988 u26 26),(R (R Z7529 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u102 Z288 102),Z4130,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1268 90),Z5371,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6873,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3182,Z7735,Z3182,Z3182⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4468,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u94 Z1541 94),(R Z5818 u106 106),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2609 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3324⟩,⟨⟨(R u15 Z741 15),Z4728,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1844 36),Z6211,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u102 Z2796 102),Z7284,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1053,Z5193,Z1053,Z1053⟩,⟨Z2191,Z6756,Z2191,Z2191⟩,⟨(R u127 Z3045 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4190,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5451,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R (R Z6918 u24 24) u88 88),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3220,Z7767,Z3220,Z3220⟩⟩,⟨⟨(R u76 Z595 76),(R Z4526 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5851 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2665,Z7159,Z2665,Z2665⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4786,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z6363 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3883,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u94 Z1107 94),Z5246,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2240 u111 111),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3094,(R (R Z7564 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z380,Z4294,Z380,Z380⟩,⟨(R Z1392 u92 92),(R Z5493 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z7822 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4630,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1757 102),Z5995,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2699 u100 100),(R (R Z7207 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3467⟩,⟨⟨Z922,(R Z4842 u106 106),Z922,Z922⟩,⟨Z2001,Z6431,Z2001,Z2001⟩,⟨Z2886,(R (R Z7409 u24 24) u88 88),Z2886,Z2886⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26269 ok26269)
