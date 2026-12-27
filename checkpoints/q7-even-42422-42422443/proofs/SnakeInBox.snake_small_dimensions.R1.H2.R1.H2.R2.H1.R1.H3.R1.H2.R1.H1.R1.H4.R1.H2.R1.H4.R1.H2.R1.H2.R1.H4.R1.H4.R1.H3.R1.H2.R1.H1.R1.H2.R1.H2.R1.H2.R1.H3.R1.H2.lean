import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s38166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 111062083518506) (lf 57349)) (node (lf 1826959) (lf 92368640737296) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 9150512902146787754038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 936823494652755976) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9739988966106397196292) (lf 3359063) (lf 101167015591986) (lf 9739988966106397196292)) (node (lf 57727112224777) (lf 83566776254488) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 8265123246295321624660) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 1098955282677268492) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854093) (lf 756694357259911184) (lf 120959835799626) (lf 26939175854093)) (node (lf 12282388627) (lf 1080956277062172700) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 105015306240036) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 14429642899) (lf 14429642899)) (node (lf 1414197357163462682) (lf 8043708250025619996712) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 1098992666072973348) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3424567) (lf 909828284765110320) (lf 1597575)) (node (lf 123156108083344) (lf 819734300911386640) (lf 123156108083344) (lf 123156108083344)) (node (lf 100949364644900102929432590) (lf 16107044922) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 936823494652854280) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342585993) (lf 3195235) (lf 111063023042616) (lf 11342585993)) (node (lf 1044936279962468488) (lf 783709901938868248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 9150666047623862812768) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 111060070252556) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 129757136912476) (lf 88520417976457)) (node (lf 1499191) (lf 13825064988) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 120952655151140) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 9003056024455457079316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 13825761358) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 14966931530) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 891803990382477350) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1098986069003108400) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 113259361976336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 123159530176596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 107761266884616) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 3457393) (lf 8707908139066776682552) (lf 11476885643)) (node (lf 26941189349415) (lf 1116976278525132824) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206549) (lf 945830694914506760) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867123) (lf 7453232284685629177876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 107213658325020) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 1117024657037197340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 14966669354) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 111055640854564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 1597564) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 95665833590830) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 14764728412) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 8707755006783841157158) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 1044949469739221040) (lf 10134560903)) (node (lf 1384489) (lf 9150539902853831098384) (lf 1384489) (lf 1384489)) (node (lf 132505178595473) (lf 136355548954736) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943791) (lf 666609713080860684) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3391869) (lf 134153572876356) (lf 5301739535)) (node (lf 26941189333009) (lf 9150539907251877609496) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116066455) (lf 9396019212) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 1062930883168043028) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 954855485616750627) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639513) (lf 8855256902879259574312) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564843680) (lf 129757338239024) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 974943) (lf 945863679390810148) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 7822104113566684741648) (lf 778267) (lf 778267)) (node (lf 15638077637) (lf 9150593962542034059310) (lf 15638077637) (lf 15638077637)) (node (lf 66528037642341) (lf 630578717843881992) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 1062942977795948586) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 120957688315946) (lf 90119)) (node (lf 2214830097) (lf 9150341744470226436112) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 8265105215404137693238) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712081641) (lf 1062924286098178056) (lf 16712081641) (lf 16712081641))) (node (node (lf 92918464454791) (lf 3391835) (lf 115460666966066) (lf 92918464454791)) (node (lf 57728185999369) (lf 1116976278524887064) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 9150593983432754987092) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192074449) (lf 828739301008605196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 878297594512916496) (lf 9003056054142271029322) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 95661404307484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 122608700391460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122665) (lf 114359142055956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7896026202252887867526) (lf 95668451377198) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825606689) (lf 8265096200508301541416) (lf 3825606689) (lf 3825606689)) (node (lf 1925315) (lf 1044942878508122180) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 14764703780) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3359035) (lf 990893079265738800) (lf 1335443)) (node (lf 417827) (lf 7896026197850478526480) (lf 417827) (lf 417827)) (node (lf 114912858300559) (lf 1080987063388209210) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 1062924286098276360) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3211625) (lf 8117504242315940200504) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 8855220865286147522584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 1564767) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 127552744914956) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 107212048400400) (lf 134156257230956) (lf 720655664502898824)) (node (lf 31339772698647) (lf 15033171996) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160135155924) (lf 129755190755364) (lf 123160135155924) (lf 123160135155924)) (node (lf 1121531563521933496) (lf 936839987327189028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (node (lf 1459221260487139394) (lf 100067235512366) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6778560549) (lf 1062960569982378058) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 1044926379994775590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13288128560) (lf 13221568645)) (node (lf 96218610196615) (lf 123154966773776) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 119861129461846) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211051) (lf 114358336749576) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 3277173) (lf 8560199085085080240196) (lf 1155085)) (node (lf 11142328842871013457934) (lf 117657945423896) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1098999269653364884) (lf 14966390792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798484) (lf 7453250299084138692628) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 548892) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 95668786282536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 70925010313297) (lf 122607894986800) (lf 70925010313297) (lf 70925010313297)) (node (lf 14020102025499227619420) (lf 120952453464100) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129505521677) (lf 1008923975214694486) (lf 51129505521677) (lf 51129505521677)) (node (lf 13893165191) (lf 119858445107246) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 15571083368) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 8707800042780114944038) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 990907372917112880) (lf 13355835527)) (node (lf 57727112241189) (lf 963849493416689680) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670224) (lf 8043735292514105196622) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3539325) (lf 9003056050843736145988) (lf 9731956875)) (node (lf 62125695688721) (lf 8265123213309972791320) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 81370236092436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 7748461254658811691028) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295441557) (lf 1008898686447255592) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 954855485616898088) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 12819251250) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 1062957271447273508) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 684626316519211024) (lf 1319067) (lf 1319067)) (node (lf 127557309087940) (lf 1116988373421981742) (lf 127557309087940) (lf 127557309087940)) (node (lf 13282160193960349040680) (lf 8117197971152999383048) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 7674674290458467172394) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 8560280135584721895466) (lf 1106053)) (node (lf 270361) (lf 95667175669776) (lf 270361) (lf 270361)) (node (lf 1053962173196812426) (lf 9150593966940080570422) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063144) (lf 91268592222216) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 84122371432581) (lf 3375457) (lf 7748515317645549535288) (lf 84122371432581)) (node (lf 101716168335497) (lf 92369177608216) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043744303020015894674) (lf 8855419057754612645974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314385) (lf 990868890009862156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 82209907356971112272592904) (lf 107212047859728) (lf 134154378182736) (lf 82209907356971112272592904)) (node (lf 1466517) (lf 1080959575597105180) (lf 1466517) (lf 1466517)) (node (lf 53332555817045) (lf 122609103093796) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515448) (lf 9002956945263654748180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619751945) (lf 13087719478) (lf 18143619751945) (lf 18143619751945)) (node (lf 175930450837536) (lf 8265105207707556298792) (lf 175930450837536) (lf 175930450837536)) (node (lf 1597603) (lf 1099000917779185732) (lf 1597603) (lf 1597603)) (node (lf 1056889) (lf 1098999263142838308) (lf 1056889) (lf 1056889)))) (node (node (node (lf 872488965) (lf 3522875) (lf 891820483057057840) (lf 872488965)) (node (lf 1315073083908046852) (lf 819734305340571664) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405532717255) (lf 117661569302606) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 8117369107938839773192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033385995) (lf 3342697) (lf 115461069619256) (lf 5033385995)) (node (lf 129204361715851) (lf 100065759117336) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510330785989) (lf 74773166325768) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 9003001976861882023948) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233928) (lf 89620398686232) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11437233557518980268054) (lf 963883575726948380) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14832845012) (lf 1004417077253636134) (lf 14832845012) (lf 14832845012)) (node (lf 8389615723) (lf 93461709930532) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302635278484) (lf 15033983072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940565910645915652) (lf 819750798014988334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 14093639762) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 101166210285606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 13556596784) (lf 882786900221427845)) (node (lf 100617059360903) (lf 7822347307946563190800) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271052884099088) (lf 14362312790) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449960495) (lf 9002956938666584981512) (lf 7449960495) (lf 7449960495))) (node (node (lf 1206980094371930122) (lf 3375481) (lf 8560226106682844512324) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 136349643374616) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1062924286098661384) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 8707628896098669903892) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 878297596123529256) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 8855220874082240544808) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450596896) (lf 114355585286192) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056891) (lf 11945787428) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875817996) (lf 131952335093872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 11677958190) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 16376127604) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 134151559610406) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 15570108464) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 9150593946049359642640) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 8265105228598277226574) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856913489) (lf 8559955859918876213260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 3441023) (lf 114362497499206) (lf 11745222795)) (node (lf 7583703057) (lf 1080947481775046680) (lf 7583703057) (lf 7583703057)) (node (lf 67626206978131) (lf 9932890132) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130775) (lf 7674728321559367811092) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691192343) (lf 107213659013160) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 113260972589096) (lf 136901614297241) (lf 136901614297241)) (node (lf 942115) (lf 882810542673657912) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 1098987168514752548) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 9663905808) (lf 1826977) (lf 1826977)) (node (lf 127557309087880) (lf 116560447045686) (lf 127557309087880) (lf 127557309087880)) (node (lf 136905372803303) (lf 7231790284410349322248) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 7453367404769078444074) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 11945787440) (lf 1597573)) (node (lf 794657) (lf 8264925050528321617936) (lf 794657) (lf 794657)) (node (lf 61028197556295) (lf 13825065018) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 801715503818473480) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268778629) (lf 3490145) (lf 9002893914660080746552) (lf 10268778629)) (node (lf 101166412513416) (lf 8855193843688383250456) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837136) (lf 107761535320076) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82209907429036952849055752) (lf 927848735286345744) (lf 129756465823826) (lf 82209907429036952849055752)) (node (lf 2007225) (lf 1116992771199516700) (lf 2007225) (lf 2007225)) (node (lf 51133398294557) (lf 122609640030244) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 134150351650836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598996) (lf 1597498) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 981877086065737768) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062958370959122502) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 765703199339659302) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 13153894448) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1008885487811117072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125297862) (lf 136353267253326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 101164197019656) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476770955) (lf 3342701) (lf 127555697705016) (lf 11476770955)) (node (lf 15906201741) (lf 9150404799263056248856) (lf 15906201741) (lf 15906201741)) (node (lf 117112149942421) (lf 882810539452432392) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 882786895388770324) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 13087473688) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 1080981565829988380) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 93464864096298) (lf 778331) (lf 778331)) (node (lf 8255135803) (lf 97859890708516) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 963865983540740142) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062964973599031378) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8560172046994641551398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 1098989367538040880) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 927820696397660176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948559) (lf 14630748250) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 134149546344456) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 3539321) (lf 9002956971651933814852) (lf 9731940485)) (node (lf 1071961176664260750) (lf 9150512885654113337368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672278) (lf 76972189581324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 936830091722620948) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564942032) (lf 1826864) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007735) (lf 990893079265738788) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 6715299469142098378768) (lf 270351) (lf 270351)) (node (lf 13356277897) (lf 8265105211006091182126) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1062977062656868447) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 936842186350526506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 1098999263142838320) (lf 13745036271621)) (node (lf 26940786647049) (lf 1116971880747565072) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222074355730) (lf 8265123242996786741326) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695729) (lf 828739301008506892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 1597475) (lf 129755660517446) (lf 13892968591)) (node (lf 63225610002451) (lf 11274616860) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139091) (lf 1062930883168428052) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 8560172037099036901396) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893319) (lf 13087653934) (lf 10268893319) (lf 10268893319)) (node (lf 136901614182553) (lf 123156577386536) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 13959299108) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 79173158928400) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 131953610063926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835915945) (lf 74770012209160) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 8707746001783609655338) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8707773023381373927466) (lf 90117)) (node (lf 8191210140627507527822) (lf 7822176171160722800656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 8265096208204882935862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 9127100424) (lf 16712016101) (lf 16712016101))) (node (node (lf 9740061023700435124228) (lf 3408215) (lf 107764085456946) (lf 9740061023700435124228)) (node (lf 31339370061833) (lf 10200776728) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410819158163) (lf 8855419056655101018196) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 747674507178983436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361898509) (lf 756683906732064784) (lf 127556905664586) (lf 44531361898509)) (node (lf 16308953267) (lf 1116985074618007580) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 8707754996888236507156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 1116988373152940067) (lf 12282159239) (lf 12282159239)) (node (lf 1414197357163397146) (lf 8855364989270316662824) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1892547) (lf 13154902084) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 14093533220) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3506487) (lf 936849882931986480) (lf 1204363)) (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 100949364644899552838074382) (lf 16643981370) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 9127198728) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342651529) (lf 3309923) (lf 8707773031077955321912) (lf 11342651529)) (node (lf 127555698237576) (lf 95667712540696) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 1080987064193646688) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 114358605185036) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 1080971122617221136) (lf 134155183489116) (lf 114908697043081)) (node (lf 31339772796967) (lf 14227767324) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 122610311200804) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 91262686642212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 1080956277868068904) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1004423676739420234) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 936839987327270950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 909835981346619440) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 116557896908816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 8117450172732132589576) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3482023) (lf 108864805060676) (lf 13624369291)) (node (lf 26941189349391) (lf 83571205685272) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 1004418174752014344) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 91269397528596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 10939219996) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 131949717749788) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1062942977796333610) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 114354578391076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 1080977171206242382) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504384708614) (lf 113261375242286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 14967079004) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 7674755353052736733222) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 1062963868517138480) (lf 11208302727)) (node (lf 26940786663461) (lf 954842294161932304) (lf 26940786663461) (lf 26940786663461)) (node (lf 16175079633) (lf 16107143280) (lf 16175079633) (lf 16175079633)) (node (lf 16040911055) (lf 666609713886167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3416479) (lf 8560280149878373056580) (lf 5301723147)) (node (lf 62125695688745) (lf 8043744270026546003992) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 14966423564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 1098959680723877908) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 954855485616971816) (lf 10268876947) (lf 10268876947)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 134153237332016) (lf 843877) (lf 843877)) (node (lf 14093889000144529899614) (lf 13153894436) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 188431) (lf 8264825971336519286800) (lf 188431) (lf 188431)) (node (lf 14027366537) (lf 1008901982364893230) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642281) (lf 6789032397843495747592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 1098971775351783466) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 127554758180906) (lf 155655)) (node (lf 270365) (lf 756683910557270032) (lf 270365) (lf 270365)) (node (lf 1053962173398212802) (lf 8855401025763917086774) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803241) (lf 1098953083654012936) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731907719) (lf 3490139) (lf 127555295051826) (lf 9731907719)) (node (lf 89464347826477860678582308) (lf 6420223625954293252120) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 133605092909203) (lf 9150666041026793046100) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347177) (lf 882782497342357516) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44533509398541) (lf 819744752043212816) (lf 120960238452816) (lf 44533509398541)) (node (lf 1515699) (lf 11677319196) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029609626) (lf 108864469516324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 8117504222524730900500) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1253401) (lf 107214061666350) (lf 1253401) (lf 1253401)) (node (lf 8657510449) (lf 8855392010868080934952) (lf 8657510449) (lf 8657510449)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 1056893) (lf 15570108452) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1044936275599491120) (lf 1597587)) (node (lf 1368227) (lf 8264961079325340647440) (lf 1368227) (lf 1368227)) (node (lf 131405666967751) (lf 1117024657037197370) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 1098953083654111240) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3228009) (lf 8560226100085774745656) (lf 1812045835)) (node (lf 11745452171) (lf 9150368770466037219352) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045589) (lf 129755190755423) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674566190327676371080) (lf 783709901133471768) (lf 9003056064037875679324) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 16107044892) (lf 65424767508519) (lf 65424767508519)) (node (lf 123160135155924) (lf 129749620613156) (lf 123160135155924) (lf 123160135155924)) (node (lf 1153058410315186360) (lf 11140382756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349897) (lf 14362894422) (lf 101715631349897) (lf 101715631349897)) (node (lf 1459212463387459588) (lf 8264961095818015064110) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906709733) (lf 13960208464) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 1062940778772693030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1044943972181000240) (lf 10000375941)) (node (lf 127005338443943) (lf 131951059927056) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 8117504215927661133832) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3309941) (lf 8707773037675025088580) (lf 15944059559941)) (node (lf 11142328842871013425166) (lf 119856968712216) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1098995421161226388) (lf 990866691188293640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250566740) (lf 7674611227969055965204) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161191059) (lf 113262784528412) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 7822203205952626606120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600452128) (lf 107764957872176) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14020102025499227553884) (lf 127550328537124) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 15503909063) (lf 123156980039726) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 15839256684) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 120957419880486) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 1044950569250865200) (lf 11208417415)) (node (lf 31339370061863) (lf 8265123208911926280208) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 8265096221399022469198) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3359103) (lf 9003074065242245660740) (lf 9731956871)) (node (lf 3288670225) (lf 8855446045267516456984) (lf 3288670225) (lf 3288670225)) (node (lf 9076798001593970114710) (lf 81370236190740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1080956280485314600) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 1080956277062320168) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 14966734898) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 1098986069003108388) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 756683904920027152) (lf 1319063) (lf 1319063)) (node (lf 114362498449544) (lf 12214288438) (lf 114362498449544) (lf 114362498449544)) (node (lf 13282196222757368004648) (lf 9002641686692668473352) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 101166478721066) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 828760191729549360) (lf 1138821)) (node (lf 6509830169) (lf 7600842263873569800208) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 8117315064743311228936) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454789) (lf 3408225) (lf 107764488110136) (lf 92918464454789)) (node (lf 128105521160359) (lf 7600815246673852039192) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929188018558074372242) (lf 9150566962934502342742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014928) (lf 7453313345080875483148) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907429028706310520840) (lf 10939924496) (lf 9003002014245277368400) (lf 82209907429028706310520840)) (node (lf 2007219) (lf 1116988373152940060) (lf 2007219) (lf 2007219)) (node (lf 68725987057755) (lf 114355585286180) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 120956211920916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759285257) (lf 963870386754863158) (lf 31337759285257) (lf 31337759285257)) (node (lf 175930450772000) (lf 8855401018067335692328) (lf 175930450772000) (lf 175930450772000)) (node (lf 8929278100447367282850) (lf 13289119814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 1062977062656868388) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 909834881834975280) (lf 1409359877)) (node (lf 1315106069458231330) (lf 9664151568) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 113813078204559) (lf 119860592590926) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 9002812823478508863496) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3178861) (lf 8117513249515194957880) (lf 5033517067)) (node (lf 1053937981793255562) (lf 7600878297068635340824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206611) (lf 860280996443275272) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 9003056020057410568204) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155217544) (lf 10200834072) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512781245968695318) (lf 1117005965339246620) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15034196180) (lf 12819152934) (lf 15034196180) (lf 15034196180)) (node (lf 8389615707) (lf 828755793682972708) (lf 8389615707) (lf 8389615707))) (node (node (lf 828746454143238280) (lf 16107462768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369674949) (lf 11677417518) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 14966997074) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3227975) (lf 990902974870536240) (lf 1105927)) (node (lf 127005875364007) (lf 7896134284241535614992) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771728) (lf 123159932829786) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449927727) (lf 120955406614536) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 8707800059272789360708) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 10201563160) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 1098983321566609416) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 828743699055116308) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161240211) (lf 92369915953192) (lf 14161240211) (lf 14161240211)) (node (lf 3825655849) (lf 9150368779262130241576) (lf 3825655849) (lf 3825655849)) (node (lf 141302345474257) (lf 115461539381296) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056887) (lf 909828284765110308) (lf 1056887) (lf 1056887))) (node (node (lf 10478164980977407000588) (lf 684626310076760080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 8265069182209072152622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 16375513183) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 828755793683021866) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3342673) (lf 15838576688) (lf 1122313)) (node (lf 57728185999399) (lf 1008885489690476560) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 8855401038958056620110) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856913457) (lf 8707529812508821061644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706443) (lf 3506559) (lf 8707800060372300988486) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 1116976278794076184) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 14966489108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 7748515297854340235284) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838675991) (lf 11677319203) (lf 5838675991) (lf 5838675991)) (node (lf 12416524441) (lf 116559507521576) (lf 12416524441) (lf 12416524441)) (node (lf 106994141370981130044981282) (lf 936849883938816056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 13556596772) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 1008885487810871312) (lf 1269911) (lf 1269911)) (node (lf 127557309071496) (lf 117659958689846) (lf 127557309071496) (lf 127557309071496)) (node (lf 16175145191) (lf 81372987424776) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 7674728333653995716650) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1044932977064558640) (lf 1138823)) (node (lf 10805780625) (lf 8855220860888101011472) (lf 10805780625) (lf 10805780625)) (node (lf 43435743043599) (lf 14227767354) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 828737101985349640) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342520453) (lf 3514795) (lf 7674737348549831868472) (lf 11342520453)) (node (lf 127555698237606) (lf 9150341748868272947224) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995625029) (lf 1008923972597448790) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731804368) (lf 8117450174931155845132) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 134154512400466) (lf 79724190736521)) (node (lf 16443187349) (lf 475164) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605853) (lf 1564708) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 8560280123490093989908) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598984) (lf 117658683621434) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1004418179181199434) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 801731996492890150) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 990899676335603760) (lf 2483134469)) (node (lf 1368103) (lf 1080943082922786832) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 13825441870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441600868458) (lf 8117396129536604045320) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624254603) (lf 3285391) (lf 129754720993336) (lf 13624254603)) (node (lf 1941645) (lf 819738703387082776) (lf 1941645) (lf 1941645)) (node (lf 134704470319253) (lf 891817738707189768) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 9932406804) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 1008895936929988632) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 1008926169741606940) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 882810541734133802) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 101158828245028) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 16644595832) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 1008901980485533742) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 8707745999584586399782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 945870276460675120) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8043735258429244735504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448465) (lf 131956428636256) (lf 14027448465) (lf 14027448465)) (node (lf 16175194319) (lf 9003001974662858768392) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174300680324) (lf 3187075) (lf 120959433146436) (lf 79174300680324)) (node (lf 1071961176664227982) (lf 927825094444171288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248573974) (lf 122604942032908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1117027414004498644) (lf 9932505108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46730922074131) (lf 11274838056) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136281) (lf 7600878305864728363048) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013431976714698912) (lf 120952655151152) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1007727) (lf 1044936275599491108) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 684626312090026000) (lf 778273) (lf 778273)) (node (lf 15638077639) (lf 8855401021365870575662) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 11408900138) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541129293829) (lf 3293523) (lf 1062977062656868400) (lf 22541129293829)) (node (lf 57727649128485) (lf 756688302966538264) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410953392339) (lf 1008919574550937678) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 882782497342259212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 1335363) (lf 134153707094086) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 927833887449874460) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 105014769303588) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 8707745989688981749780) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 1008913530592428078) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628641944) (lf 131952670539816) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 990906273405468708) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 6420223621556246741008) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 136351656640566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257833) (lf 801715503818375176) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 7453376411968333201450) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 114360618450986) (lf 155653)) (node (lf 1318945) (lf 8264898028930557345808) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 8855392018564662329398) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 990866690986508296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740061028098481635332) (lf 3424599) (lf 114361155321906) (lf 9740061028098481635332)) (node (lf 57728186064937) (lf 1008889885857382424) (lf 57728186064937) (lf 57728186064937)) (node (lf 133604958691475) (lf 9150566961834990714964) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107241) (lf 91268860657676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 878294295977984016) (lf 129755928952906) (lf 26939175854089)) (node (lf 16308920467) (lf 92367298560028) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 105015708942372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393785) (lf 111060607123476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 1116988376039227438) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 9150512894450206359592) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 13154115652) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 990907372917112868) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3522871) (lf 945857082320945200) (lf 1335435)) (node (lf 319523) (lf 7600878292670588829712) (lf 319523) (lf 319523)) (node (lf 114912858300615) (lf 954876376337989690) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 990866690986606600) (lf 15906726059) (lf 15906726059))) (node (node (lf 6198790635083801870468) (lf 3342691) (lf 7748569360841078079544) (lf 6198790635083801870468)) (node (lf 1400875) (lf 7600842268271616311320) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1117015861212676192) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332435) (lf 8117504218126684389388) (lf 8255332435) (lf 8255332435))) (node (node (lf 114909770817677) (lf 1116999919636250640) (lf 129757942218856) (lf 114909770817677)) (node (lf 31339772796951) (lf 14362001436) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861204) (lf 127556167467044) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 828753594659684388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954912905) (lf 14228414548) (lf 88520954912905) (lf 88520954912905)) (node (lf 1728707) (lf 1116985074887098408) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1044946171204460618) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 936857579513495600) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 117657408552976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 136353669906516) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051044) (lf 9002893888271801679880) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624500363) (lf 3506545) (lf 8707755023276515573828) (lf 13624500363)) (node (lf 61026184060967) (lf 113259898847256) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364932) (lf 12818907144) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936103172250681444) (lf 8707610881700160389140) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 286748) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 6715398561528040243240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 115454224236580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119857170497674) (lf 113262784905294) (lf 119857170497674) (lf 119857170497674)) (node (lf 14430101703) (lf 116559910174766) (lf 14430101703) (lf 14430101703)) (node (lf 7986798631) (lf 15570821224) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 8707773021182350671910) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1098992666072973360) (lf 13355786375)) (node (lf 31338833174565) (lf 8265105194513416765456) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206673) (lf 16644014200) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 6567707499954620760076) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 3441021) (lf 9003002007648207601732) (lf 5301723143)) (node (lf 3288719377) (lf 8265105198911463276568) (lf 3288719377) (lf 3288719377)) (node (lf 999917328870719638) (lf 1062926485121916940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 7231952420594004721684) (lf 7986896983) (lf 7986896983))) (node (node (lf 14295408787) (lf 963877533915988008) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750265880) (lf 819747499480105000) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 990899676335603748) (lf 2105595) (lf 2105595))) (node (node (lf 778263) (lf 8855121781696298680336) (lf 778263) (lf 778263)) (node (lf 15637979273) (lf 9150666020136072118318) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860044900) (lf 7231754255613330292744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 7231952432688632627242) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 129753781469226) (lf 155659)) (node (lf 6509830173) (lf 6715398548333900709904) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 8265123229802647207990) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145129) (lf 6789149491433807593480) (lf 16175145129) (lf 16175145129))) (node (node (lf 10268778631) (lf 3277149) (lf 129754318340146) (lf 10268778631)) (node (lf 89464347826477860678582280) (lf 6715371531134182948888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605361344659) (lf 1080980467123880020) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507057856721) (lf 936825693676109836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 127557308317776) (lf 44533509398537)) (node (lf 12416606357) (lf 927837185984806940) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 111063492804644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 115458653700116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 100066497347638) (lf 13745439023113) (lf 13745439023113)) (node (lf 175925618933792) (lf 9150539916047970631720) (lf 175925618933792) (lf 175925618933792)) (node (lf 1990851) (lf 1062957277017636932) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 15838576676) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1062950674377408560) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8855256889685120040976) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 136347764326458) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 7748434226463977652232) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3260777) (lf 8707800052675719594040) (lf 2885787659)) (node (lf 15772016811) (lf 783709906368053272) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 666607518017028104) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 134149814779916) (lf 16846332147) (lf 16846332147))) (node (node (lf 936828446616682632) (lf 783709902542848024) (lf 9003074085033454960744) (lf 936828446616682632)) (node (lf 30239992635415) (lf 16643981340) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155924) (lf 134153237332004) (lf 123160135155924) (lf 123160135155924)) (node (lf 1153058410180968632) (lf 990883183660941348) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6789122479188201341064) (lf 14631067738) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 8855256906177794457646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443580645) (lf 14966980688) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 1098969576328527910) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1062958370958917680) (lf 13221601413)) (node (lf 100616656707719) (lf 136349106503696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756686) (lf 131955757547606) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211023) (lf 115457848393736) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 114362363281476) (lf 9887580933094851559428)) (node (lf 11142328842320922066958) (lf 123155503644696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9003002017000365523092) (lf 1044940126038065160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 93468420816916) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 131952334995484) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7895990182247599030312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 122609103093808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020088513050675347548) (lf 129749620228132) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10477894764999764770828) (lf 1117015863829921888) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14430036103) (lf 131953073193006) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 15838576735) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 127554489745446) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 1098993765584617520) (lf 13355901063)) (node (lf 26940786663433) (lf 981863891926204432) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 8855392031758801862734) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 81373255860236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3383707) (lf 7674755370644922777670) (lf 11745239183)) (node (lf 7583703081) (lf 9150593950447406153752) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 8117396136133673811988) (lf 16712130803) (lf 16712130803))) (node (node (lf 954846693886673028) (lf 1080971124227833896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107875993) (lf 1116985074618155048) (lf 101717107875993) (lf 101717107875993)) (node (lf 942187) (lf 1044940128856637490) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 13288128548) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 783705503086903312) (lf 1319055) (lf 1319055)) (node (lf 1044949476048404616) (lf 1116992771199549494) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13282196226605860044840) (lf 666607514057605128) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 8560118005998136262698) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 882803388063301680) (lf 1204357)) (node (lf 270353) (lf 7822203192758487072784) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 1080963974449463350) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 8560036922513145774088) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731907717) (lf 3440993) (lf 8117450199120411656248) (lf 9731907717)) (node (lf 128104447402121) (lf 7822176175558769311768) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206032956583854226) (lf 981902374833176662) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 7674674273965792755724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82209907429036952849072140) (lf 13087408144) (lf 120960372670546) (lf 82209907429036952849072140)) (node (lf 16443138197) (lf 12214255644) (lf 16443138197) (lf 16443138197)) (node (lf 53332555816989) (lf 115461539381284) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 127553281785876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84626873552489231146975240) (lf 1080963977066709046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1441222253261226016) (lf 8265123222106065813544) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069)) (node (lf 1056881) (lf 1099005860212703268) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 936856480001851440) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 927820693310488592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 123159127523406) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3195245) (lf 9002956965054864048184) (lf 9597722763)) (node (lf 1400973) (lf 8264961083723387158552) (lf 1400973) (lf 1400973)) (node (lf 121510330785941) (lf 860285394489851912) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 747678904554389524) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 10939990040) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 1080980466318344220) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 11140849702) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 882798990016725028) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635278472) (lf 16107724912) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14295801989) (lf 927837185984905262) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 1004423677276291154) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7674728331454972461094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1044946171204288560) (lf 1543577607)) (node (lf 127005875298439) (lf 8265069165716397735952) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271053890756624) (lf 131956025983066) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7449731119) (lf 127552476479496) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094371930116) (lf 3449251) (lf 115461874925636) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 7822347312344609701912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 47834326425623) (lf 1099000913752653832) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114405) (lf 882786895388868628) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 107213658472488) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 783718702461075496) (lf 3825655833) (lf 3825655833)) (node (lf 123709890896033) (lf 1564720) (lf 123709890896033) (lf 123709890896033)) (node (lf 1056879) (lf 936849882931986468) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875768844) (lf 6198790635077291409424) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14027382981) (lf 927837189072076846) (lf 14027382981) (lf 14027382981)) (node (lf 16577781959) (lf 16376389748) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 882798990016774186) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 16375513136) (lf 13745036271623)) (node (lf 57727112241161) (lf 9150666003643397701648) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 9150548944137946316878) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 9002677717688710758412) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 3539327) (lf 120959567364166) (lf 11745222791)) (node (lf 1466419) (lf 783718697226534940) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1044940126843371540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 117659019165736) (lf 16711622825) (lf 16711622825)) (node (lf 1892581) (lf 12819300408) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 1044946171204288548) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 1080943082922541072) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 119858981978166) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 8117233999950018412552) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 107763548586026) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 882806686598234160) (lf 1204359)) (node (lf 15100813465) (lf 9150368766067990708240) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929465414) (lf 14362001466) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 882780298319101960) (lf 7181262891) (lf 7181262891))) (node (node (lf 92919001391241) (lf 3539297) (lf 108863999754296) (lf 92919001391241)) (node (lf 127554691580040) (lf 756688308603781144) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327672045651) (lf 9150666042126304673878) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011597586640) (lf 8560172032700990390284) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114908697059469) (lf 1008895936393117712) (lf 9003002015344788996178) (lf 114908697059469)) (node (lf 2007189) (lf 131948912001052) (lf 2007189) (lf 2007189)) (node (lf 68725987057749) (lf 778276) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 9003001981259928535060) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345582600) (lf 131952334995514) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 13557555274) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 828753594659766310) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 1044942872669356080) (lf 4630618117)) (node (lf 30239724216359) (lf 1116971880478621712) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 117661971955796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399517284) (lf 8560117987306438590472) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476787339) (lf 3375473) (lf 134152767569976) (lf 11476787339)) (node (lf 15839084684) (lf 10201022488) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206597) (lf 909832137216704520) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 747678905225494548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 1080953530968047640) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1080983764853276700) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 12819185706) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 107756703318052) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 1335420) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 1080959575597203502) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 1099000918718709842) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 7453376409769309945894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 13959299120) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 8265096187314162008080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132506252353743) (lf 136354475212896) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 8707908112678497615880) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3219847) (lf 127556503011396) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8265096191712208519192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 882810539720867852) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 990873288056373268) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 7896026211044618059816) (lf 3825541145) (lf 3825541145)) (node (lf 1153045214564941984) (lf 127556167467056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 909834881834975268) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 83572547584016) (lf 221207) (lf 221207)) (node (lf 14027382921) (lf 8265123225404600696878) (lf 14027382921) (lf 14027382921)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 990885382684278826) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 1099005860212703280) (lf 22541666230281)) (node (lf 31338833158153) (lf 783709901133414424) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 1080977168588996686) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129454063665) (lf 9395535884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 89619861569552) (lf 9003074066341757288518) (lf 1187857)) (node (lf 11289920813158002606098) (lf 954855485616750620) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 12818186276) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 9002893894868871446548) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429659287) (lf 1080959575597105187) (lf 14429659287) (lf 14429659287)) (node (lf 1414162721943142426) (lf 136350717116456) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876131) (lf 909834889686761540) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 1044949469739221028) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 6715371526736136437776) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 12214829110) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803301) (lf 828737101985251336) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 108863060230186) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 8707800044979138199594) (lf 286725)) (node (lf 2214830105) (lf 8855193839290336739344) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 8043744286519220420662) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638241449) (lf 1044909887320260616) (lf 15638241449) (lf 15638241449))) (node (node (lf 84122371432583) (lf 3490135) (lf 8560226096787239862322) (lf 84122371432583)) (node (lf 57727649128457) (lf 1080947480969052184) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 8855446078252865290324) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 93467883945996) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175837705) (lf 783715955024183312) (lf 134153975529546) (lf 26939175837705)) (node (lf 133602945163411) (lf 819750793317302300) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 107764957872164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295481) (lf 8707773011286746021908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 1116988373153112110) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 927833890537193512) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 14966882372) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1098993765584617508) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3277113) (lf 12348489776) (lf 1597579)) (node (lf 352291) (lf 7822239221555506102288) (lf 352291) (lf 352291)) (node (lf 131405666967755) (lf 1008923970718318650) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 1044909887320358920) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3178857) (lf 114361557975096) (lf 1138699)) (node (lf 32438747488267) (lf 8264925054926368129048) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045637) (lf 1117024657305698416) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 120955675049996) (lf 8255332403) (lf 8255332403))) (node (node (lf 114909770817673) (lf 89619862355984) (lf 134155988795496) (lf 114909770817673)) (node (lf 65424767508531) (lf 14630469660) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890978005) (lf 127550328922148) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 891803990382395428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349909) (lf 14228676692) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 819750793585803310) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062960575552520266) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 990883183661023270) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 945864778902454320) (lf 10000343173)) (node (lf 100617059377319) (lf 119856431841296) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 14228095060) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 111063828348996) (lf 7453250302387237781643)) (node (lf 11142049619144025096206) (lf 116558433779736) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 990909030104334484) (lf 9127583752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724918087124272316500) (lf 765693303735009300) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 1335324) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 783718698031890472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 105015708942384) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619436) (lf 393252) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944730714125) (lf 1008922875703066708) (lf 15944730714125) (lf 15944730714125)) (node (lf 15503843527) (lf 117659421818926) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 15570108511) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 114360350015526) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 14093533232) (lf 11208351879)) (node (lf 22542605918217) (lf 8855401004873196158992) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948497) (lf 7896161339924160348238) (lf 16174948497) (lf 16174948497)) (node (lf 16040714415) (lf 7231790286609372577804) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3506557) (lf 8707908145663846449220) (lf 5301985295)) (node (lf 7583703087) (lf 8855401009271242670104) (lf 7583703087) (lf 7583703087)) (node (lf 1108007568553951382) (lf 105013292859412) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 7674674278363839266836) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876933) (lf 981877088682983464) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 11274764328) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 891817741525762098) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 1044942872669356068) (lf 2105591) (lf 2105591))) (node (node (lf 10551960966120767406094) (lf 9150269686876188377104) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15638077577) (lf 1080959576402952238) (lf 15638077577) (lf 15638077577)) (node (lf 108807751488355205487820840) (lf 76974940848136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 7305739408983605051434) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 134151828045866) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 783705503892357136) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 8855446061760190873654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016041) (lf 7674593206973476683784) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520455) (lf 3318163) (lf 8707908135768241799218) (lf 11342520455)) (node (lf 89464347826477860678565896) (lf 756688304174596120) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8929206034056162730178) (lf 8265123247394833252438) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347153) (lf 9395634188) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 82208726765350394861289480) (lf 89619861815312) (lf 129756331606096) (lf 82208726765350394861289480)) (node (lf 16443187379) (lf 1008901980485435420) (lf 16443187379) (lf 16443187379)) (node (lf 1810525) (lf 111057050353700) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 8117513229723985657876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759301653) (lf 12215148598) (lf 31337759301653) (lf 31337759301653)) (node (lf 175930450837552) (lf 954855488301465640) (lf 175930450837552) (lf 175930450837552)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 16375513124) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1098979471933243440) (lf 1089541)) (node (lf 1466531) (lf 9150404794865009737744) (lf 1466531) (lf 1466531)) (node (lf 131405666967695) (lf 116562057658446) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 97865662087176) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3309929) (lf 9002947957855609290808) (lf 5033271307)) (node (lf 15771984011) (lf 819738698957897752) (lf 15771984011) (lf 15771984011)) (node (lf 12544200348022960848916) (lf 105012487553032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662547) (lf 8560280119092047478796) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233932) (lf 878297595049787416) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633159703) (lf 1015836) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034196186) (lf 1004410480183771174) (lf 15034196186) (lf 15034196186)) (node (lf 8389615731) (lf 1044926379994693668) (lf 8389615731) (lf 8389615731))) (node (node (lf 720660063086346376) (lf 15033720928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940565910645915652) (lf 9150404811357684154414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 14094426194) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7674674288259443916838) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 936859778536783920) (lf 13221666949)) (node (lf 127005875314855) (lf 9664692240) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 136353804124246) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 8117504248913009967172) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 131951596797976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 1062954524547579912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114419) (lf 8560054943508725055508) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8264925063722461151272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 114362027737136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 14020102025498824900700) (lf 134148203610148) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875818004) (lf 1117024659922944112) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503777927) (lf 136351119769646) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 15839518828) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 129753513033766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 14764703792) (lf 13356032135)) (node (lf 57727649128487) (lf 8855446040869469945872) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618214931) (lf 954876379022393422) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946257) (lf 8117234002149041668108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892722831) (lf 3408255) (lf 8707773038774536716358) (lf 13892722831)) (node (lf 62125695639569) (lf 9150666008041444212760) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398278219) (lf 12819005460) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 9002839851673342902292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 92369916493864) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 92367298707496) (lf 136901614297257) (lf 136901614297257)) (node (lf 942147) (lf 1062954527366152242) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 1044943972181000228) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 79168729743376) (lf 1564833) (lf 1564833)) (node (lf 127556637982856) (lf 113261912113206) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860028456) (lf 666607514862911496) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195173) (lf 7305793452179133595690) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 936846584397054000) (lf 1335429)) (node (lf 6509830161) (lf 7895990169053459496976) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139655) (lf 1116992771468492854) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 93467615510536) (lf 7315742795) (lf 7315742795))) (node (node (lf 92919001325701) (lf 3473761) (lf 8707746009480191049784) (lf 92919001325701)) (node (lf 128105521160329) (lf 8264898033328603856920) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056095482002) (lf 8855446079352376918102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1085498367919587536) (lf 101164465455116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82209907429036952849072136) (lf 927831143100301328) (lf 127557442535506) (lf 82209907429036952849072136)) (node (lf 1515669) (lf 1080963973643681820) (lf 1515669) (lf 1515669)) (node (lf 68725718605909) (lf 115455096930340) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710125199416) (lf 129752305074196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330320810210796666888) (lf 1335354) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 565315) (lf 8855419032465845207080) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 14966898758) (lf 7315726437) (lf 7315726437)) (node (lf 1056865) (lf 1099008059235991588) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 945863679390810160) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 963849490866323472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 131955220676686) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 7674674271766769500168) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3244397) (lf 120958627840056) (lf 10403029131)) (node (lf 1941675) (lf 8855256894083166552088) (lf 1941675) (lf 1941675)) (node (lf 134704470319301) (lf 860288693024784392) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 81367081975828) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1008923970718318620) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719)) (node (lf 8255332443) (lf 11408850980) (lf 8255332443) (lf 8255332443))) (node (node (lf 828750302635262088) (lf 16643981347) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1026937276495052932) (lf 954858784151781422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008067021611204) (lf 1044950575089516626) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 107763280150566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 1062960569982206000) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 9150512881256066826256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101206735) (lf 136354072559706) (lf 15101206735) (lf 15101206735)) (node (lf 16175194347) (lf 129751499767816) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3506553) (lf 8117513256112264724548) (lf 9731940491)) (node (lf 1071961176664260774) (lf 7896134288639582126104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672326) (lf 105012755988492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114389) (lf 909808493555744788) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 819747495050919976) (lf 8120639543) (lf 8120639543)) (node (lf 141302345474209) (lf 778288) (lf 141302345474209) (lf 141302345474209)) (node (lf 1056863) (lf 12348489764) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 6420151563962208682000) (lf 270363) (lf 270363)) (node (lf 15637995717) (lf 8855392014166615818286) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 1099000919389798492) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 909820588183650346) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293831) (lf 3195219) (lf 1044956066809086000) (lf 22541129293831)) (node (lf 31339370061861) (lf 1080943083728535568) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 963883578277150798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 76969035464716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 10939293754) (lf 127556637229126) (lf 13892706439)) (node (lf 32439284424723) (lf 819747494782369820) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 1062954525352886292) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 11677491246) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 119858042454056) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 14966784056) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 1098989367538040868) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 1116971880478375952) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 123157516910646) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016103) (lf 747672307484622856) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 8560172049193664806954) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 891813885987192880) (lf 1335431)) (node (lf 15100813457) (lf 783705508321542160) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 15033172026) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 909801896485978120) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268844169) (lf 3162467) (lf 7674755362948341383224) (lf 10268844169)) (node (lf 1044936279962468488) (lf 6715398552731947221016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 9150593986731289870426) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 8707754992490189996044) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 127558113624156) (lf 114908697059465)) (node (lf 134152768077972) (lf 136347495383068) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555767837) (lf 1826852) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 8707908119275567382548) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 10939760698) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1008898683830009896) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 13556768842) (lf 7852630117) (lf 7852630117)) (node (lf 141303889133792) (lf 882796790993518630) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1062957271447273520) (lf 2483200005)) (node (lf 56628540137479) (lf 79173159174160) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 119860995244116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639378441600868452) (lf 7748515291257270468616) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624270987) (lf 3441009) (lf 9003002001051137835064) (lf 13624270987)) (node (lf 1433647) (lf 1080947480969297944) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 909801897895477256) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 92369915805724) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 1080987063388209180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 11409285162) (lf 1843423) (lf 1843423)) (node (lf 138004951548122) (lf 108856349163556) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 6107389979) (lf 1015875) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 1116988373153038382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 14765514844) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 108862791794726) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 990906273405468720) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 8855391997673941401616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573265) (lf 15033401440) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 9003056017858387312648) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3375485) (lf 129755526299716) (lf 3154255887)) (node (lf 3288719401) (lf 8855392002071987912728) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 12818939916) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 1044916484390125588) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981044251920580612) (lf 927848736896958504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639529) (lf 8264961092519480180776) (lf 8120639529) (lf 8120639529)) (node (lf 9445746397716005126304) (lf 129749620613168) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 974959) (lf 936856480001851428) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 7600743184681767469072) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 8855446057362144362542) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642343) (lf 630578717038575624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440925) (lf 1044928579018031146) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 1099008059235991600) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 819738698689249304) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 8265105231896812109908) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184944) (lf 1044912086343516172) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9346855575561) (lf 756683904920084496) (lf 114362765934666) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 1008898681950502940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 6375735332) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 7453376399873705295892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 1080959575597277230) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357163462698) (lf 11275305000) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1062963868517138468) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 756683906128085008) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 7896134305132256542774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175145189) (lf 882780298319003656) (lf 16175145189) (lf 16175145189)) (node (lf 3375401) (lf 7674755355251759988778) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p38166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409a427c56f1c723d5c14082230f56165411b856f1c72424c3d587a721420e6c2ca87f50f5e212c1d6472d8bba0fba394c72d0ece1ca23d5c0351ead1e9e3d591b5217a15ec2bb87a7072e0e7484990b10b6642ec20884f7216e1d144df47a78f5615bc71c85950af615dc43c90930b663d5c85d8281081e44dc3f687a3109e1e9c8d890a68f4f19dc2ca87ef0fe21e9c3d488a9116e17a42b48638a31b46f43f85151910223b43ea4879a36a42f43d5856f1c7221e442187a3109e0e9c2ee857b0aee103c8d883f2a10312b425384a11dd642dc858814b234121e62ca857b0aee0ebc25384a1231a10423d5d1b5217a16543d59093210215bc71c80bb1d2e00c42ca884b0f5e1fd47ab8811850244da3d5c56f1c7202ec74b8031018a3fac11380a7004646d485e85950b663d5c85d82810c3244dc3f687f10f461ea444f87bd116e1eac8538811216e21e4858839d0d4215cc2df83d5213921e62bd85790962469a408c7450c791eae0188109019d15be8cd90930b663d5c85d88110f56466c84985b3217646d485e88790d4242c42b7856d014e008c2ca857b0af20ecc1f18495214e13b433b83ff22a218e28cdc3a7233646d42ee85b6a34315ec2bc8499094246a243cc879233642ea8cec27b226d466e2ca91b5217a1eac2d990932102212c3d787f51eae088c8dc91b690f321e47ab5081872e0eb41d4803d09323a5c05b919a90f318cc8da85dd0b2a088c2db88110736185c1f183d9214e427433b85bf0c7215cc45988db113d20463d590a101763a5c0628feb0c32088c2ca91a10fe21ea481388b70ff319e431c47aba36a42f48ce857d0af63d5c8e29093009200b43fc91b30f551fe635086a32162055484047ab9eae1fe4775803f236a42f41118595046e1fb43d1889f0fe61eac8e290930b6642ec4088feb0c3221e4850839b239921e62ca857b0aee21e42084811856a3d5c8e290930b6642ec74b87f91dd600fc1118595046e1fbc3d388110afa15dc813867923a20bcc15f82b28ff346742be857b1eae47148498049005a16cc85d85950aee35d46bb91c904661fbc3d38811239e3fac15987f91f620b3c8e991771d2e048406d47f98aee3d5c2be91c52126088c2ca91c904661fb43d191cf1fd60acc15f87f90b82090c02e91caa3a70afc813867905e6474608583e3214d473e7ab8223236a42f48ce857d0af647148498049005a052484086a30b2a16cc85d91c904661fb43d1814b2162227c1ce8619239b15cc2df91cb87b24272119c223046547268d98f56a33f088c8cf51c78c2e18e28e2cf5700860e5c11191b5217a16548e380471dd647148cb51c79eae010c111919d236a42f42ca857d0af600b48e191c590961ebc3fa91b6a3870e5c8cb83b11dd612840a590b0a383186431c51bb856a3faa8dcc5b31eae010c849519da372018c7d882250b2a3d5c1348043212616cc85d919d046546e68dc91bb1ead46fe42391bd919e22da8ddc0631f6208942ca8269046d46e67ab8065213a1fd43d7884b073216548ce90bb0b660eb4849519d80c63ec413485950fde1e9c4548065213a16fc8ce85e8a36f46cc11b51b59eae16d48498043072e16541d68f570b6a424c021859510961ebc3fa9137236709ec81351b1882a109484e85bf00b20f0243cc879095612948c6d0b709ee42c243cc879119246343648745216d46be7ab803b217a088c2ca8239072e16542bd85790fda1fd43d187af10b2212c1d891970932129c2508eeb216e42c40a5849509da13dc85080af0c2e0ffa8d6c6fd030e0d2a8d5c223047146a685891a789ee12528d2c85911b6210a8d1ce39020e409a8d0cf57233f00ec11c519d8cf2409a11ac03d044e16a411a519b872e465c7758023002635d46bb83ad007a00dc74b8e39016a05b48ccc1a5033e080a8cbc5a5008212b41d851958d161a143c05193894a04f40b051918b4e08e28c7c6fd030e139a8c6c4ed09ee42c41ce86a1027a11da8c5c16123131fcc3e7c8bb0f9d461e38c871d0f0146160cd871511af1f6444d88d6a307196c34c518183da07ac16d8777069945fe32e82daa2fb05c437183350e2a207447688d0a2f314fc2b0469d874645e231fc5cf05260cf4035825c8c7718fc2b2863a8d2f1a5c3b4869ca2f7185c31e51798c5e03142075177828e0514101515fa2be1fe28bac667087945ce1c3866705b545c61c382d8a2df15143338440a2db05ec1b481aca2d7151421e4857911e215a8b4c8ed1179459e46d8858a2cb1e8c4275163800e00042e08242a2c3213c8afc8db114d45361cf914c9007236c401515d902e216a8adc0070006186415451598c32185c7f851578f5621e28aac5bf078121463d388a8902f1e9c42847fb8ff6237440b515390be201a8a8c85911b622ca8a7c7870d0545362da84c3076d0b561c382d490bf1ebc42f48058ff62374402514b91b61fe28a4c8970f8f230c3e35147830206140165145830605fc016514382f205dc016514181be0b9408b513f80de097289ec82911da237a044c089012600b289dc76d0ed20aac16c50c18cfa19ec8605137844608d2491d13713020b94491513985ce0bc4507513785ce0bc4484513580ce01ac101513385ce0bc450e5131809a0eda6eed1311bba00c401a8e609bbb44c46f6803b1bb944c60198039007e377a897c2190721) (ReplayFast.packedGroup 6 0x23c43b148a191d61d8a2b9c8a10ae5227e44f85728fd722942b947e9914615ca0f3c7eb03cd1f963f481e68f5b1f940f3400f8f5a003a3d2c7a5001d1e863d0800ea50b013c25f83b689e714e427944d78a76135a26cc53b09b1136e29d84da884714f4211441d8a7a1072210c53d08410fee1cd83fa87ff0e6c1ff43f987360fe223bc39d08ed4a0e29b854c8a9714dc2a55269873e49a292dc21924b5158629f856096c714fc5b1522184564882898c39f2261481e2a19206a45b08b49165229874a48a28ecc5d923b147c610b91f0a5031e5c4df51d5874647528efc6bb23bd46a61d191a8a32f0e5c8cb527f8b46467a8dbc3a3236d21e61cc8878a34315048d0517f870e45fa16bc38705ad0b761c382dc888315142205263874644c2282c5410a090ede1cf83b688270e8c209440d87461032205c3a3081510ee2a2843a8873151421c443f8a8a10fa1a4c38506910d361c2834c869f0e141a7425d8456097212cc22b04b1097e115825e892f0e9424b4491874a124212bc22b04ad13ae2a184ea89d3150c27444e78a86139a1a3c385068d0d2e1c2834aa27703c489d4309845e0c22159c22d05650f4e1d083d2881f0e8c20744118746104224ac3a50929138e2a184e289cb150c272455d8a7e1572286c5410a1914262a085088a0f1504283450b8a82142a2adc53f0ab5156629f85588abf14fc2af525d8742498a915c37124b9123e1d2848e8b231644915518f8a86463a8d6c385235918fe115863ea29b013c8a6527d8cba1a6a93dc13100ce096a93cc19924ef22543ebc8d50fad0b6612b825d0ba60b6293ad13f04ba173c1f747e78fce079a400c8d51001221e44d88869043235441052738cba1a52938c07d1c3549be10d813091971b1c1d7884b119549b609d8ab88fff473c3ff526b8fa2232a934c5b3076d499e10e81b4a4cb018c03783ee85a71e041698202a4c701bc2ec83d2a4c303d4078802c875f0e5c1d7525f8b06008412d525d870a1bcc0bd834aa4b714dc3cb854ca4b31e5c28f815d247a472c9294f0d9e1a12942508ef49e1b3c3425690d489270e942494ec39f6e12b47615257870e03b48bf525582fa48d2929c20b24a306ec0e750d7894a435a927c1c301d2080a926c78f0a3e48f4925c20d113a073c3f1c8410fc548be10c922ea49306fc39c846d09e5491e10d81ac8aa314dc2a85245a1ba3c54254911ea487196432b8592a4830e140bd8346a47f2254469c8d511a548f629b820d0a3e153291dc35f06c20d5c54652398b9e184291bc063008e029288ec1331085439678e90e50946447255cc3970082057c8fc83ae89271aec2494a9b95722a6a91ac5430df20f2c2745233843a06c2249c155092548c61f783f3084a0f4a917c5370f2e15348408392a45b0e8c3178592a457160c010825c96c708742ae48098c3202b42b982a9114a20cc4044ab986ba0d545b14a9b95720d4c54d522982961252913c01900420292912d21f2441488e00e80a4a443018c12e448f8a82150c247521f8bae174c3c042fd84520bf290ec3a50296124a90dc3a5092548662df80590bd6021490bc8af0f6b223c3da51af8456173c12c516981be193c3c9844b235e1a0c405d1691015485606f82ca85b70e1c16d52138b3617aa865c6190c3a432a908c2d7241f1994330859287570e5c1d5456188c61e742b0442b87e60fbc21583d29bc7378c70d81091d11378e085810d1bc548363b787650e55482e62a8c630a26316a904c7870e91481e0be84e6a40b00f41d8520383d207cc0d743b18b420ec2425c88f109548060f481f3036947fe09e803f094a46448fed18902bd1f4644787d0a3f70e5c0e59197115247e642687d390661f4a727ce4f1cb61284721513f8bb244fa8fbc7750ee21dbc129834f03f20b728fac64f05d2037c16451f38f160e428f8c5370f26112c2a751ef872e16841d651ed90061fb28f5c3a10a8a150c1e951e9843e470a8f3c27d1e79479638d87210f01478e05982a8902b0aac15684108267236c40a412d826607b409650eb81de04aa0dbc1b70b4e168c87541b79ed2167c7b541b3836607ac0db51e182d2133a8efc155092d47763d18844a3b700dc1d651a7874201a407c83d29a630e842a291a71a61476619b913ea3af00b48a283070695475605d840ca3a7112c2228a40a3a320d48e7c8ed1015473675b82671d79472e44987dd91c61f728e4c17d036947168b48862a38703b409851bb9e863e8c1338e20a373189c334425b8456096a8dbc0bb081d44fe115913ea36b18ac207840b004a1cec2c951b38b5a1c7c30851b183be04528d7c64f047a0b2a8bac54501f245d28d4c0bb082110f61d082db087a469e03783d2a3431cec2408508a33703b409650b78a6e08644df854f210320f444cc89b113126fe10c8394916f012c8bb802c915312b409d8160846f167411b48798b8e01741e14859843606d2427c2670f6744dc3d7c0830f571fbc3d1c8dd0f6515be32e8698847316542b790b90b5e3d5c8498223008608e42b790b90b5a42f43fa87af10961fb43d188590b5e424c2d590bb235e3a5c1cb8f57008616542bd85790762470c24c84a1210242c485084950c2e13b41ff80b323751ea630b90a08f4f048c06d456f8ade38e47ab82810f56165442785b3217644dc3f887a9116e1e9c85086170ff2)) (q (ReplayFast.packedGroup 6 0xb29ddd2ef02f60c440d853b996fe2d9c9928af8a76f05c40b98bf2a76b1e3c98dc21326354d4e07b865b26a54ece33380f9087d4ec61ec83d705394e360ba938ca75f0f641eb82a2a75b0e0c9d5c82b106d0b268e882c8a55f086495744f58e7213d29d4c60d0d2d4e9e5268c5d089631829c1d38303a146c610487c90fc246c29d2c1750dd6079c4118332a74703d412882daa293085c8a481168fcb11ec27341058376082408281cd0202041c3f287d7032904163ef87db0fae1eb40828194a743015c122538f8cce4e3a9cfc1f9069d4e76399874aa7370ba43405399a706073a9cbcc5d0a422cb29cac17f068d21964328896a727061c274528d8f124a329c8d26105b5037632380dca71f03e416d538d8dd60cca9c5c1750dd649229c4c1c104054e1e3b287690a1607d48b553718ece1da49b85385a5c207429c1c7e1105d2036415880ca7031f5c3f2537fa5c21d229bec2ab22e14dee0be91faa6f320a43d6838102de0bd41a55377837a13ca9bac1f50a154dce4288572a6df091c16b82d50eee4dba9b8c24705b64dbe0fc834ca6db11ec8c747bb902e1eea94bc0f9252d4dae06787c310994da64288844a6cf17741505365809a49a29b1c047250e00b29b0c1a9008e4d7e94380a4a5174a2c941535d83ea04c29adc7d710720e529acc21f0ac10676106815d033a48f29abd1af227e0fc2955c21925554d56074812ea6a70f2421f5351878a0fa29a7c39303a24d363f0883ca6974c4c1d753498f3a45e29a3c1ed22f14d1644088910aa14d0e0be84e8a68305c40cd52778ece0d320ced27703394cfe1dc8420a67b1f0c45c533b8dea1e0299cc655083d4cde35a8780a66b17ac999c8510fdd4cc641e88990aa14cbe3d087ed23554cb60dd81d0a6571e2c1c9532984124bdc993c5210f12153a992c1bb0e6a0e0a991c78b26430e4c98fc74b263b232441b52b9848e0d340fc917e914b219c45240dd81ba077c95c529da53a1a0298dc55124ee066a98cc85111694c5e2ee931580e608ec14e53138fee21328a4d1490aa14c460fc81aca61f024c06c812ca61b0e443ec819aa61745141a65309814204b2983c4430ab14c16306869aa6070aec09653018c86164a97fc0d901ae00b297ed145068d4bee286850b08f614ca97cc6eb02ea136a97bc735037614843c4820d0a6e224444988290fba23241c18381039e07443a5874922fa02b430c86a3027618e445988030266227c15482fd0dd2194c45052f5813a4bce10d8128a5e3112c17892aaa5df05ec1a552a78c9a4a9a976c2e501be4b9a975c2bd25d3012c06d52e787264acc08a52e581d604c2971c64f05ce4adc4638680a5c31f8c47452df81de04c20dfc1bf0e720e0a27ac1bf09e94b7615982bca5b70a9415e52d983da07e40d752d782f60d3296ac3c70b254b4e031825aa5a30f7c098528da51a153a8d8d1b103a14b3e2e7825aa59b05cc0cd52cb8c9a107a964c1bd0a364b1e39984f4a58b49fc961d18d0c794b061e2843aa57f05740e752bd878a10fc95dc77709d14ae61c182a522e14ade10592b58f2a0e4a959c7c910794ac60769170a55f1e5c1c952ad81da4a62955c79707264aa6840854ea54f038420f52a591821a0a463c83f118d4a8e10f855ca543119494fc21f22f14a7646285508fb31f6441e529b8c9a1a0a462c89911894a6632e9170a52f199c8b852958caa0b2a3e5c1170f961a0a949d15710914a4639984f2a51f07e40da528d8e964a2e4648892a51305cc0cc528780be01841015275801e1fa2927c5ab0c2149260f388a48f971f2c46352318cb610fa912c01b0149232e2d288caa423196c34951ff8dfa47ee1e284e8a3c7038408b51db9e7a16947a751d78f1246d62909282a33b03c416a519188ce1a5a8c0c65d05ad20c6418889ca2fb1d242cf874a887b0e1c21e42d3870e0b4a8b4c3a3246120261138808a2ab0e148eb42d984560b628a0c22b24e934c61c39210953708ac912484f806a213a47ac2ef22d115363c7854c91e70d6c8be48f18a82493a477c539249123b691d8a9a91c7088c8ff43b1872e0ec2470c5431a6123761cb91da91b701048fd48d58c3a478a40ac3a31029233e0f7918091870e648aa48a9807e464211bc223046d226e1d191b4911f0104454488b8b3a4672118c22304610aa611382a888030e6c2004841842a45022a7c5370a9d0ef61cc83bc87870e641e14245844a0912120c2250481090e112824287fb0e6c1fe42ff84520bfa1d6c39707590ea61cb83a888eb0e7423a43bf87320efa1e0c399078111c61ce847088f30e7423c4473873a11ca27ac53909e9107e29e841e907f210441f4831908220c2412c84110491f2e42087ca83cf226c0f347e191361f82433c89b10cd20ce44d888a8f93226c3e447d991361f623fbc8330fed1f0e41987c28f6f20cc3db481b9066206a007c88f001d21c644788708f83223c3e0487b911e21ea460c8c3118121964618864910b235444248c991c62382444c8e3111120ae471882a914323b445047ad91da1eb2440c8ed1101218e4768862905323b4414481d91da207245dc8bb1191223645d888c904f22ec413486f919e21ba42ec8cf10b9204e46788128f7b233c3de486d91ba21b244fc8db113d1e8646d87a090eb236c43a476391ea1d8a475c8ef0ec5229647987629147) (q (ReplayFast.packedGroup 6 0x334c2ba85810db536e66dc8ddaa69716c436d926d8b0e19126edcccd1b0536e66868d1a9b6f15d46c6c57f0c8935c646b819890170ba49cd880b242935be31191b69adb16c436d4d6790921a8c45d86c69acb12b49364d018086340489b4d2980b20212667c291283d0be617c9469199e35e46c48d071b1a16fc6b28cb9050200d469491369acb51a46bc85bf283e0a441308d4b1ae219e438582332666179a680c7ef10a250a2667cccf1a3533de9a5913699eb0e141c3825704b20074a3e42f9870a0e1c17c8cf51a0233dc00e80630612160435882591b1e334c6968261006e35b267bcd01070a0e1c12b825f04c216e467b8d071b1a08cc694c7ef10a217a433c8d4a9a2b01640c9808499ef0e141c3825f0b020c240a4825704c2511468a8d291b7233dc021823709464d2a68ac385070e097c2c08309029216e412b8261288a359468a8ce7094601041d7884510a217a433c8cfc9acb010c17d82369a0351a41c283871aca359c6808d6f008636dc12b8261046e09842df87ef10a217a433c8d449b6f010c0318cb5050235b6a35913699eb36246928ddb1ada010ca2283151b6e33d4251945285f30be46e25477815a033a17cc2f9199e360a8e3d157235536ae42183ac9a1b010c17d9136997b51a41c2838704ae0964a0f8053003615fc65d8cbd081e10544614cfba8d20e141c385b90b7e097c0318cba999f010c8d582fb8fea212c1d642f985f251a46578d0b1a52507c2df826119fa19e42f488ab237a0bec8e38d0c85f736ac8e08cfa85f351a41c28387199e0984140825704b2341c6858d2900a6006c2bf85b9006e0acc67d82f91a1a103c20a88c322ca210c46e42f98c320e5c114838501660eb4421889f0f420bec17c8bea999f333c68d546b8fea212c46e4ccf9b06237401a8cce9b570e1c6d3c62f018a0aca667d4851099333669994691b5616542d785b50b660e1c1c2857504b2098412f80630aee006c1598579003a0c2466680531b8a364c1c382b31a7a346c01a8dd1044e16fc1cc8ccf046e1fb48b2889f1186187430c8415081e369a667c6a31ad133366698ccf197633346578cb3196a18641cc85bf04461a8c44f87ed04654dce9b985eaa2af4ccc2f44daba2ae36ac69953358b3a09fc99a54638c3a0ff26d5c77f0eda07bc662941f00920f941488d55076e37141f180a322f236ac34d94630cfa12f4a35920b1b7d455e699876d070a1dec039948107c251dca448cef22ae1cac6ba819315620d5c568515780e651dca4691571a3552361c2838704ae51cca45c011076d455e6e2948919de3554140859d006651a46c980590b7e455c45882370bd21fd43da82f1010552260399477229a0c5ca31c76d0ef61c8c1c28d7528c6521e568835517f552163fb8236a90700541db548183de01cca3481ff070a0e1c1f891af0c1a04c46d58d55021a51fe50882e7149551f62c08308a8ef07ec0f781af009e51dc1db5157806609843fb82371a3521568ab8854a8f7167499ad335046d51e601a8236a8ef07ec0f78169035d51ce3b683850ef651caa3ac53d01ce079a4ecc35713b151ce1bd86d70e4551c643d87f4a8df003c3fa546d86120c7aa35c77503ee12dc25e8508a8d30e141c394678bb201bc12f546583264fe2a31cd751ba21c2c6e254618c121c8aa2fc623235145ee2d191ab231a45eaa2ec01b01b5516e3f687f50fe2459c3e091bd07fa033c2248638a8b34d340e754578b5e4a12a2ac7f50f82034aa29d34b23550ef62df83bca8a313dc8d4544f816618741ff54478b6a511aa26c7f311761b12a25c6af0db5512616187aca88f12f48985445870a510e0aa86bb061151063118644a87f16bc898543d81924b6aa1dc23128731ef4067543789ee14c2935c15f24d61b1a3fcc5970ff11ef63de87f0a86b16cca11543383960582a18c7ef10a21fc48de859d0cf218e42b485e6a85f16fc02c83c2a85b028c0da5189807e057c8c49136a8571db43bd872aa85316fc90944758d52050c23a5427a3561b1ca12c8bb0fe5508e02483b6a8431abc914541f870a0e1ca0ec06304ad4e6e327939aa69311749a4523188c248c2a0dc7351141506640e8834a82f1e5410a82f125cd505641f8762a82708b411582d6a823122c275540f8f32182c34a53378d724cdaa06c7350e95502e18281570d5e0c7a9bec02d24c24df2a04c03f0461501e8b882db055a092c2c954058ece13a2a01d17903da45aaa00c1f30a194ce60739338a7ff05f40d753fd8ece1ddc34a53fb8dc205cc26d53f9806a09f42d393f7810a1eac89b53f58f361c9a9f9c0e901d600b2048c091010e00b29f8d2b307294fbe0dd873507014fb637d834ea7d71bac0ba8334a7d314840e853e782e61b8426c482d904220b29f2c7f70fd5397683d8e5d04f23e4a9f1c27d1e954e0e0dd938326494f869f093e31eb609e481553e3850e0a0479d53e19c3638f413d8dfca7bf20c494148258aa24f5c412889ca7bb4514016830106954f6e8a384e8916f02e411688b6a7b31b8c1ad870ea7970d6c9e553d786b605c43718334a6ef1ccc9bb53d5830e080a94dc5e325354f4e39a864d11414f460c384eaa79f084c0cd53cd8dc21c429e5c17127694f2628e8b2ea78f054c0a78202a78b120c29753c396d62e8c9928b00a78311ec27153bf95a6148454153bd82ca) (ReplayFast.packedGroup 6 0xf464283af109a1f0c3fb8dd50d961c2c6bb8d9b1a3e09a411b4d9b9b4202bc01e85430a8a34dc92e83ef03520a4491b80fd019d363e2a185451a6e49746cb4c85894e3752365cdd5007a166c29f8541094e0ebc42488bb1b1e13146428c890a261b2a6c7c4a70b36150c2a0814b092e1a7c3634d7f809e49a23b9cd8f19e645346e18d7f0ee6366c6d194a1a97636ca6d1c49b2941366ea5d87730a7e15046c084ef2942314c28e8c589aff52ec6cd8da31afe126c29f8541187e31042898c469b1f363c679519f8b3a467aa75c4ef1b1953a642885e49b1f12ec26184991b92363c6848d231a3234442cd803d075e340e277884310ea363418a8d029b1f372424c84c31b0e00ec2ce83af0b3a363aa73c5410a8a4752a72c8d31145538e3e68160a9c301742e383c0a47f48fc38a54df8c2e13bc1fc54dd896e52eaa6dc53f0a8214a2a6cc53f0a82130429454d78b664a12a6ac4b92971363e9898d8ea9a715042a280c50c5e104a269c53f0a8214ba20cc4d509a6106c20c9248a9a315042a2840d0816004c2bb83b681cb111456740e381c603943d054cf91a61c52a63c2f1298d533698e8746a9970d2c1a68303137f093c2c942c98f2e26fc07386550591532609e86a124e9531e3ca864d042a1124a62d2a50729530e3c9844b23e223164628682a9831e541c752a5a54a20eaa5fd31d0e9152f645d88aca973150c2a094b8a9771abc24754b9829612428efc3a523bd52de2a08545296b188c20553218f161ccc99046a78d4e1cd417f54b384560a6aa58c459087d52be29b851d0d86153491f8710a95b1e6439554ab86da0d32a54c3a926d34da42f454a780ba090aa52c5cf290133b60578ceca8b715b423b47cf815e185ca2d47bf8f9e1efaa51c7770d255286235850f0a0a527e2778c3ea93b188c207549b844622a2a4cc57f04b5525e3178410a92b165c66b9493a66644daa48c2871e9d523e05780ce82830e740a080ab0f4151e61409478a91b185c33b863887fb02bc30b83fca91316fc02c83c0a90b11dc42a88c2a9030cdc12e53a18b824e82a3ec5bf0bd5514e18582a2a86f088c43e87f7115147f68fe927ea7a31bf49e8534f87a601941f94de5807600d46f24ddb89ee48a267dcd1b1b06376c67d52138f220e4440d87109bb716a4021849928a533ee67d8d829a4b169c351913705fa1fee09987ec848334943f691370ace158c17e87fb048134968a581331a4933ee68d8cfb19bd358e99587ad106933ee6bc8cfb095233ba67dcd7919de36fc2568ddb0b52010c6b191370fda200c03f82251aaa0b0446a8cfb286e36726b1c07f04c609946b183191a8d4576105934e9bb70ad469e4d798b5235e26c6c1431b1936e62d48d8f808646aa6c6c6a908ed36261608d549afb1e443888d4b872a206e41f88d88fd70bfc40d87ea9a671e441ca4d2d89de11da692c2410ad60bf2685c7a10f99341e8a582429a03005401180da99f7128c6d74cf786ae0d8454f4cf58e161b1a676c4ef07fd339e1198cdda31a18e266bc5bf199b19dc2f44cbb8cfa17a265cc41707f932ce2df85e8995f165c2df86770bd24c6431c480ba2ba0ff217cc6af243501fe6998385070e333417c91af052a01fc4058d831966010c01b8cae996732cc18e8d2c996716a41c28387235e098489b87f510961ed41c283870b9e097c02991af04c232cc0428385070e46bc14a8cc499670e140c583870b9e097c00e8011075e12640b6480b9016360c1c28387235e0a542e7825f00a6098468d8cef1966064c6624cb3808616a465c407f90160e141c385cf04be006c0298011235e098414a9469196601fc2d28cbb1a1632bc6738037032612b46948cd3a3ba0eba65dccbb198a064c6774cbb8b4a010c65cd1370fea1ed40428cc480ff341c65c8d4b19da169c01a8193226e1fd43da807f01fa041c06d8cdc9967360c2d28385070e173c12f801d0036014c00891af04c20a4c14a8cb31976036c07e8cc5197b00dc65e4cbb8b4a32ec67e8caf19ae00dc0838cbd875e47740414cbb8b4a32de0218cf6996712640fd81ef036a05b2405c385070e46bc1498d748bcf215c3f442f9999a0be42f3859d0b36341a2f3cd890b52349217ccdc51a66333468d82f90eda1dec659870119a61c942d88cb7101632dc1c28387008644dc68087ef10a2179c0398cbd0b720a8c12c45e7a8d20e141c38cfb1976179c031866b1b1a097a65bc26104fe0a04a0f8cb699a734cc3808385070e333c1ba82590b72334c65e8281198932f60218cbc99a70e1c699838506ea09642ba8ccf199a32e4140880a997b44dc3f78851242532ce6998ccd1a36334c6ed8043196644dc3fa884b11ba0be468d8043196644dc3f78851070a0e1c67d8cc500c6097c2ba857f0bd232d633586449967010c1cb8223070a0e1c130828104ae0964a0f8cf519f6006c2bf8cb505661a8c65991ab0fda459444f861d197934ee42885e699a734cc6668d1b05f2334c24c8d3b1af3010ca294d3b999a34cc6c785b110160984140941f1971202e6999469199a35e42df82230c660e141c382330fda1fd43f7880322ca1ed442885eb0bd219ac3c686450afe188c312825f1afa34ec029806311aa0f0465c864f082e00d4405808299a734cc68d8cd31b7151ae458939b8fee08ca669c385070e09841408259283e)))) (q (q (ReplayFast.packedGroup 6 0x34606a800301a14eee01b808323bb477446e53a581da0b529d0c2d10cd14e4e0f481f502514676334919d081d4e2621391b6a6fb15a43fc53698b8217a445388af2296212c8b183aca6a74da41d653458d82227a995c13b02b510f68d3843c99cf168c67351fd807647f2993d41326f94bc69079406a5cf085497351558b1a455269bc6f51a6d33d62cc8cf49987085466152ed80765252666c59719994b8e3c294aea46309eca185205841a4fa28f6c3692775462e3ca92e2a25f08549764a9ba83e2a6a679c5c919e542de01f913699af165c66b4f1b8b2e52326f2c21725e1153629b854c9b2316a46c84ced830633b26ebc275274137560bd94aa9b9f196ca584dbd808637926dac6f5282136ce105932a9b5b08349934dab843a47226d1c3972409235611388d49b431e5c89744bb897650826cdc0ef2461365e22c93529b23010c1d64d8f83d207d40974d878b3623726b5d3e104ee0a147034d5996e2111c5bc4d4d8c320aa26a0c4f7082134de2c7858d228e00b41e684e89a5f1bf49c94d2d8b92172c3c04d238dc60cca68fc0b9016a45c268ac7770ee21af49214cf38c3e16ac2c9406980d2080a676c24d0699338e141828927c5108e07386550845336e6648cd599aa04240868e8e99ab379c0858e229993417472481071d45330e172838d23a248525fac4a7095a3c6a43dc36b06ea096242fc5c1048515162a280ef0405213e10881988fd3082c10a821113a51ede29b853b19311de628f8f128e5b197c2c947098ee245aa339c797216d186e07084490c9a10822b8c5412711159e36b872888e71934a61441b86ee06c2100c20d03a107f61ab835515d907c63c793cc8393496c176889d107e4a020c8c417186d056e35182fc81631e3c109934527cd003e6c783990a8215142ee815b29ba003c6718db3039200e43848dc3039602c40c88da129a610346a080a7044e034c5938b2107761ee20c8c4ef164d02c62a18b24801f056c02685b5076e003c2ce8d1e801f056c6c794e71b4253746d9800f07321de405886a50c361fa41118d1e8163056c2618cf31b1e511c6e194e71b4253746d984ef016236b41f18cc90066016400788af0fea04f424c86bf0ef214d40c884771ab221f443b82870f6e205c2f585e91a2a0f0c370878d0e2219cca724191a9ba36cc2b384c319e6511c6e194e71b4213bc0588dad07c633246ac8033050e44dc68f40b18a8215140c8400f82b653746d984c319e604f424c94471b86539c6d084ef1a6e363c2a0854510f6217c10094eb08e615b42b880b11b9e003c6d68191882e30ca007d4e71b420e641f18cc900b200cc00780b305723502058cd6b29ce368427781fd03e214d42a094df07fe105c20d80b11b5a0f8c0d78cc9159606440c993a51aee0cdc5fa4201827a34b20adcd8f07321de42ee8d870b36056c0e48cf319b635341008ce31a3e373c6d98d6b0446010c354872d113e36aa396c6130c2e213c6d0420182b60c54679415b9b0e056c2cd8041075e211442882010ef217a468f827b1ab108063968d8f1a6e0ee42ee83e91ab219ac031877d040214fc2a286791b9e16c432284690afe1894050917104b51cb66c783b90e5931b60e588d1807e462c89b488191022342454cc6d190e111c52f481189de516c676448f844622a48f688d482b7056c2478d87095a3752247c48f09325282247c15b0946361a0adc15b093215e424785b529b636420adc4991b1e056c02483e324d244c4a688d1f0b3a36846718dad1a5e373a0adc4991b1e150c2a08d232262056ca41849082b7056c66184a50e1233520adc1591bba1264a688d1f00b20e642ce828102b634a43d187ef1021056e140859d0446056c89b87ed0f4236840578ce29b2336446eb84a51b693646255849f1b79352642b87f49a47126469194bb1b8612ac6ea4d239b86127c6d94d19808a02e43d34d1182760bf2684d425226d340e148922099b733cc0e48dc90a8235346a48d1919b6517c8a694d91a223424691859b0936340c1d44d618936527a6a4cd4919e645346c34d499a9237242ce8d0c9a9b12eca5c4d4999e6372413d827f0636352265dc59d04f632ea427c5410a8a02ec20947e38fc61d8a3bcc5c10b7e363a3b5c057109d07260e494b70392534c365c0c9057907266e481c919e6347c2ce803b0d96222ca6d87f510961de425f84c10ed51b2e0e48cf31a3e364401d8dc90b3a088c6a68d6124fe185c3bc94db093212fc26086ca9b2300ec6e4859d1b2221343fb919e9b23535c3bc94d90ed5222e01d888a9b03050c17f4d7b882e5382365c39b0fda1fd442583af1b02364436586a1113d34bea4684171166459c1fe48a58b82015c13a82428ef312d4a5c477384321e5c1ca908124b51dae6c38dd51b6612841d747098a7e150425e8528846f229421041c999e61dcc6e182371b420724a6a876b0ef21c8c2a08db309de315a0e4cdc30ee608dc6d094d51b9215046978dd50e1236cc2778d7b0392365c6d185509b2f15042a28c33082e366c6cb4da3913a20fc2a081c906a20e420e4c1c9164d366e064820103e215041ec83d5199236b40958109148d35ee29f854118a534be6ea870b1aed32163ea819a877711bc1dd87a089b71f5444084da8d97150c2a285c10b7e34bc92e8d7a846f361c3bc87730ed61c8c6e18dc90b36) (q (ReplayFast.packedGroup 6 0x5792af6c22d0579027604e960501b2035ca8b83732b4e57b442c86690b16450ab02c21b25ea07e41b981b4ac0718a415e442b885617441f7409d86e6027442c81f902f249bcaf78689054158062e485d3053957fe58982e7168157f62bb8668994b1e2c65253bb8b424eeaafdc7710eee163435e84850059569e2c195a6abdf1dfc3b8877d0ed257baafcc737194157de313840eabeb32841738be0abe71dfc3be95f1816e02d41014d599ab22802af7d21f04bd06b68a181ad005957b62e485d3054157ae93781f910b157a623393a8a6bb07a49ae55e7874a0e7c26255e5aaf2132aa95c02302d94c5e1b083911072234c3eb8367175a05c4a0c952b262e066aad8c1eb2b61578e1b09500abc344f4a06480d84760bd440655df82de0d3a406c2cd101a0df2402c0ef01422012aeec1eb0695576ea0d8890aa731484a9c9204a5c72f7c5f38bd725c62eb2aecc53d2835493610681bb2a3e20c41be523d83d607a43b887770d7a0c6c0ab41dda47a07740ae924ca47f551c370923ea69f4d3c1f455d7860656d2aeac7690eee5182ae9c867107956ae05195aa813b02740bd836d10b106b60b181acaba308ac14c55cf86d249e2ae6c4870d79572e10b84470aa1572613c8e10ab8f082c8f9881b2b25571630695c388c61a5aae0c5810b0e19a2adfc1eb0ac154060ae82110a4647cc41c883d0fae1f84a8055bd88fa56ee0f584e6ab730d9cab355b7a83620d2adac34b0692060c12d55b383f204c2ad8c1f9025d56be17a9588ab5b11f427352e18a464b82ad5c3732b0556a61ba86d727e9569e2c48668ab4b149c2ae55a3845608bc1a45501aa020662ad0d41b0e6a237c3a4559f8b921842acec5232b374fbc0dd9398ab3300d43d79478ab2f0f14ab1472d8cc61cb2acac7690eee183c39155938f0a1b0c38855919e2e19e478a558f8cf2437a864ce9d236e4322ac6c465014247a2ac5c3672b1505d646981750d7e4f32ac5c2472b0156263b8877708fa1b4435e558789021412ac2c04b02d9560e0b481b2ab030c0c1a4557fa4ba0fc2abec3a50742138a353c6a70d9155ee0c3834f231e55e611783a50d76164a95dc1eb257555de307872aaaeb0da4977556786060d2a0bac6eb02ea1dc43bb88851042559aab9c17b06e2216293cc30325dd48f6109815d24f248f2ab8d0b904f63d5aab7c7690eee1b3c1b58726aadb5254421556b8b4644daab4c3d307dd5356116822b27493f36a6a827b1f99559e26c938d08d6553617a86bc9f9b098c7e64717aa9a449a389c7170ea61c4aab2c6e10e29558e23e84e2aac3164c23e918e9ad735ac14193e0aabf08742b0555d8022097aaadc373054554de233809f0259152ea9b854aaa5313a4a9484e2aab314340f984eaa5c31d2497081ceaaaf05cc986437f8e6a0dfaaaac5b10e454a2e945940ca8bf0d84a2f555384f6098c70a55518e164432aa7c2791f1549ee969927aaa9b09ec7c7554b850e09b413c8f2e83a705740e954b986ea52e26b8cd710e2155265e584471785551e3c78550aa8b061c1a755438b82455c6dc4d598a8e3562a8bc09f2a2d55060ba84d8aa7f06ec0f3553da62a4f2a925d24b0a9d54ee123829aaa73472c9415537a3960802a9ac7fd294d54ce3e38110aa6307a4284552f86c20d546095151a2a2066aa96c521290554ae1ab80d4aa53060424a5527848e54961b3829a9a4705c469147a58f461e92a91c50b0a0a070490d52a98f2e4aa46d055218b625082412c2131049547e3c98550a8b7516c659551d8dc60d6c38a551b87661b642db55199caa19e472b551781de116c9375515878a19a29c0d38103314c6e3cb931aaa27054410155118e822282a87c76b1f9d5426a849136aa1b00d4a3c80590f5d542ea498cb2a2b7066c46b87109a0f061c1a648b99a0e1fb2459c6190c7222cc45c88030fee456c89b5509a92a1fb2a53c5c7294d541e0f59178a8ef082c8f9539d911220da9c2c03b03ae51da3dec03b01a2075e3de913683ab06f49c2939c83a7074c0eb81d4aa0b110c8bc550383764932a80c1dd039d53fe2568d78a34f49748d382d4a9fb139c92e54fb850a09ac79754f98f224c32860c7690eee53e2856d0c1215a19e485554f98daa1c92a7bc06b04b953d654c835516c153ce037825aa9e337dc1378e06a97701aca5d54ef9c0609b479554ed80ae4eea452c5c1114a457e8af85e8a8331e441089418a9cf0844a6d54e5a906321aa70d48315d5537e0b9817118154b8e10986e325c5434e33c90d2a9bb443433c910e9e433be45fa8f20a9b70e44a67d4cf107153663b487770e5553567c5826f1e5501860318061069d534e18c872290f31e3c109855090af499412e480588b604c2121c80504851ff63fe885710f152ee19e825c9eff3dfc33d94ba9eff3e4c33e8f7ea9a320849f554c3843a45e2a5dc6791ef950669eb9419072152e63b487770daa181439254b7908645941e154b188ca47a2a57c0331bfd4c36108930ca9573e2c33c8f8ca8bf0844a2f54a188ae45e2a08c2192821527e10c844328bd4676213869d23391cde10c945e87ff1cdc1ff549590062352a46c1f90251520e92d90811b41517e3cb93311b41516e90b8082a863199c23454258e1644a2a10c7690eee1c8aa08d23f0aa1501e123834ca7d3091c6ea53e38f82523a06ac6e30e29) (ReplayFast.packedGroup 6 0x1e3c2a888970f8e54cc03995b6aa67085c088953301c2037c552454b904a5894b1e96390a9557ce10c85508a975894b15809d28ba151c110821901925844039804501b657cc0b7963b06c2274c9df854b13b558f622182bb0d2d58ee9da89dcab6f5894adb4825904a58e6b129634aa671e3c2a893b5112e078ca994825ac56589404e88252a7a52ccafc89230a8e1dfc3be8777054658dc039804519da02dc05a96070442080c0b78361276958de151829b00c657ba412c3672a7a0274b12962b2bf22eb4b038824975b0bc45d6553d813a51fa412c78f2a7a2092b1ac0a32ab558ce2238c38ac630b94589562bac5658be1728bceac5b0b945f4562b813a293291fc78f247d58a61e28d2eac4f055424a470d91a622843a0870cac4b02743069623a8fe58061789600ac431b8c1ab83ccac3f541cab3560d858254d2516d60d14592a7e1728a9e93b3587c1b089d8ac3f279c1aa8a2eac3708546145617ab4e520c538492f85ca24bab0ac2e712412eb61728bacac1b0b9c5065607889658061728bccabeb287c1738a7697b70b042474a6797b6299c50b5133a26657d25edc2e517b544ce178913297b70bc45ed55f5abea29ba533c2e714cd2a9e1728aa697c30b945f055ff85ca2aaa899c2e517bd2f96aff913305ca2f92affd13314e957e6afc82f105ce275aafcc9e505ca2aa2afac2e71431565e3bb95970e59576e00b802501b556de04e95b69d0b3a141608e86ab833924b0a90a6a5c7433488792e31ef156deb08945d802251726c0c6a31b01569e5388a790a4227daaacc7710eee5562accc0d72b6155fe30086430d2d543e30b8ce694ff0d5c53f454b8376152aa7ec357155d539e75d803b1cd9538601d956a813b028404e528b8a424a2aa6dc5b10c894e5e3ca8390a62f0d2c148834ea47b0304b0d520ba6f220d24e7c043007e3bd24c2c9cf05ce2612614c7910721027604e877f0ee21df43bb8c290c864654343812d261e56cc06b829d241608ac3bb957d09ce490c2458d36a4170a7432d957ea3734e5c6324c2998524c0c04e508b829605b2614c09d0c3e116cb008668981f54b4578433182e20cc2573c5d107a5264e1738bce839b0734286480581de10ea1e6c79129b5073628584830a6501c60758070813b073404e83cd00de58421e6c29d013b07341d087770c0e0f6c09695b3013a08ac149806f2bde4bfc1a583cd02aa53f21e6c5d10742197c1e48306813b03f40e683db05320d4457383d7181e19ec09695b3261e181c2ee85d107421da495095e9013a1ddc402866918c2162c3148791247a538427383cd04224bfc98b847f091214ccadb480586ce0d4406b85d107421da495082610ee21ddc32f8805078a0f2410283190616264c2c992ff0d7a57ec24685332416585c89185a521b5264e4c989ce981f3e3486f85a92a1d07363b4877f0efa1dc40e6829d243e57a41f8845b2bfa0fbc1cf95c10456164c31491b905460d4411d84432542027407e82612c220d9c18b830b181e014c84547b3806a1eca0e6c1cd07d60e7c09680d7261e57a404e80fd04c21ddc6148351053208ac67695ef00a6539cacc867b1cae1ebc7c655999c921ebc7bc54e7aa5e5834696c357156d30a63b48777039a56cc274877f0efa1dc469692a12bd2027407e8ae7185246e491e90a12176427433d8190a47b17741b382930632566433d8c6129c2302c3c894e6985303f40e68ae7025a181c98783eb076e0e7cad987770cbe03bc21d91a9185248f411582932bde559c396523d900a57a407e8299247a0c64acc867b136556667c691290b4e543a91ec72d25fe1204182923c98530984029807105263d5c71c87af806a1ebc1184ae79c92443c7bc90a70b461dac1498fc6839b1da43bf877d0ee234b4af4845b0cd218a42c595a707c2110c950809d04c2191c3bb82bd0192036406b811d024a4f6c6148351053233b4b0782030372073457381932c0e58349df82190a96576c5434ae79c06395c9718e40839b2b9c0e695f506c2581a0e6c2192a3e224c3ee81cd2bfe517caed4c298ed21dfc3be87711a5a57a422d86690c520af4092811d0b16569c1f0844304c256641498319185156667ab90bb21264b8e2d18d0c98530274af4876925420af406c80d718521dfc3be829900e20d9c18b92ff278e15c4265852f2b325384afc92e32b6f482cb0e4c298eee4f6c32391452b3257e46058737192e2cfc6518c290a76082c3c595b723e5583e03595eeab331cdcb0f4fbf8106016402b8fbeab2311fc27354dda9ba19f433d9124aa1f395ca878f8ca1175464a5595992b2200d4111823121161fb2accd5192b3252aa605c6e10dc6302a607d5f929c21cdca0c8c0ea9c3581c9df94e0a117440c805908b073602cc09d87a095cf0e24573952f2c19576e1ab960e99db33b49ee4ae787160d84b038ae715e22afc29b85510dc2576ab0fc2e7179540367e782c12019587680482c11f95586e31482b2ac33031c01656179f12343486d561583263c22a46c1eb29195836b068aeeabfb15d4afe5613803e006c008824d228a01c2b08c29d05460d9caf7560f85ce2a7ab06c2e71555582e1738bbeac132b3c1738aa2ac0f2bac1738aa6ac0b33b48aa53dbaafa4f6a4c9c791072220e446980d50e2a1b844c94307845e164c18392feab6707acad955e58d62))) (q (ReplayFast.packedGroup 6 0x48f46d382a52bda05d41668105013a1dc432382e5042a0bc43c582010cb60cb43a38b0f17762f4c99287350a7a20a4415883511be23ac61487050e92143c28d963e8e8f196c01386470e8e0854aa4880d0a422c2a406c7350a6e1e2c40647478cb61e2c10a83730eee2c245da8521088e153c44e883f1b420d5c5d3927924861804b1a432d94e2260cb18420185e20b94899897f12fa2c445de92f7264a06ec2908dad105e042c3f08200859b0b945e841758a9604141b982bd054a54f432d832d013a1d1c32d864702ea0b344838a490a4227c2483ca490e6a1e2c29b8219101b153c4488893113a506c464883f0e921c146d042cd8c8e1ddc4f78a39146a283c6d680e7112222748e7883f059a368411d83571baa28823a3c78b14e227dcad38a3d04324f7c992432d820a0274323877713f2274c5398a1f14b228fc10681bb0a6e039c19688351b420d5c5188dd5101a4bba196c6470eee473c41487ad059a0df411d832d1baa28c20bac4432751041648381751256041432d86590cae191c3bb890d2c8a57fc3c289190a7a03844c482090c1a5714319892f12221cd40dd892d06ce568c9bc859311be24a4ab387470e0a05bc924492dac8a1e14323892c93130b9453e492dac6e0d44494941b0dc62a7a494c8352c3524661728aa492230b94550490782ea02744ee417582ea241c1728b0a920f02740ba89f0901f3a540838e3682eb203cb15892b020a152c488820706c20b94af191f3107220d441b88c912f225d44148785121a1da42318175264a0a9415e86332c0250320bac6590cae164c46988850eee2edc4838bb9279a05d41818ba692232434103865b0cb2195c3bb836105ca26244c58bd50b2614f40708c29107a2f040dd81e702de05c4adc89d6921b118cabf4907ab7a1582407c09d020a58ac40784432afe2444103892b0cb2195c2a587690eee0d848f98835123214f44f18907121a164c49483672c3d24a6103836123e620d441495e30f0a02743238929125a2882494c20717592466103836123e620d4414883911a622143c2865b1426245c48c8a352c924fbc51282f506ce46b49e68a529223041440784432afe58ac10386590cae027449389290b260d843c88c2910722214469891106ce0c0c8d693cd14d124465d68a30901f58ac4958105013a276c4ef846306c20414abf809d020a09842a5820713c614f43c286590cae19ac323877723e620e441e8835110a234c4338829083e24344838593101e24441b383032ace46b49e6816f2a7e28da488c8292bc61e14103864712225924496d41b27de289c37082f52b1228a2488cbad1441203e1798a0f101e52549924907845657b4483890f0d0a5924a92890a921b081c484891103761cd4b24892d1219278e29e8785040e191c0738909120e283c1b095e323e6490c39a8a15106a228441486e127de56bc50b49df840e196c3bb8a1306c247cc41a882908c628d40dd87352c924c9451282c306ce35cc9bc49db840e196c3bb89271252287c52c836101ce14f46148835147e118c0dd957f0f5a490c0b781712b7228c24e9d62d14f1261e02e82449257274c4958aa713a624ac4ed81050cb6261c3bb820f17c20d841728b0f17762f4c0dd87350a7a47cc41e883503ce05c45d5892d86ce4de2495c105130e274c32d866b0f1e08644ef964505ca29f4495892d15422a9429092f7088e153a4efc987020a274c32d836105ca278ca9689df1619278e5ea89df888e517a4edc2e517c5275e1728bb093a7261c082865b013a191c3bb89d313c6286453989f3147229543f48361145606ec39a853d01ce47cc1b3920a93a7261c082865b013a1ddc3c78219177e274c4eb89db13d2277c07387350376148429b92bf2a592efe52783612a5a27c252bcda70579261e082865b0cd602745388a572c6258b44c1c9832c6636b24c1c2e5130e260c97b8bbe94af027453881050cb61ddc50e8a5701ce28f453c873513ee06ec3cb95a7043214dcb0b92bfa5060d444ec93791121041604e95f92bea591c04e8be50a960bc40829624a36b148c95f46d98f0a46d2082c367041e248c3bb836105ca2c445de95e317ae47cc41a882927de1b6417a8159235a0d2c533816f0a760412afac09d2bf2591cafa809d04222f943c883672c9627d450d8a3b06c247cc9d581bb0e6a191c3bb93ef264a0bd416191ad0696299c0b7853b0dc24922b25c09d2c751b663bb83672b464fbc99282f5054a0d2418f82bd049e1b64368861f0b25592640e882927ae0b0499255e1abc24c92b23c09d262b57e41088be5145a2eb6371835b079a17740b8835b262928b65d68a2cac8b0b945564a2b8f2229545398a2b1472084429e86e3283620d461453cda7ce4f3423586bf1a292f8607080df17a529c65f08a70ac87011406d563f8a162f72b1ec4630ab1580628785588a9758f4b00854b2c7e59061728bcaac7b58f4b00963f85765712b1ec54b013a2922b00d6012a7958ee1738a10a62b506498a94f8ac230bc4b08562585ca2f9ab08c2e517ad56de8539551aaa24442aa3ca5f05ce2852a99c61f0c89152eb1c854a904b085caa3454bac4a209432d854b2c2256dc10b962b0f1e03242a888970f8e54cc03982a2aa67085c088953301c2037c1b08aa4ac23111c1728bc2ab6f0dcc064962b104a196c2a58351042e) (q (ReplayFast.packedGroup 6 0x1bc4391565f878a47ec0fc843eacbb1824a56565ba7e2045ab2cc2f11469595e22e865b0f3a1a6a3ecc07d05d64f3c3ec9280acab05cc3708791072a20e43eb888511a6213c9f384a50e21594e1e283f0aca31f6451a564f96ce0bb4610564b8f26592ab26c75f0d05592e10b844b0aa159261b09280ac8f03bc6cd846125a1591637884e8ac6f123428656118f3655fe22b855896a358dc5a882e5140d551eb089546aaa7554cabf827f04e63c8ab1fc623082558e62ea8780ac6f0bc417389faac671e6c2ae5631a82600b4930806305b558be50482f117413ece13182771f6558b610a8fa0ac5708541c95627a7e20452959c58d0b1e502c0164111842a044495983909dc73b8c81d9079095a3b72b12c449282d554e81595531e7541ae835903d09463b7aa67d4cf0729587e81d906909463b72b0dc7710eca1a52b0bc7650ede1c8a507c219141d37263b887650d31003e0078dc8ac1f0874b00c79b22f157fe30587990d3557f62d5857f0c42479430855f58446099c02b946fa8de08c2a2dc0590cf2165c143945aab9f1e541788a0b281a27faadec787281956e657a82e7160156be2d98644a6270e849894bdf85a24f324c0cbdf130156b61738b529fa318a47e84e278b52389a54fc633153d562e37a95acaacf1bdcab355898dee562a691c35b1a45558e37a9562aa3f1e6c95054f38dee573a683c6fd1a0d4e262ec94f29b6b189c9c4498b830236d220cc53d08310eee1cc83ba8fd708a43f5442b931610aa8fed1fd06a60d7c5fd48c5918a547aabfcfa904ca3d2aaa9c2691f392b861ae835f15c154f617682e716914c4e2e885929cf340b480e8e891e76168473c931324fd38f671e835f2a7939e61d68d91007a39e2a9fd1bf075154f61ae8ad0aa2b3cbc50954f189f60712a65c80110715286313840aa92b068c10154659ef23f1c7519005221a16741349384a8c73d1c83882691f4950ee7a38fdb20ea3b6c2479050a7bf0b7c5e653cd80c638329d0c7710eee13ac99cc1f30a1142d685a8b7a9dc74ce477184a71da94ce625584a920812f5e16f82ed17ad4cc6343812c95db0d7c57652bf8416285a875c21f08be43aa952c465025930461a9835f18214a7607681289e1f42e41378fb08ba7174c12c4bdf85be0bb45ef4bd39e1e2f4a93cca9905ce2a2a5a2cb4505ce2d8250bca17146948f60b580509fa3174c9d04ec39d863f42905ca9106aa2d628fecb7d06ae2d628edce2905023d328d4c13b23f942d65bc844516e14246a4688589f5f086ca4681ae9f43285c95a4b5f96be0d5c5ce4ddf9bbe381250bc8c7142d3d6e05994629bff169c3b54dfb894e126c7284ddf9c1637fc6ef8ded11b637ea797c77f0efa4f1c90d4f2980ba49d2792cc43188211146174f0faa96554ca784ef796960b9c5c54ee984f21eba71eca9106c22df2716cee51dde12847744e15843606ba703c8ed204d2ae609e84a3157137f66dc93131b211eae01a80810f5646aa6fbc5a720fd37c67168df11c0e37dc1398dfc9be337c413f82651c2937c66f88e3c9c5b38b4144827104fa3cba716ce2d1e4a09d47ad4e2d8502099c7d94e278b42166c7c94e0f8b3a168c2d490e69c1b174c12d4df184d238326eac26928f535ce8ed85a70b5241026b0cd61095a128c85a4d61a13212948484d258d421a8c7164c17a07241d42568eda97db389c13f8df897c71a843644be19c463e941338f4697ab0c6c0d74bd39c462f0683882751f492eee1858bba93032e6c1738b4e92db25b417682df130125b64b682e712a12efe2ce876a97770d3c1bd4bb99c463d1c1409070976f38e47ab82671f612eae5db8bb9175638025dcc27104fa3ca25dbcfaf1eaa099c71b4bb586f60c2caa24bb18cbe46a44024bab84ca383a5d3cfb1217209d471c4ab386ae2aca587c5a30b2e3e2a586c5a30f652c2675d81931ead2b0602c80571f412ad635d9626954f02b4a1d4aa5807e37c254fc5a1036d2a161039620832341cc824907120ba414433b819094ff388c82490751e8e409c76d805928c929f61b08acc918b1e4c4624a718f2a4a9495b486590ca4ce2534c515187d24be0dd915c922324444974491a78e124252ac21106c21b841e64a538b461daa488c36114fd07f60fe891106c22ad251fcf0f09423bda51cce8f20e23d1c7ed8a378b3a4e1251ac795072928ae81c8f47145316a46864a2586ae0d845584a218276349250bc7950d01284e837903920a235848334a0fa6624a024fcd02720e21c2c83a49f3829205b24f7c79325391de60ae877893c700eca3d49df84321e5c2a89081255d276e46392b493af422c35e49d386ce568ca6549bf86ce568c0c38d072ace26fa095c1eb03f204aa26bc6e109ad262e1d0839f07dd26261d0839f07d5260e15580d7057925fe10c821104162a124bec155099524be58c8355151124b612383671257028414c492985a20a62418cdad10624c9248cc7e50a5d24460fe8c10921b2b041aa8bec839b07040e6490795e6237e1aa8c16820b58e4082480dabfa54ca3a3c21d29411c1624085328a971744a8a4427ac5e2932196c1f303f2031c8a142cd8c4e109c20542018efe1df431482b3247a02f4101417585e2589204ec1050a961dfc3be8373057a18a4159923d017a027410e820302f6583c0518298813b152c15e86290566) (ReplayFast.packedGroup 6 0xefe02c847110aa0efa435c0c3082114163b081db03ca1d5c8c2444f802e00a40b64401802654aa1fdc5cb0dea164a1d4cc3b0d8630e2001c003075219dc29e8537089a21ac8b28cca877b013466043b18ad61b1a1d4c003075236141d883d9198d0ec600188731a390ea633b94851a39000e0018dcd07620ea49b28ce08753374c1de84b109320ea46d8847107b221f41fd8cc6877b141402483d919c236541de885310de217415c8d3f0802367c05d844f2d3526b607b802c911b14f429d853718ea31c443bc79b0ab114161cf85dd046a374c2218cc707e2141425c8cd88a0b12644468db08763000c6e683b1073e08d46e98049076e0f6424c850510ee370425883a99b2a0ea46d84877846a14f429c853b0a6e110c28784c910ee26b46198c4918a6565ca31855a90ef14f429d8537090211ec4d48c4b1862156c39694628a0b08d402483b70932374c22192850a090ec60018dcd046a374c22183b1250a35fc24c850589725a3c282887708e236c2282c6210c4614121d8c0031b9a32c42ee8dd319f232fc24c8cc71b8234742589479076236c265fc5dd000637346588cf90192374c3ae853d03b614ec29b8cbf189630c48758a4502164c8c6284cbf8a7a14dc1e28c35185e30ec3618cbf187133e61cf82351ba614f429d84430a1e33646758c3d2ca630ba675c4ab19e1336629e85390a7614dc2648cd91352312c6188c490ab20f1c240938719d3188c2c94cd98a7a14e41e2847b186532c62ee844307e12236238887d07f75a1468e43b1a8e211c21d4c3bd10aa11c2001cd851b9a374c0018d9f0c460ec4021803d0b3214f429b8cff19b219f4226886d108a0ea444684a128a2345a1d8cdd30b3214f429b83ad108a21b4227844c8007166429e853707620ae400183ad108621148b3886d0802113433e8d38800714f429c85370006010c1fd8cff10b619f4436844c87631664670803d076246941d644018a7a14e4059861d080131e629e85390a7614dc64783c518f121ce33b853d0a6e1134b4288728a4b21b442d4235846a14946584ce58f321a4a668c7992cc132fe3cd96608a4b165465f85251aad332e1de8d948a4b19dc68e827b0a4a14f429b844c998302ec06d4cbf8b663732658c2350b5e371a292d689046508d611a8d8487f314f429c85370cfa1134435887122ce22bc1fc8569197508d62928234995b14f429b8677089922366c883a9094e3482292cd1d290a113e33e8d56876314f429c9692846b374c2bc82351b8e16ac4468843109a14948b387f7089e3344658969500860ec465f8cc109ee32aca4d8cac889f2114436884322ce15dc2ca853d0a6e00dc9498ce52d2a113c0848ccb19b2345ca288d0e999721343fb8db8911b165446e8cd11962010c8f74525909222346748cd11996129c2924ce999d2129c6e04ce9909222342ca8ce50a4a35dc0868d5a99cb5a84b45810d1abd08d611a8dd2995712d49144235846a210c6c88d1c846b21d411a84a108e108d611a91672d2a15e42ca8cab19d20ea4672884899d312642538dc11b62376c6cf4ce5911a14946e08db11b3e12d46ed4cab846a14f429b8cab19d2465c422886d089a19ec67f45258a7214dc2924cab846a521433d8d91109a1fdca4d8cea846b5a8c2ca96a100864a4c6c88843109a459c3fb91651b8e16ac6dd8d99046a526c67c4235995615f42bd853d0a7214d4023814b005a029c1fd8da90176030c06280bf19ca350c8cc823504c202926ccc53d0a76014c03283bf1b314a4e2509292ad435a8469356a381fa5a2c68e5293875e4a4c238c5390a761a8423856a18b5634aa6bbc53d0a6e113c6bb83a88a8b04842a2569f817600b2b4ec0b900590ec629c853b09421a84b4e83b08a4b1d14292569da52611c2b4dc53d0a6e114c07e80daad3302d405d916aad2f14f429d8b71078a2dd2b4ac53d0a72185c1fc43bd8a7a14ec1de5693815e0feab48c14b00595a3e29e85390a7614dc6298c331892156c1e281eb09c95a363ce8558996b1bc490348778a7a14dc43b886d196a1132b45c53d0a6e36446bb844ead1321bc3f854858a7a14dca4256878d520bf242cc08710b15a163fb94789bcb14846f256838f362d8a954c21925515a061c286f30f0159fe36e8777066a08ec16d53018c824c02a4bc0c5292d59f610e855aacf717f42f88592a8c707b421f5135a26a097a7e6cfcd28c559e637c84e8acef0e9423f9260a84f169ca13539983764e64992567581ea0972b39c69d2cd6103ab38c6b70d661e02b37c6f50f021adc2754f61893a3d827c2c4a11f0959b6a4e869d2cd703c48b854859b2235dc22652958b9e09728b0c2070412277289ec7850e6a4c9489e87489aef21bc4234d758d5a1aac3c048c38f3215ba352c0e7252919c66bb8d750405154632a823d242913c63cb8219072a20e446986e10e2a20f444c85512caa05cc46183610dc21e5c10c8537088a19f43388773072a20e441a87d7110a228442793fb27ce1a94278813d00b25212461c3610f2e08649da93cf0cfa4d6a3efc839107a221444c93fb2b9632cc8b088c28ea705c40e787df0fba1f5c4108837032a0e441c6826d0ea60cd2b34c6ef0dda164a3ecc35d0fb1599e307837505451a0632684490d01596e10a965aaccb05ec10e86f324560dc40d8831527e9598e1b892d6acc3))))) (q (q (q (ReplayFast.packedGroup 6 0x3122473c7b703ca140a3dbc44322f207ac0f692bc8d6712cc37a42e389ee1bd211ac5390a760d8457141e583ca1acc1718747046a079429d870998a2578c56446b38a762c92171c1e5196108d611a853b03ca14dc59b82e315ca1edc64d85230a7614dc0018c9b0d7e1d740f081db0eae0c4c3a4922b11ce23a460487e1107e074406481db0eae14ec29b8db30722042c1a98a65172203bc97a42e383ca08d4001853b0a6e2cdc29d85370d7e1d740f081db0eae141464d42358e8e079429d86b315920794001875d03c2076c3ab853b164a1afc28241e5888608d40f681f905c607948bc85390a6e327c25dc6f123f5079622185370a72000c11a82e30e120f1407c8bdd01de29ac0ff81ed03ea14d40f292551a4234bc89a8c0d097634d49ff823d01462e523a9c3e928460fc20f2c49900061afc3b0853903b607943ab853715d21d4c606835b1ae2057459d47538d7e4f4455a91ad06a20d9c8ad807d17291c2611a81ed2a090b8e11a870909d61d4c22185010872100c37c80030a6e0b8c2da85ad07d121b61ca885b90361c3a3a9c709088608d42758d210a031dbc26e843289d707fc0fc853508861e041e284eb0a0210e2384c23503f21ddc21b84e88a0b148c9bf91b4875316b436d42358006110c11a83a90a0a1abc37ac3c51a4114163bb8499078a54a21d4c44307510fe61d185b119d108d6221823507530f1421f42e387461abc27b85930ab226ba11ac003088608d42da85ad075210c41f442358006110c17186af0eee55f432f8663046a164a1d4c0030b6a16b41d48d8507f25a546d28d0f0cee52121fcd1671086216c4368cad1b22349a1d4c0030b5a16c46d48dd91a560fe46af42e38eee348427384310e1108d629b8443046a07ac8bc89ae846b1ddc8fd40038886374c11a8ce105c6000c3a9917903da0ea437a850525811bd61d482e308861d4c8bc81ef03da07ac67085590a4e000c11a8535134e26941df86f50eee1cb424384e68deb1cf43c0916b0dea100c2c943a985c6338422187530ab2149c29e8c2f05c6110c3a99179043a000c6e9853d07521bc49fa83510a7a2b1461d950116411d4e2218ce105c6000c3b389ad0ea614f461782e30ea61e6c6e9853d075126b629387e503d6156a3a9c44300060f463b487672cbd0efe2c0858507a234fa001c2e30a760efc001879b189d000e29e853b18620b8c67084430ab2149c29d8c3d05c6110c8bc821d03da338494f8003046a374c29d86b30ea636648ba916b0cb6299c43ec1e103b614ec5928ac91b664d348da475399d6371c1eb843a877f374c1df86c30d6714ec628450599d636621dfc53d0a7630c41df82e319c208d429d84430a06149caf385590ab64e1c0f481ed0806468421f89a925a9140e29d8c3c877f1c041718ce11ba614ec22187690ab2149c43e42e399c2000c6e9853b0a6e110c6ad83bf0a06371c6cc8c27078a14148b582e319321b0c64d42e3878a14ec29b865b192e1da43bb8d9922ea2f64393860f17220b8c18b8c168a0b31fc6ad80f30a7614dc61383c5139226b41d283c9029600b421b853503fe140c24c921d0d66056411a8ce1078e1cf46e983bf1b3207d4285850f0926110c8ba80031b8e07840ed8167166e2b9428287b70c1e47945c895b506ba1d4c60445059ab6309c1e281ed0006141263fc443046a33846ad89ad074a03bc6788503184e000c1df8dc707be331c0868c16984f110c6ad8dd319c20efc2818d991b8126b66e98ce1077e140c6cc8d5b088626b465f4503877e356c67082350a7614dc22185031b2a0e841e283c9078e272463f873d098a132c219850f02b2326c59b8c27080a05ac9de4c278a7614dc4e481db22d6309c3bb872d2a9a566a6cac5030886356c29b853b1a42312a281c3bf1ab6338411a85350a7614dc22183a5135a0fac6ca89c918fe120c240872d087210fc202850309ee07b40ff9363099d26b66ad853b0a6e0f1462543bf9ab6338411a853b0a6e110c1cf8ddb077e26b41e283c9139231fc2418481076a00b4396840501e645aa4d6c39f0a7614dc6ca89c918fe120c24083b509621cb4638843f080a26b26cac48708f6271c69f43bf9bb6000c6e9853d0a7643ac6e383d7198e36c41df8d94a1d70f946e34ddb9ba608d46708d5b19d6000c2218dc707ae370621c843b0eee07e48fd8cb099e314ec29b891d14ca0f142438d3e99d712641db804f19d6370427b8cf1094a36c26ddc04f076d367e0e0802c9b33361425084a71b6213dc6e04d7786ee06ca6adc53d0a6e30d26a1c47b2ac64f04272876f0df207cc8a385930812143269fc72d087210fc20181f92cf2164a384c1f303f21c242864d39a802139a219c1f508661432690c4e509c607e43bb843e9a3b580437895ba9a2f4c7c1c84cf9a69a0e42670cce1189314e429d8c4899c314f42218cd919c20f1429c8c3299c314f429c8ce122f21d9c3b48cf909d1338629e853903d607b4274877719c133e60fc8ce1887e30ca66cc5370a72314a665c43908761ddc660c1f909d532fe21c843b0ee207d42864cb18a7614dc6254c71887210ec3b8937493271f3c93f487d989e31443618c3c90e7556421c473d8e761cf42c9486f8cb645aa42ac99318c114163b081db0eae14ec29b844306c21c5428288d900e620fc1ca810d25be2992238c0ef087d) (ReplayFast.packedGroup 6 0x7ec0ff81ef03ee0c8c18b8670847f04cc11286a30276227c3d0823f02b533c66bc8d1a99d7150c99d4ce9a66e0c22404c5790c891ba617884491f411b9e41485210e6a06ec992941b281a45f490286e70dd22022670c4cf1a82132a66cc6a1027a49aa665c4bd198f16d41db44e189c20f4a0ecd52f15dd046602396908227044c0ec811899831e3441c883b11a62304b268714997f282c4f585231405039656680e5158932f67c484ab1f1d32c60f781fb035d32b63c581bd0a36457264dc0e12c49326637b8303069d325e95b81bb275932563ac83809927015c2cd8cbc99231bcc39549938b46264a647cd611c5924e649c8935005932062f1828c98ff08449ad4c7782865a1a63ac1430ff65a1a639c59d046531c63bb93cd0699319e2508d789893188c2084c3184225952477c2df11dd18161738bf88bf317e43028592984f54f49ef8b7a981b2cecaf64c098b56301e5ec864497ff166c2d2912697c7424c85884a31dd52f761ae8aee932700ec4c94bd98afe15dc308457b8b0615ec3084b958b0a15f43084b3b8b1615f432245898b1215ec3224b37a31e44fa598cd2f2712341a574c3870f3a19743c04ae5870a05fca898ae38de60d2a56bc301068d2ad605181b294cb490c34a49c78b463374a7047df8c2e538401d8ce70fea0ba49f147d99e2e437c251911883e320e446988850fae0d8410c85350f1e4fec0b9956503e21f649e7859900b21f7a4d6c36925ad23be1a9823d1f39239e30c863c91732c8c6238521188109ce2e0832304e617ac453914b0266091400582fc911b089c05687a08f7f1efc0af4883844a3ca243ed36b11b91d5e160875690e7169c6848be290db04f425286a108ed1ede2d994408ebb013406d4757815a1c2638485650ac6090e12182a88e1344dc2c687ed0ad21bd640182a88d5716741409479266651f22c6c8b9226d14d6b2590812cb1140628b88ee89d7222444142358da61b342c941e5a4861a6a0edc31d063206c2001c2350006110c2758ce103b607862da855b0ab207a43cd858d0d5e12dc36d41db888608d4670800309d616d40f2875d0a7a07840ed87570a76149c3558b310a02239c10e85348d57000c27585b5046a338429383b70026079422186ab22f214d43b387650b0e1abc2078d388d57000c11a8ce10a4e079435f875d0a7a07840ed8757043a21ca275cce1088608d40f280030d7e1d7429e81e103b61d5c3db84eb03d20874355858d0a0211ec43646ab846a079400186bf0eba14f40f081db0eae149c43644eb8f6e000c27585ad088608d40f286bf0eba14f40f081db0eae156cb00850f0a4e30ec61c86f510d91406221823503ca000c35f875d0a7a07840ed87570a7631dc56b850518ce149c2ac888d0f3a0d842808c7289d7110c11a81e500061d7429e81e103b61d5c29d87090d5a1abc3558b3111ce149c27546ab80061aac11a8443135a21f2473cc7718ce1afc291850515ae583c63a94f309fe0d5c5ff487d80061aac35781e50d7e1d7429e81e103b61d5c903887390da2c82384c4430a761d5c0ed81e10a7a1d7400181e5046a1c24439847b186121ce221875703b6078429e875d0006079411a8535043a1afc3db886d98762b142828c2e8f6f079429e8b208e1314d410e81e90d7e163429386db1a3a319c63b8ad70a0a2cc22c6c5090eca156229ac55b2c02149c36d45038386367a1dfc0452d3d08d66ad81e583ca0efc11a44338f321b6a11accb10a0607943ce879b046a000c35f875d03b61d5c29d8443086614d46268c510b1a143c29386db187a2c942da85ad0e121bd627f83e907e60d7c05196968b1b000c35f875d03b61d5c29d84432cfa2b241b085018a0253346144535886607943cd853b189d140e2198c488a03000c35f876103b61d5c33b867b10d910ce0f283bf88860f42171c21f0ab508d60f282e30f3a1e6c21980030d621d9c35f875d0a72076c3ab853b08860efc64a8c93046a59f428784ff06a20d5c9778c0689ff1d2498e8c28846b14ec29c8c911926325400186bf0ec2076c3ab823509fe177438788d9107e47ca27fc0030d7e1d840ed87571b8e1c4433e8d4a85c714dc2198539088607943b3876900061abc29d82e3191d10ce27f81e50eca000c35784330a1207cc3b3853b0a6e139c62544ff83ca110c3b280030d5e10cc275c50903d2156a219c0030da210cc2994435a63a0e4a219c3bf03ca143c3b4853b08861e7421993b3087e03bc5338c51189a000c35f875d03b61d5c1c9931d241110ce0f280030f3a155c1df86af0b1e16343b687690eca14d4221843322d613fc2028203086a450c0b38099063206ca21ac5870af2191429d85031b9a313429d867b10fa31421dfc1e500061abc3b4876708860b8e1e28cc1087d0796001844311ce079435782e3078a332a0f2c8e70006110c0f285b50b5a4d42171c44309d610d417188e683cb110c47384eb0a021edc0f285350a6e0efc4e386b388f61bd2280c3a507460e8443943bf8e5a0efc69f873d0b26100c8b581ff0a021e02275c43511ce1edc0f280030a7214dc22186b3190110d63db8cd911ce110c21a83c518e110d647387b703ca14dc55a81f5086a13ac3b78a650a112ad622188e70f6e079429b83c5087e4e84532c47b1881272639e85930806142a473ccb10f6f4c1c3db88e70a4e)) (q (ReplayFast.packedGroup 6 0x29d26e5c1ed0361297e52f82eb1715371e9c7869c9b8b0b6c8b98777240e2b9a40ac81522e92e5e8c7846b0422578c8f98b8b107a133c9b688330a1e4ddc5cb4b4d86a20daca8f8b45130205c410984db8dd6136c0cd484797260b9c5a643978052008c00a92fc846f3c5c2569128800f02a46e083d91ec608dc1d68041000e0e5c0118f2b1d7617049b4814b029217a415f82c11f063d444538f370d52227c30982b288470bf45d04237908a21442f485c11e5502a61ef83dd29ba02a411b859b1b82108c7c695431f9d108e2cd8dc11a1a211c7958e7d26d20b042118f36908f19e42cd88471a4d362e2ea86f107a5349e01e83ac911732ec999888a8f7b229c458914b0fee458c89b4237846e0f6486f4423845a01941d080452d3908de11b80a90cf2165c1ee8dc107b2108c2e085e9115e22ac43891bd1a4e08b47af87bd1e363d72693cdc1015219e421185970b8217a44538803229600241ec8ff480130b0430c885f00120aa23dec3d907ba3d7c03283a1077e39ec8e0810b1e6a114420a869c88470f647db4237815219e42cb8dc107b208cc3f788510bd217047db40a99b820f741ec83df0772349c70782371a1a43447dc8d8b21ce3a74085867b015200eca7087bd0fea1fc43e78871102646f422882f30c76108cae99476846f0f641ef8d271b820f7403283a1008a3714016822d046d371605c82379b8a43447dc90e7046e3fda6e2ce0f1a1937061ef8fcc9b7f13dc2974db187420b5c94b82d5048a1ddc5738d6924c136be3cc81e4942b0b7c1758a149b531e64aea869a9b4b14cc2978d9f89ee132a6ced3c50a6536660e6852e9acb16946b242458b0e09126cac3a10796558250dc2ed05be286a6c9c2eb05be284250dc2eb1435347618091ac85fb0bf468e83df21723d5c13d8a289b2352d40634d899f620b047f54d6987420f2c0c08d689b0b1a8c17f4d718b364da26b4c4e70916164a6afc03d0b3617049a94d5b84f63eca6aaca291ead0bf668e87b905f9352e35783f89a7f19740824d3da4ba34e615b92969a6b0d5c4fe42fd9a4e1c2c17e8d0e908f21144238d2b90a246f49be85e89a1f3e3c18e8eba85fb349c3858d1d1a1e3e3c1898f5102760104142859b075a210c422813310a217a42b5835705f9349e1ef8f8a9a431d9c3bb869a9a3b0f641ef90dd07b2424c1ec8d1d1ec5101e203916a9a3b0f6438590e107ba433418990830b3a1c2c870828504661fb43f7813310a232ec2b5835705fa04ec18e8ef4996f16a465b47b984ee28a22b2c03d015a033c3dc87c31006213415485650759346e9c4913f252e46b492e4d0f87ba0f641ef8d1d19e2346ca6e866b0e02343c86695511af212649a54d1da14e19f485c4d1b9ef219f47c54d0f8cfa342651490dc99e30a1413b8f8a99df05cc8a893fa99bf547cb0780a4998b196c5734ca98f36327e378872a98cf03b416d4b378de2139a50bc2390c2242e230ac17b29ed0cae37e954486530f14162c45b08e109161568d30815353843f888130fea1f043f6914b0b4600ec085867b0f7a033c17989c7001202a405582c504160e2c2b48615048a0ca4195924891a32cdc92e48cd882221cca4c48b38bfa59a2439d497252e10323efc25d235e019c8b847a189ee12523bac24705b51d5e0e3810e86db08740bd836d28591c2637996628ce30d541738a1683ab146c0ea45c386aa4d0217dc2812a1909064fa82e5162108de2d18263058219ec4594225a73623320fbc1f7046e35a4a228775044a14246df81ef0eda15746d7807f03f607fc3bd831306220c2c68d8dd119de19c439385a7007e127409e826510e64624468851b0a420d8464f4225846e35a4a228daf00fe07ec0ff81ef03ee08946e886a106220c2c68d8cef0ce2169c01f84a5027a099489b91890fe622ec1b086c6844b08dc6b482251b060e143588309002a332a11bcd1b00fe07bc0fb81fb03fe08dc18b867104ca0c8c18e8dd10b4e08946c1804f04661fb48a5813302b6002c0a182451b5e170425c908b1b8a0f940da42378482337c68d8cef007e08946c1807f046e0adc69e8d55015a098c160870900ba015c6c983d9198908de1208cdf1a3633bc01f8dcb24fe168c3f682bd027601fc1c38da7046e36746e8839b0c2e02bc11f42419a3633bc01f82251b0601fc0ff81ef056a013469e82bb1aaa372c13182c12ad618643f6880322960aa4a538009014e364c42f83d501b637141f28130844b346c1128dcb0086170c17d8d69063a33bc09d82b71a7a01fc0fd81ff03de07dc6aa82630582090419183190ce1170e68d85c305f635a46e880430b5208946e5807f03f607fc0f781f7056e34f48d587ed026635e42568cef062e19c4191826502b6355400587568b8b16ac34686448b8708946e582bb19bd0beea228daf0626319c6e8422585f603241d38cfb044a0c746e842fb99be346c01e85a105f649fa11bc2b519be0e1c6d38d9d00fe07ec0ff81ef03ee0c6468d86711aaa099419187df048108962d0839700fe0894654838719e212846d794451ad21a8c68d80430f4234f46d382b51b3a337c30b80af132649fc96287ed0fea1d043a19167113e1f041fe85c70b8a170c06780e1046d1e8668d804319e212b467784a11b5e51146b485a100fe18648d587ed100604cc3d0815b001a362415447a180fe) (q (ReplayFast.packedGroup 6 0x185c86441119a1a04440cd9137000200fc75f85c122be217a0cdc7f11a561fba088cfbb03363bea054c00f07be0f74054826105225374088419b8b8200fc8e34111813a0afc1ef83d91c1e0f740888d0d1f6a43442e087bd0bd104461ef83d91c1e0f740038f7c81530f741ef80a929ba066a054c00f00ca02a400a80a5034606ac0118111013a0e1c1ee823b0bb2238415e82ad059e2f7c2b893c711a210448b5419b87ba0f7c34b8dc116f502a6088809d001e131c1ef83d907ba01941d080a9047617648ec8d0311c2066c052801304820dac10282bd054a0d4434b8a750f220e4441a882929ba3de4886827b2785150e17684db85d6292a120cd03067e52ec1c382bd055a0b3c5ef82030d2e0dac18c81c50b6e1cf42c987810d7a1e7c27d855a8337027426380650742026401682ab057904460078065008a029408885d906d2340a088c00f00ca0114052809d07ba0f7c34b8dc1271e537450383dd07be1a5c039837717060384064835117421e44088409d87be0f74a6e800f013a37041ef83dd0d2e066c051809f16a1066e007809d015200546e083dd07be1a5c0328545033602941208b9b2a3e0dea120c00f013a37041ee83df0d2e066c54c854516c205c41a880730f2e4c320cdc3dd07be1a5c05095f907ba0f7c34b80a109b61514007809d0152008c1a8806500e628b45338171078a03ec0cd82210302150c0fb93c7166e53e45f2419b80ca0284007809d0152008c1ee83df0d2e136c53383c501f606042a28a2d02e208446e0835107b2383c03981f703361f5440e8a5717ca348c17a8cdf03d209046e6954708fe05940ab4dcd82ba0c5c75d8d0d1de9337e0c08543278e374c8bc4a5786ea003a26dc00f06ea02842a2800f06a20f7c1ee8697077201ccafc8173042233bc26d8c128a8b003c04e80a906a20f741ef8697077201cc21e854501420dbc5338be52bf208446774545801e0274054843d1b820d441ee83df0d2e0ee40398a99172608441b58cef174110f61958155231d02761489388801f0f7c1ee8697001e02740508cdf07be027421e829a8563156c2ac81ed0ed245c204ec09d078a003c26383dd07be1a5c03283a105624e24468913f235a055417e8a75012a0e5e4c1802c8563027400783dd07be1a5c1ec8dc11a0e373204ec00f098e0f741ef869707b201941d082b10eee2b9c333809d271237040548b51002a008c04f930b1e690ac626383dd07be0f6403283a105623704054829b002a008c7168f5f013e3cd41c2930b072e05fc2ea815107a64e3c2a28a569ebf38b415883df053637041ee869716a24e3c34e82d69c5b0ac40548023002a0f7c14d8dc1001e131c1ee869707b201941d08e2d07a617549858dcd9b9a3cd2716d38f22d603bc5a842b18bb2003c1ee83df0d2e0f6415894dd1c5a33c42114e2d8d2e38b47ab827b142d373604f82fd14e90ac613080a31b9a091c00783dd07be1a5c1ec94dd05613736050800f07ba0f7c34b8cdf85fa2f9221ec3dd07be537412380a304c2003c1ee83df0d2e0f64158c2fd03b238b20a5cf631f06128c75d400f87be0f7439482b119be08ec00785d928d25364906814b2c021e6c0f6872b1aea5a04378843d28cd0ac61ef872919be08ec00794d9241a131c9c4913f2d021e6c6e68045057a0b3c1584f5d85d62792713c9d505e22a626e6ccdf27120f7ca6c80651b9a029407687290476003c906913f2d021e6c7134dcd87be1ca466f823b001e5364906913f2d021e6c9c485d9098e01941d080990c2a48ac9938149036207b41584cdf87ba0f7c03280a90536005466f83a1098e02a401180151b9a0f7c14d8dc107b20f7471381ed03f23cd46ed80a89c4f131c158462f88fe389a263c22b005202a2158c14b098e0ac42ec862e85630f7ca6c814b05620f641ee86970742370405482db16a2005404f8dcd1e6b1a5ca6e94f51c59389e0c08b368c5f0f7ca6c872907424e248b8862f1c4d131e1ef920d29b2052c7ae84c70c623cd415693889e6b0f741ef86971e693d761ee916b07be1a5c1ec85d91b8242d497144c787be53641ee916b0d2e131c79ac2db184d131e03283d307be1ca489f88d1235a1b54abc42b180ca0e84009802301524c9c9c4414b87be5364906872907ba0e8405180a129660a6c110823b28d21764007814b046a131c203925d1e6a0ac48b8863128ce030c9ea42b1a8d203041588f5d04053cd605e80bf0c61131e1ef829b0bb21ca4a5983a1029608d405180a1013609841ee83d900ca00b4394823b001e51a411094d9241a3cd48bb8ae5278e519c26391710c5e366279ac1f91e6a497437895909e6b1a5c07c913325c65374b038a4a82970f7c14d94b30142026c051826107b20f7403283a11ed207e47af802d029603e4a3386f319d9052e707925d0de2139c244814b0a5e3cd27b4c729053608ec0079469044252cc1308e0f074214cc7af802d22ee3cd27afc533080209847078f34880f03cc2034e278d9e1b542c94e0f9c1e389c7b485971ecd3d760c39466887b10f48b886d524593cd634b8f351efe34347944f3598862b3c62d877916553ca6794867d21a53ca6868867b21cd3a767c5870b1f1d39eea1291249c5b424c7ab8e271a19376e0b181b09bb33d5c65b90929ba71d9c2734dd1843e04ba6e6c6f3261529d6b1782ed05d6) (ReplayFast.packedGroup 6 0xb944a84b4da22a436c2509122968b0e841d28a7582fa1392537c65b087129963ce963c94bf03e48b74a578aea16042f88a64929f1824668454d8a9a2de248cd13f271d23a61758a48912b148c594485fa64a4eaca3b441b82fa106a26dc4db16f5211e48c8532903b16c40cd47bd8daa1ca23bec7bd1401153657c952d16fd15162308696890f083428a924a887b03bc230812e88674bec29744078a42083494642fd8f361caa0eecd5b29f63c3a0a9c4f90e7d046610f9600819b25ac173894e800f0f7c1ee80cd000e1e6434d8777013b534ca6c4007813a3704066811905fa10cc00383df00ca101c713809902a64e3c6c582d703ba36c2219c54512d5054e04e80cd1b82046417e84071c4e026403283df074208b41559143005a054c0b1843282a70e1c0328dc505b6054c3be94d90356080a219c1ed0835108e2ba8644880f0194066809d02320bf400383df0316029400b885f0eee1da430f87230b621b3c98942fd800e0f7c076800f05b6548424341dd8ed2555208cc0cd013a370400383df00e60ee45a8809f24f2046430f94d90a962d344234119813a370417e95b9013a37045a8809f24f20254066800707ba0f7c03283a108460d441aa8729168a16c4379834d1a0e077408c95a3228a101c1e9442396a2547ca96898085fb2d541738ba2840b187c3108780819b02746e0881d013e08140668a9904222e841ec807307720d846778b9305fa0dec195830d061e10ca17ec0cd040a02746e08422819b001c17e864301990bf604e8dc112b1033640e809d1b8203349ac8b78819b207404e809f1b822a44474809d1b822dfc04e8dc1019a148457c40cd84260f7417e881d1b1e025404e8dc1000e019403983b90742153444a87d7110a4fec5ba89e516b210f49f980cc93cb05c41ad93ce819b0e84066843d0c461894b0c48e9813a37045be48e183da0adc16a485f856e0b5a40ec09d1b8208145bd809d1b822804003809d103a0adc8c0481d813a37043dec2e516911ce6a9689ea8e2f0b945a9456592020b944a742fd8576001a102c205013a370426d4205813a081400382b727490816335809d1b8201cc1dc8b512b5a027c93c856505fa0d441028cef108e0c2c19545658cd602746e08b51013e56b41bd82fc8a8b0bc448044db85e22802243d38f00ca0e8404a94d5274a03b415582db005a1ddc6b48ae6840b081cadc41dd874216142ea834d2b324c2a08cc349069a0c1cad840cd87961bf4abd409d83ba44fc11580650742027404c8369040a0d0c9ee409da27e121c8c784df02324e2432e83df07ba1a6c3ce87990cd6019404e80a5008a1764115800707420334ac59300890f4e2469e80068233001c15b809d246e44fc9c4800707b20f7c94b925d02320bf48d68a7506261ca208cd389252e497489f835106d60c6453a8633090e046426d82ed05e232fa08cc11914be10cc38b86c305d629da243c633099e143c24384db85da389cae7821111d220fc9cb44878232136c219cba3172e2c02102c1dd227e027411583dd07be01941d0809906d248ac17e93dd1a4229d20eec0650bb244fc9c4809d0456001c1ef83a1002603c405294f306d2066c17e85b10e5208aca79930114e9066e90785930c4a45c2066c09d246e4e2400383dd07b20f7c0668d392712197434d88d103ba497426f913f0dfa1e0c4bf82bf0bb208ac1d0843306960d442a2848718f20adc1028e6d1dea066c2b28ecc840b14b41c88839107e234c3de8cbd248a0814a04859d0fde21442f485ef0b7a16ecac9876316de1ce45cc47bd94860bac5b9454584564c02219c6bb260107762d886af0865033604e923707ba297c53a80cd0232066c0ae82eb1601066e784810b1cd904667ae8a98819b1e444f289f514de0d840ee409d80ca1764115800707ba0f641ef83a101fa027c04a80a1271203b40cd8d8f2b6204bc10f8119005a4c9c15587770cba199c06388d124ba352c2a2816d013a03343de8cf1040a1f5659a8c872a5a32323decb9b17162a643bc8b00819b23449c482bf013a1ef4066910b0cfa4044757856521c50336468809d014e033433e92451171033675181cb007203343e1884d219a12a41d547bd8f7a39ac77885651d951ef633e8e711d9e159477c45458fca52d208cc00701424e2408c8397856e4ac208cc02307ba02849c480ed033604bc10f83a100ca08ac003800f057e0f641ef87770cba0b4433388d124ba046423f84891ad258fc2d8852d072e131e8888f0921fe3de42479004872f42d4102824185da310a0cdc0a1227e4e24115806507424bfc0bf819a840b491413d80a9997a3aea04ec4f70a59003e30f86252561001e03283a1098e02740038095072e027400380ed0142027c00784c707b20f7c03280a9271e4e9416d8ae7055a1ddc21e8d6906f61b542db40a9801e1764681836b00ca47ac00380a12976476404e80a901da0e1c26383dd07be1a5c1ec83a10336363c0978111057a055c10f82ad063216dc3cf96710b25066e03285d923d6008c07680a1070e0f740908571278e23348ba88d082230b4415e40a9862e003a003c3dd07be5374007831707ba0f7c34b8a4b05d6003c1ee83df0d2e001c1488b7a800f02a404e83df07b2383c08880071f1504469c782bf1a1a044477c90e7007e44dc3f88813237a0bcc31c810b0c26)))) (q (q (ReplayFast.packedGroup 6 0x358e37b96049ab70d84a7c4d4b8dee45525e0d54b17811b6610386d89a7b0d54a0c4d39a52e469a693c97505ca58544ba4d2585be25d2691d2af23a20b2a687c835239e20f406f8215242a343619781e69a071e2cb158db311f9337e01a95f4992b1e74a614c798ac214ba4ddc2df04164c8a00bc01f002e26ea638c16f068d26d606489b484e309c47954bdf82fa5912192c735043214dc0dd8dad0a42224495488290f5a0c941c04b5181c2596a5a2c5212555286e24b84c8941f08441ae8922938b0d7c2f189228af708542bd446d8dd611b24bac97513835354115822d2302576c60649bbaabe02924dac6332bd926c6304921093571cd499149a78a360e824d1c0c92bd920b6691882d27dd0656107807d03290cce64a83328ea3198416e474f8f22596a043c01904361d3c043809125fe4d523a7c019025a49bc07592fe8e9b1d3c3a8874c9333083436c49919b8e4e9206ac78f01a9262633395f692f7317461c844518c125e62e7829524412206ab2888127f525c605d92e892db12f493449658cba31c24afc5a90b363d2a4aed05b20ca3b644718f4292ab1bbc2ed438f8f1652fc1c7494b9a4a38cc3548e509107171c441494194362d4249cc5330a0d150e5c48afd2a5a2e3a26dc54309b524960c98e2292471e54a62491f8b56191248dc60f06ea245605082a292130844b28884e920b16941d748f98f3249ca45fc79928c122f63cb8a0e909b459c7ad48458f3655da412c1bd1ac51cc6379834c8e2300dc69c45018e621cbc2b944eb8dc60d5c388446d88da13ac28047a58f4a021240cc36104225962236c46d2a811f0e0b9884e86ff0a9417a837e8e1b0b7c91746e986be54b22c8c23b0d4916261b094768b070bb4339457b8c9a1ba223ac8d327b1114e79d8a29203910660f981b087770de455a43ab8f2a0b9c34143a5a91a06d21d1d4592c55073e10581bd039d0e86399878b0e910e7e37993f487174eac9f74389871209dc1358f2a87133d1c1328fa482971bcc1a4402b882e349c8d283fc804f088c01d80af265d008611185a30c2e4f948d5401980560e240138021003239f2010c3a1004e3db41d28f8307463dcc1c48443004200ac039839f007a02bc1c58ebb029604f41d5884d108a1f4c3e1885102be033c0c580fd244e09841f38f8b0b3650a4659878d06c20bc498681e32cb50e2e1d180271ee602bc010803d074a3e0c1c4838b0756210c42688750f86033c069820907763e24a7583111ea10eee01e83a31ee60eac42488bb1086056405783a11eda0e947c1802b0a1e10647c785a50d421b1c1dd8f51061a3d5c1f38e9c87771a84364887522ce04cc11481431b1a0bfc23a83bb1eb64e6220cc4c1134d0e2e0ac802700420e947c184a11a1d009e6fe80208033009c00c87a6871300846fe83a11eda0e8c7b98f79082e0e245ef89a287130e847b683a31ee63de420b89a3121231e44918f4680430e7c81c839f1ec615ec1d2839f21aa0e8c86383a12186008413b83890716162415f890912e225044aa895f0e6a06ec20c953512ca3edc9e8859080430e941cf90d50746431c1d090c3005600842c190930e1a09ec13182ed05d643747db8d0324be52041908909210631dc1f38819219a21c420b8453129654b44e2470d874a0e7c86a83a3218e0e84861802b0042160c2c482bf1212257c20b90cd07ce43742ce82330fda452c09994a71f6e340ca40832118ee420a2c4c39f0746431c1d090c3120a25b45ef846712be105c866457b873e3d8c01580a104c20e7c1d190c70742430c013801901b63a6401d82310fea1fbc3e088510af6437c2c4866b0c1a43742ce8cb28af700ec30b89c705e2523a0a0c7892a7100ae1cf83a113120fbc386802b0282388c412857b1e8d225e2d088dc8af70e7c81c803704c200842c1827d04ce409c7d2857b29024062412c467122915ee1d290670d520e7c81c85830af646cc38090750942232a26ad4ef04c657220a0c98907420e7c1f7870d0056050417689b482831774221846308ce1824492891b123e1e3c1af941080571c34175870d1c4601f41cf9039006e0e848248059074a419c6ab898908860fbc0158021004e006447c8939168a26ac26a88bd08c61164304868d1362268c4dd9073042e209407085a11122225c46e87ad0f8e210c0a08114917b008400c802b0e1a388c03e8027127209841d0839f07de17744c489b519be16444c88fa506a6343410a8535047a242422b897a8e1b26241d0839f07de257469e89990c1a183c2ee8443136226ec4bc845708ca1e346a589a3122a14f42c489c105e21a0c83988bf0e1a22f24cccd3d12f20e841cf83ef12ba183c4dd87930a6e262422195f31382352c448941b133125e6327864d12f224244d14d4b8dba1b84abe89aa9a7b0e841cf83ef12ba18344da4d39a3ba021248dc6dd0dc255f448d4d2b8ede1d943934cdf87420e7c1f7857b131255cc66f870908d2242492f4d0da98e268a66fc17b06e2499a4c3c5c7130d334678690e11e32128c88d4cbf848e0a6265ec1dd2aa52f7e1d083a317bd31e61d083a314dd2f7e22d88048f971e3407084490c9a0bbc2f187ca97330cfc12e4b9781924cb24f7c21713dd2e0e223883096c33ac472d810720f12546231856e9213199c1d083a301f21102482c90505d60b7c4844905920a) (q (ReplayFast.packedGroup 6 0x4d82534c4d3250d0b4e26982d293a3134c90f49cb89a62a6a4e1c4d323c926f62699186936b134c8ca49a989a645da3c0c4d30f01080e269820293470d446718d6b17d9033e1058cf924a500367dc8726800b003400280ce9343166436394bd0bd5058609c81c702c113c61b084f0933f00f4465499d80c60a54967499b987229342238c5c932f50e48cf484d909a1fb24c7d27f007650e24c6c7ef128721446594487837a121a498c3eb0b9a1842493c5790c2114fe01a947a89a714fc2698dc2924300f41d74861852652923e9c7d310c120468b38875102124762e683d290fb00eca1347eb821221f23d2c7eb18d5015602a87a4922f00fc6ea454194b61474536453f8a7e1504489c51518be314c28d8b288a2b14545978513164d145628a852118b113be277849f187d243e487851f14d1243e59385111645242e0ac84c891f71bbc37687771f42503a47bc0ef08b64b4421f466384222eb232fc7770ed2198c32f88ef85ee1c9a420c6eb2a811ff6009801b018202940d594948fd7111c2248c868b8b01149af432f82d235da17bc6d50d9e164a170d3891a5d005e25c8d7e8007000c4ba891305c208bc1158017133e23dc4a1878b1b6620d48e782f7131a23bc11e8319062e3e6c79192151f5a3af42d386530ca21faa17bc22f04560cac716899b126205cc03e835d2619005e4a38913042a000c4ba82e12bb657b431989bd0e6a4c8c287852100063abcaf6858b181a26bc2e2868b0ab1000e4de800312ea0b9448940039226256400b890b0006196c306869b29661e741a889af2a5a251a001c97501be08bc11588fb1366193c3c38947132e082495b87350376325c153883d106a20fc3e491cf105248549f7832f0a76000c68989a91082337c19582f7131d0cbe39a822f0456506c0f387fd065d242e00b845908ae244c4d989af1bca251a480c65b08b24c1247ec21d26911ff668687628acb1bc439342cb8e66146c1c742258a36089211fc79b2805005e00b82cb047d005e4a389bd0aca244c00b800312ea08ac4d0865505ca1e2c3068db3106a265c0dd941b2a4a343c4c745659342251c4de8913002e1594001878b1a0620f441a91cf041225d432a822f0456265c4ac81bb28361544a3a832f8dba577c4c742cb802e244c22489a0802f1ff447e8975002e19ac32787fd122e243c49387871a4e06ec4ba80e70a7a08bc115820b072620f441a9475239e506c0b782cb0dba0cbc1a7890a8ffb005c4ba82e901be193cb1689b5282d0c960b881730ff9005e4cb8017064a24044ef891c9203240410b897501be0c9449080250b1608ac957899d107a0aec3e4840f022e01cc873895917821a348dd499d92ea1e5c4d1912e9203005c4d7432592ea0b9400b8975122e247429e80e705be240449388fd03760834117822b1b5a0c94448890b06ce31c43d64921929a005c4e58d27168a274200bc017047f270c69389d1129a267439a81bb1242253410489750caa14f4117822b0f16340c41e883528ea22840b786dd1a1e0d3c4ca40179226005c1728974802f005c012858b081e576caf690e708c60984117822b045a3a347d18fd9202e3d0c82780ad007608c41cd861d0fda452c11f902329660c8c1ef8987208908fe14b83170632418476c90650b3a08fa873c261045e162c115822d053a0a642e283171d1a3e8c7ec90171e8638848278ddd1db2015c056839b21a704ec11140178456005c2b2895908c646ea2b2c975057e0b842b250d19df206ba034c06d00d1432630185f70b2533d607b802c844b06f4948939d28ed002e2d3827f044a33d2000c0010016057a2f3c5e7078111de09e8476a16317f439e81c4a1071ddc3b48724a0b712d490e4223844651ba808c5270aba07ac3f247fd8ffa261a2f7c5cf045616b438e91871aea18b42c945ed8bde158c2f64daf8ba258e200cc0191b5d066e00c819a903b006440e4a578032295a7fbc019272122ce00c88b2848b006412245f9803217e211ac01904690efe00c83be939300644e4473d80321cf26a1c0191a850fee00c83fa8a07006428141e5803207927e7c0192c613ee600c96689f6b00649854fb3803259ea7d0c01926010cb600c832c93a700644e949bf803226fa7c1c0192c2533b600c8cec835b00640d6430780320c1a396c0190e59345600c8d1499e700646794091803202427b4c019264d3d7e00c93f29ebb00649784f5b80324f7245bc019116d3d4600c920e9e6b006497f4f0f8032490a698c0191a613c3600c91449df300648a14ecf8032451a044c019011100b600c802c8b2700642c94333907220d44108829066521ce34e8873294259aa766c17326353b2e35b84f9092d3ac63a2863a9d5f08ac7e64e6b807e394635194269987195466149b18f3226c2719c22f04560dac0a54e2d845e08ac1b492408fd704ec35187ea9b8b182437894ac9b631dc434d4d25841a37123d3c5791b61050610681408757193c1d5402b8b4200aa29ac0450f4d033669280cc8433086429a455185c215426b1c58f1ac5352e2c78d4a89c3175427047758cba1dd2713c151061121660bc88589ba70854b2c4ae98a7e2ba256bc17f15ad07060e096369aa3000c6a84d138006344a6e6c019057e25d49304dc58f124a2a6e0c58f2bf536c62c095e4954f00ec5534bb1976211c26c6c2072369) (ReplayFast.packedGroup 6 0x20429e8c1f3018e3c329e7c49319a14f1e1c28f0d005a080c0a8834ea78b25b41f453c38a0621aa9dec7991a4200642d88724a75b133c8c3c4cb09f614ba534ca69230d4eae4ef8c4098a7243c6298c410a322ca29d0c51f16e54e7e4d193e098630d84618539b98e21b6a671cce32cf2164a730c0411cc14c6e0c0931aa72333442a1538796fe2df45488b750f0a555a9bfc1731ab54df632e93cc9abf3a24815901d197a357c7ce4543988e150c5918c450dd231029bbcb7d15222d649e58b7895ef2c0c1ab8af6a6eb01b40be83d2a6db1d9ca514e1593522a6c2654d239e1a3be41bd48db813e23b2209c0c30a06104a405c3171c29039e07386558caa348a059c61d0166105c4058d7a80b7236c02d4883870a164c9028b272b6914961cc888285932de45b882c91691114620b83fd0a4a114246bcb5916f22a4446b8b7ca6d30dac7199368a6d71bcc1b5872aa6d31e6452b93fd0d2a1c9432b82f6973f277c5cf53639cae44947c682fb21f12d965b2835717494d865488b791a262df29afcf471c4641c417d90489d973b2c26552478b961bfa0d6c21b035a491a9adc6f103114d560208eb698db04ec63653538ce631026fbc5a31bed4d465129486a69348141a55341a40a4bba6e5c1f91b954cee1b9831ea66f07e431f82daa6670c5c0d7532f863a06ca993d39f22fd2fbe902834e97072fdc5f78bfd17d62c545c18a22a64713743c0531f8c62164a98ed31105314c6e23f84e49e5b09e41368f2c9a6f56cc0d7498b9a6e35a44c547058e0a14ba972c08b25c9254e4a9896f12d2349449f531383ee1e0254fc78d0e2916a62d285a9153e3e5a988c5cf18d506b60b381aca61731c465984caa5471e6c951530786160c5c0ab53058eee1da439343fb8c620fea980c16500594bc63b792f0a5ff3ee43914ee79dce429474a909f102242a297eca9b092d4bc63189204a5c73ee445f529383ee4a4a6b8c2c11ae147ae00d91eaa5bf01a41e952d5a4ca097a968ccb3243536c63b28db0a58b0bfc12b52c186ce46ea95bc125023a080a949d2050f014a46a10928d870e0b5c8b880672485469e00d91a6a5174e3c2345287869a0c2c1a7527f85ee5082937c27b28f549ae89f83eea4c3366401645d7857e25d41c3878105b648142eb825ca497492c4ea525f95f220c45b3524b86aa27f2924c35516c9491600383e8a487274412e522984420dec19e8202a44f12a451f521f947e12b487251a78022469a675cceb0df2164a756c4ad1d59275e18e89d68a8329344ee8d3d1445144e1f783f308b24972288c5410a22144c531520f8d7a2a6c23e81888d371e74231869aa4131454a414a5194a2111452e50998e7a573284ad095095212ac84c5095a12a12b485f4eed894e3bb2903c4ad0956436a859ceed217e129485952058df61bdc2c94235857e25d43328661046a5082315c62b0f0147e617b831ea3df08dc86f51eb804606228f2c1071cf92ebe05e80fa95572ebc1aa8aaa8edb1db43bf8694a3bb07dc10151d9a3b242ea5ccc5d7173147660c98f16a38f08ec03f8b27068608142c951c1a4ba0fba8ddd46707dd46d649c852aa34f00747e751a58066516a8ccc2932471465e94b8468a32b293452186c3149d461e0c48202a30b1104234517799320dea8b9c29125a545be8ae83f0a2c706ac0d18cdea2bf06ac0d18202a2bb0d9ca3351558f32536434d5151a95a1ca42d88fb8a28f0524016514583ea07e40ab4f1d8e7a3c728a1d0eb069944d62818508a25f07bc0ff812ea1ff031c01650eb8ece1ddc34c50e78ee21af47a84ea3829a0622696cea3221643fc7bc8039039602bca2a823083b354bc69681d898030d5460050b1a0ea3d1c735901894330b7c50c47cf8f9e538222ac67b02165384b448454a08f042c0ebc03b03ae411a840c67b2a1d41f676784e4a09f19ec75850478076523a822c617138d0e761cc839d208d405e11a800c9fb3030c05f8bac9f47409c7ab82631f611fee3fd949a9f37007400f801b0be242c278ec62b08253c4639e850a902304f40e580391022538a4c7c0af131d1efe01c87bf291d3bf67e58f8904c641ba779c19f034a1f9a75ec5ab28813a362ad855903d6501272fc35506c22fea432c8651b5937560bf81569b8707b49884daf870a05ec1014d658f32182c9394d1390f24204b244bd582c6059c6e64905843603b4101488f87f64f6a446c5b30335212628182029087344c13c827b1cbd1f9e66f92e88e972f540da46c99b9a0b7217fc06b00ce080a02dc5a5007a1a8c1cc813b095a465c6b2888f1086212410388cb038e04cc45d932b05fe1b240b887350f0a1d2caf088c9111a016c3f347eb806e1faa447c4ad111e47e44824a3f947e36bc78884a71de536be24d849d1df928fe51f8f1c9aeb1b4440e4d6b81f2373a46bc78f2a3a235c4f240c18182080a389c5e306c61c4a693c3750e51344e7a7907d050238aa676c36719d9343e207840d0c561422686c3dd09d12c265848e0289a7168c119406989a601a22e2c4d30b8917be26985ee9a07134c6d747fd89a61ff2102c4d3040933a62698ce895cb134c572449189a61242671c4d32cdd337e26995f09967134cb384c7189a635d2635c4d322692fb626995fc9783134cb404bad89a64662593c4d3266d22de26988b69537134c9e34a6d89a6))) (q (ReplayFast.packedGroup 6 0x4e8ca09925701da094c2eb93490b261ab435b873d06a214bc2628c53169a150a048c093101656c404390eb069e4df434c878306960e142e78d8f120a4b4c95682ab267a0d44af68073062e024400a8dd507be17fc2c9888f091a48246274091810e56c440590eb01260d3c2e7937d25a64ab415580951f9d021e230849f0122021c40583850de6047406b822f01b23c34092820302a23cd49b487990d123e6c3c0449f9016021c048936908c2202c04386f30f32024411783850d121e045938fb30c5a0af2230c0870f320244117880b0d2e1a642fe9454835b4adc09183692401021e233880b035a08bc18080868673127c91390d8835b06b40498d9b1016196c048854508c243ac19c88f727124a5c155806f045e2e340d68d9b0122151423083df02592e3606c8f5a91ef0d340f588f686730cdc19c928684ab09dc71141ad8126024412a880b061606b454ac3cf1c7a3cb2478ce3704f23d52073cb0b263e039a0d6c0d7045e03647868385024606b48a1425588ce09523d4ce3d04710f3e71e854c84ab0c2c0488093101619acad8812d21d61a5c1a683e5133a4ab434e8254861f2e341b08a9484ab03f471e87a881230244405822f0c861904902830106063cd47d08f0f04aa17cc1e785da835b08bc090811b00c65294101409190160c3c10d817b0c8608bc3209205070a53cc1b483011f423c3c96b808704aa1a3c3c0873f11e202440d6430f901608bc320830f28b24544a0c54598c8608bc3209205070a1a14345868d164e56c47d085cf069950661878643101608bc3209205012619ac15b92ad283252349cf834d27120c4c71e9484a8330adc956830f0c86202c1178641240a024c23395b1069a4b4c2dc8e3d11152bb61ae8aec952f2e741b08a969333520c4cc93be989f312caab8acc93333684986883d02e622646288c4f13322c92998c27b2155222e85390b91d2e409c4458f56a30f394c8378287223d416e3998d16861f202c1178385061e1a143458b270be63e82187c80b066e0ce4321822f0c8248140498c99061e0c347d08f0f0bb6119c096800707b2305ca0c409390160d9c0494d63a30e14ca4e6c3cd139913fe3c284fe887b143482d8f10812757a415d95e90c8619044059459070a4cc404994b529664814a5e824f1f42358c074956703d656c421e868f0d0e1e0444d82b727a152f6a2c93312a4a52d63218641133a1a34ad88347069a08bc90253318c861904ae8812d291a4cc4902868f26920d3412791c6a94f568c7da54a582a23cd2005d115223e448c7c486a10015444e28684b11e21235e30682a28f53444c3d490ba9017235c30688d710162452652d30d1ab63292a51c36129430d5c55d54999eae35e48495485a17a3a5c85c8f57213a166401d950a91b723eca5648d791b6235c15a92ac91b7236ca429156a92b4f0c101548f82a2080a46dc80b11b646bc1c448d791ae3f2a92fd25f16fd521e5668abd15a620c4541533d855a4ab2015d093213a3a5c85d90a700564282889d0931d2e42ec85085a1007a18e499e948e9e170d4c5584cfda19e3c2c256911284d701fc132826b19f9521630488daa9031cdc5bc547592f20e22206c40d00fd23be2f8868b0c8222cc47748d791b625e4039880b2a6e18241c485dd11ad51c60458f34a8df1e64392545b8c82454246dd1910576236a6afd2451abd501639b8c5c91b7236c8c84ce382fa4d0c3bd8ce291b7236c7e54b6d96ae0d5c5b648db91b60adc95648dba80a507446d5157a3fa153246dc80b0cd6236c8ab5249a4922a72a02c80b28092d761059621079a1b845ae531f95f20b7c58551f398be2ca4a808c409a2f1e2c68b50e58f1653348f94fa78e7a1af2405c80b2bd2439440582b9255a3e9c233860d07e2519c14e4ecf9d9e139a87ad11f1f1243d417d8e52a43f3c3c98f50e59f4e3f2e233812c88674eb421984ce9f4f02844054bdb8a8e14cca30910122463f2c7c4906f20122f6c7894efda8c2520a6b4cefd0a99202ea2d809f08ce56cc4054be197c238947d382671e9100a60148d68a1af439490f90d7147d51862a39460a8d3086ca4693329d973b2c267545ba8b60deaa31c53309f2132a93fc79924fd518645c851d0a3e2cba4e1c62d03ee270a93fd27f0d29516e23386091a420c6445f53c98a1e561c28a419d8a8e4efc45c819d2791516612392569aab3554849545586063c3aa28c127023e080a675cceb0f01295e3cc8a56a88b08ec03f806326ba0bfa8b7c293052245ba482c61504360bfc482825aa8731abc0ab516d843645b2682c65d0ba5272e115876f240a272a206cd4704c63412061c0c308193cb6a0890269c2717fc2c9412fab6204bc1a780e9045e0c040164e059ca63e2413c906e97c33cb470982631c09135626a8be0a85b0a1c13d8e02932f02b44cb5419800e50621c4c3891f45509660b94199e8e505e6bc9038a82338e413c8f56a81f37f480e540588ce455630491549b5318246d4540383ee26f21fdc76f07f550060b38163005949fe32b865924fd4fce3588f0ea7cb1684a9f8638932f00ec4cb53e3910648142ed5157a1723d5c74b8fb10b3a467c2e0826922ad384613e82651c214f8611d825927bf01fc4e84021873600829eed389250d0b86170832aa7b30fc49ba81aea7ab169c3d94f1d84b6006c78e4811893e) (q (ReplayFast.packedGroup 6 0x4f3a536cf572126409cab88a28861b00647da83e7061a127e043800324fd0c36186801907ce29b41528463088638f424f81ac861b0c6404380191c7a0f9c1f18a6d061a0a942318443035a32f491b95711b250c36043801907ce3ed41a893fd14da0a941f1846308860dec18681ad290e5094a02945f11d13ed615b8a6c9f67310461e8ecd158d0c3691b830c9f47539c01c8e7c9f373e2c6bc90dc94db0af45368799010e00641f380030c82190c8a8831925fd3d7646a9153289d278e4f18e7719fe3cf479c8f3f1d6e016c7a74a6d9f364604043801907ce118c1ee8443000601cc15e86410d1e1a1c3218a6d197a4f8c9bb4a6d8c860064343868f0c82021c1f183e708c60f74221800306f60e14902878100561ae41a781f303d629b47ae4f9b810e00641f183e708c60f740399237283e4df403180a5002a0af434786431f3648842c0837b11da51b49cd849929313e6e04384431a5e3d745768e3d2ae24e1a7aec35106321534a12873711d1278e6fe9031207a3e7c74585bf04d2278a186cb4b008e0294a53830d00c122364e0888c8a7f0a0429f4f5b86c2555a29cc20b0a71066e4e0819a903b270440e4671842219c24e5c7671395058601c816089d71e442754f41a8263fda122c577048926fe37e89be8f4f161c3d34d3193823d72206c9c11a6109ae135840c9e1708348eb44e188924a9a036c06d09c1070639d81c089ef13dc25885770822008c2bc84949c6f026c04780a1000600b2713c23b27bd209629d938a874708241d14505840e1412013c39b004d14e629c882499b3129466c46718c9e19c26d0c78d2535366e178962c97db187c5f648a584ea22926cbd5a31eb5364e769901d1e7653fc8174d599ab22de26b5ce3d204d35a617588bc922f170448b4019810e0064627c04500bf2d2c06d402b8c86021c0018fa11e1e176a00cc02b0c861904043800300be182400c8fb90d9e22fa49dd0491fb6417482880b31f49017e0158641010e000c321805f06f648141a882b7062e0c2c18c8061014a012449d8c4f1abf0fa40039424989f190404380030c8648141c2868b0d0a17cc4da8fa10d6e4c2c9c8493b8ac207ac0f6928725324df44ce869a80bf021c5a5893b00920f94052805f00c645fc6274ca58a5e442a627cd21010e000c7da915511da2e363be90269277455401586430c8219ac71e893b189e0fa46af80652712176412e925d171a2342627c02b010e455471e80030d161a142f98fa1189e1df4628d40f1e75313e1c391a718e22c9c62780a4927745540158e3d12760fa40039026989f011c18f493b810e365c05280470cb6190c32080030d1617cc1ef8fa11b9e35ac0ff8883261632cc476893a98971df45edd01f204640847ce80b31fa51df66c9877c971b46b412995789697004c9124aed9e8e37f481c4a97988230bc2238a42942b00b415787050b25274686d90e109563bd249dd02717c61c32296cf3f1e823c8c7a180b31e61123666f80da833b021c001921e80571a5c246899d21d600acaaf83e50c12021c4d691fd033a06a418c852c8ffb02f43fe452da84a364c2a6419d80561a5c1f2848d0c1243ac4ce89ad23fa0672246c69721d600ac04680992abe17fc2f98087000619747b4817712760d440d489d1048a45fc2c981f5060a055c242848d0a5a314c6b449d180561a5c875893b06d225e249dc65d011a02647b48087000624ec4bc89cda2fe254e5ea8dca9277008c7ad402b8d2e0f94015899d12a6182449d49538d2e00ac1f283df0c12021c4a9835100e627344cc470d942a1c324e6cd2f1b264e1a4ccc3171209254e34b899d07ca182471e819c80571a5c1f283df0c1243ac6e4808715d219742b78d6b0f0600ac8bf81f9250e24ee1bd88ed033b3e8c6aa402ba34e029402282bd055a011c1c3807312f20b3c697802b06a20c6491493ad189e0674a41402bace638f4015490586325092405d041202a3cf47358ed48e1b280c1728b4a88cf389c18f41ada4be2de2073c6b12871021e9ac808681270d7478540878126202c043879926d5024e304808681230dac57140878122202c1c280e702f606b4073821b101605ec048808701260aec15a869721d64ab41a79445259d039e04882bb01ce024c04882b5255a464440580870bba0b8462e8c4b14aa2b32073c09301220ad4956919108ce202c87580870e1a56cc1a792cf1b2e0d2c1a8854d0476177417080e71ef241742a4c2791c91039ea4185491b42039c41c952d11a63144ab28c6481cf039c59048f78696568c786488f95da2a5a386c0910242048c15d8697010e202c87580612c8e046c06b80d9056a4ab44ce93c70b1646dc1a7834906a205bc1f2807306320c5c3868bdb099e143ca41470d994a24ea2ebd54f1ca915169a4822b068d02460488fca82a3143428584b10a6502460a880910c86190440580871c5a4814aba409182a2202c048808727fa55d20a8c0730122021c049880b070a054423395b11a4236c41a5834f06a245cc4e8878305c22664627449faae2409a230c57f25b9054604892ad056e4642048cfcb08ce54dc048809307be366c32186410c6656c41f285dd010e202c0a8899d296a0d3c36e9205004a0c64a4e895312ea08b41a8897f062e27345ed84cf0a1e1c320a8c0910d16024c34286430c8256c41f280871016) (ReplayFast.packedGroup 6 0xc6418b8da300c20dac1a8800f08a2047c1f29421061a01245f6800707ca4a9c03983e32a3e3ecca6e8aeb0f2e1b1c6078a868d8f537c9864237a1ba3c542569126823f1144668811f00c20dac4bc800f08d612641868da306a20f9c48b951f1b1e275c3b8853313a2309c4c882370a16314c6e8867b19f917965eb8ef68adb4ecc6d3445180c2368c1b5800f132e0c2c00383e528420af4186804917da03f4380887d07c611c44d08f7f000e0f942f2856d1ee23a047c084510d3a3dda2f2ce7f1efa3dbc228869d1ee915b62cf80070ada17942dc85c10b7e4884793456d8b3e22b445588bb237a1b1c2b687f89343394401d803f1cca39a47388e750d4616fc13d89a09ca3168c8d5923101fa11c47288eb3131e1a748844e518b4646ac3f891bd2462509c728856d210e19ec31c487d800e0f947c68e6110fa00ec01f8e7290fb49bc5d1856b21fa21f474f4e619e3e44b4735908e807b35e401e8e609b8300ec01f8e66932f003c18680611b460af418592a7000e0dac1a88073184e0ab4155811f0e3625e4864938f09b60254a8f808b18ce4f6c6e08996823f0c340308da3001e0af461382ab055a0e1c953800706a216dc1f48fb909b602549ed811e974716fc9374b01949230d42248c5a84d319dc1348ba3173654b45804d67901635e41d78f4f1ace3ce26d1c00f00c21c0418c8da307b20f941f190711d1e41cc7a3904920ba467c58786770b7e53a43f74da39ae60c2c18b8c17101635e473b8f4d1e9e3ce46b38da29f671bc4b2293db2b622d2a6e8d11f1655049e4bc913f07d1047e221807309b6309c0458127023e1194155802d1536132c6688fb293271ddc3b886bd0e59178e7a68dfd207d0186030830d184e178c1f18061001e0af46d3907320ba3d1c3fdce8f132641422f1c061061a309c576406186a2003c186806101da1fec2f183e507c63744a6e921e8bc71fec0308351001e0c347e783e708ca487c1e794ab0bc637f486e4fcf8ff601840768351061a374490f82ed079d1fee1bd8321062e0c2c18c8edb20323d1c83a87fb2655018648b830b06f601840248ff680c3454c5a580a51f9e1ddc0304ff786320c2c18b8ff706f5249e2c089269fef0c847fb4b5b8936446a549ca9306aa2d6a8aac2e716a944be5a48b7b152219c45ac49d798ce309a251c9f313ad09ce2cd86a904e5108e80e8ed309464092097c7310127024c905400f825e108c8aa8007001e16cc897400fa2aa04bc211830d001e0f9c3de927f23ad003e0979155000e0fa42d5830d254e136c936800ea54f2704066400fa192003c6135155825e108c57685b307b244be1f283e30ace1d4a7ccc99d20613a0e52f84689cc73104521844b1885232e83a9039094e41ba211c319119604bc211830d184e0c3402483e528422fb42d9925697db2d2c8a98fcf12812cfe1768c5a95d72cfc57595011945265e7928fb28847232c097836b061a265c5f683e7023e508461382db001e108c9104bed932e232c003830d225e0fa44f1cbed123d265e4658917861a136a465c12f06d60c3446583df07ce0f944f148cb862e2bb41ec812f11960dac380830d07c603f415b82d90f6e455429689171d06265c7cc48cba54e0c3446583df07ca04bc1b589e392f2278a4cfce631cee3d3c4cf8f3c9cc737f4745887d2081278e15b8ebd2061232e1868db7061a232c4f186252b5e0fa24f1c3d915d9232e097836b244204bc3808633061a232c18c830b062e278c3db893a922f1704134891728f600ec7314fcb978a310c5f88671158d232e03283d9014a00bc023831906164cf460b880b1bfa3f2c4655349a1b637f47c4533d9e9e37f48204b6b96022e8c5cd8d2516d5204674790511db641bc4089066a63f1cb421f52ff9ea20b6a956cf431bfa40d2953c3e315d94a6e5bd8a0108962de293fd257184d497e5958b21088a2ca292bc00f0c89493e1b08ba0a46f0d0418f5229a7463da2913d5b905be2c42871d0e90956438a90fd21f1655178e81985e3243f316ca968c628bc719f42f19404a0672cac2f18b2ca06314b46fe903120663e7c81a80b31fa93d2e2908af09e5f31145b985e31885312e81e8dfd1e950ace6228ac726fe30f2097c30d025e487c1f282b311da3cbc2d5959f249e173c6338c2718a10ace186921f249e173c2e685cb07ce2f642d5959f025e0d340fc95b105b610fc5a582b31c7a103c625521fa43e0f8c09783d91c7a489685c909d0b7e222a16cd41f00c6507407682d8a447094c2c9521f825e464671e8a6c9e5f04bc1868e3d09b6409a097c30d18123cbc1bd830d23ae087c8c883e30092022c9508dd10ece03b4ad7812f0afe45ca8c8d1d706f63cbc10f808b254211943b38dd101da46428ebc30d09b62bb42d983e307b20124052806328821914312893aa32302541f49389025d45568258fa920c23f7c05990549013161c4045153802a488a8a1c4cf0996149c24b511f98c6089462a5117a28609ec893911f093a445a797c30d056e3cba8a1c2ed0fa93fde6b98ff6a23b02a46fe89d09e5f1e7c18b830b06320dec1c2832106a20f3c7e6833f067a081432285750b2a15e42d992d31fee001c26d8d2f256203b41f4812728a24eb42a18f2f19a143669c485d91a713fde7a3907520323b6c81c8c17007e4cac88e83ae9f971a8c79c4fb58932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4222066d497019909068f98acc83bb55245084191840a247a090ca77024229cc2248c7a824311142258a588187140c061411f8e4632cc86440cd8afe48843a8408b8ad24f9202fc955235500863338ae68033133c27d84ca801f07dc00781dd00420f9c00c83df07ca017c116822b0b16000c4e08b950116113c18b86d70482033420790308117017c01083e700320f945ca89c10b0a38cc066808b2366367a045c701045e305c139405f801e011401081dd147e022c02f83e70032047c09085f70e3e0bdc04a8979048a309a090c00f0042046c2d683e70032249c91c92ff184d047e00780450042077451f808b00be0f9408f871f012a367a08fc00f0236048404580210b5a07741f3801907ca011430892390b964f1c1bd8d9e80bf003c022805f0042003c1f28191147e51c44d48a9b1c2a334416c802107ce006408f42d980420f940078191147e51c44d4942484e7202c5368d7926a909a629988b92691077606b8b4a80bf048402f419183ea046c2e24021804228fc007812303ba0644003808704d250844eb419184e60f640108a3f2a3e003c09181dd04d25084238819084e7003c51f811b02420084380804505b2159c1398a3f00420b642b3951f06490b6618b8a3f0042547c045800f0236048416c83258a6612a216cc6d728e6132c54d8f351d5e2562139c16d13e6422c4d48d5300fe360c6ae8d4504e6351a15cc6d7099d09a636a826883bb003c0228063014a048408d822b1e6a00840ee8ae505710776007804500c602940ee82b9856a0b62134c6d70ea507761b580208323021c5fa40a9a0ba368c8384021801e28fc08d81210116021c2f183e307b201140398021254e02a479a8191037223b415d81dd213a3ec48568a9917420c946ad41b9870a2cd49ca4191810e4a9c06b837b278e1ddc4eb40a9947e008404580a903222aa4a0e4191801e048408d941f010e4a9c79a8b3501ae011447b87770df64b4c0a0c2b5256102a60078a3f0242046ca0f808700424a9c0458f35166a2a6c4d485e307c60f64022807306f60cf415d8d2f0ae22ec4a6e8087254e3cd41bd8dd503720d4406b80c901524a8417187830a1e332c29883b3056a264416f86c7040e33e40e840a986f60d4405490b517262a647668b9a815337540dc80c906a20c6463e81411ca2445c0544021801e28fc08d85e307c60f6402282690042381c06b8087294e1d9c3bb929f087e32f44d0402184d2312c0078a3f0236048404585e307c608ac79a89a915362cd40c888ed283a0b649108ed3204a404c3d482b90d3a16e43548f3b205a408401f80208323003c51f8121023608ac0458f35166a035c04385e307c60f640228d4b1e1a23dc2b886fb119a2ec4969888d032109a60078a3f0236048404580870bc60f8c1ec804506a20dec1c28c8701ae0aec82e8fa520e241cc42484710ed24a7c1348f46909306448db91d50b16348c4244c87801e178c1ec8a3f07c60114045822b02360dec1c28121067a080c2818cdf1762233404382bb032131f618c8e510991313e3bb92f094ef29dc651844718f9178e0078a3f0246313c92285e2989f0c5c0078a3f024649146274aa9801e0ad473042dfa4f20bb416f8aa8932326449588b9921cd2cd60a6948e8283323459a8141190d313e51f89050bc7003c09180870576178a625c38511da351a51fcc4f001d12a676d903920de3d1c2548d788bc731449568c4b0bc619dc2a24339a1ae28fc255833899231e6c64840b181622de26a0cd410b0e1e82732d0391db612a48374e6185b24e92728c3851e1a15c429744fb89f6125a670cce10996161c20184969b8330bc3ca8b5092fb25f47bc49199e42246487142418e524c14120412fac0207ac0974d9f812631426c7cd9f099d18ae313862a9603363c5804b3789122cda3dcd5f70f7136e60248cca9b4719dc8394d8fa3a6292c2238c369ad72dc45bd844914010a1614282771ef9359e2ce949299fb40d47a1906529fe3b62678cbc12485303e9988f5492fb28a48664149829225f25fad05d1f9a42d2100c43b08724ecc0f681f904012fb62678bdd8e0a132a5ebc9dd159e112c5664abb870a1bcc1024a6d9ae6359a04ec7770ed202724d0d0b520b9265e1738b46932345dc97f49558086370248ccf2117ea12a48954917840a1912456c35d06a62aea2b6c56d0d3922ae6dc8dc104611fe6281850b018e49823dcc89b0f011ea648c93b28d8f489c17695b888a314c48ef84ca861b0ab491140958de6365a030c6fb25a5003e04a806107b20f943d483e329b21144024800f061a2fb4ad894dd244a1ca467886c729e91ea604a83e308a202541ec83e500c2003c18694dd0a8a4892228c09500c20f9422887bd0e521b5ca1145458a8a493c54c454586be2f7204ac54500c202541f394d923211516030809507ce15143948701061a2bb49538007001e0af4613831d055a0bdc2dc895504a629b467894f529561ee44e7947b21b9151671e809507ce01845364095861a003c030854515da1ea448b85c90bba025404595ed0eee0af461386290556365c3fc887d85ee4c123fcc8ed142d1ea69228aec8d8f0c4c5714545861a2bb436380072b62022c04a83e900c2003c15e8c27055a319c7b4897906022b8c3d485448d8f245c576445180c235aa120c3df08e1047e1208b7280c3) (ReplayFast.packedGroup 6 0x232c3394d5d9b9a45c26adcf49145240ea6a9cf4920ee0a047124d4b9ebe4bca67ac0bf293933ae94e91969987115c8e04cc1909a44da655c257235e499264ecd9524b92ce6646844095132bcc2908a888b4b169459c44259b3a10925d3cba7069d30ce6198780991b03cc67a4c87996e4332637cbd326c1312e525918b1421304e19681ae981707ac64c46eb9816304c3758c9c9867389c33441538d6e054a27cccab09f24c8c5a14b8d9b6e510458c442d9ad62e32212c3c9085a109487f4b8d95f24afc5bd458d8b8216325b4cf0d069d2d6e66084fa969b2ffc2d3859d21d12ce605687ea963b3234637857b14c5291e6198c550892291a459cb1d11662ce25a1ccb324392cf657c852316fd10a62148b4c96733d847b54b1d9f223e147b249ef9bf638fc24e8e44885327bc253842893df2d6c8704963a4ca095a490c64f13dd22ce253849b1f0d11b658e8b43167a2ce42368b1690d72ffc490480b86ee003a3bdcf8f1bfa438231cc76f0eee1dec67546238c4621aa2f8c369001d0eb61c38469075a297a214c49d21a90eb6311842929290c565e58a49198630d20fdc3ad0c71015e02b880b010e000ca2d8c8680af202c3cc8057010e000c2f883150d0a19047d088b30e4e07ec6384961810e19ac57e8963140625845c48b8f26522da258cc73d0a190c5618a880a95ef2c6457b480b80ae557c6258b8d00ae202c150808700061904321888323f9312e6a5880b0542312c0438d030e71352e4058df096330d7c1a98b189a8f11649084895a8c2225462f4c4b85762e365c6880b90161a346434883a40a4b5a405c29904e2015c6a3816302ce312c4058c870c821a2c2d58685010e000caaf85f31106336c3c987389a8f06cc02b40c1817a030231dc63b231a134a68ec01525a1340e8d18e9690170aec64344cd899a202a67cc0870ef933760838e4291df29341b089dc80af23bc02b80870006516c4778b8c976f2ff41aa8ad2955f0d741a98aae91df015c043800311de015c18ac60b06292e9e0fc923d27a1015e5db80870006015c5d382a111da1904321920506920c0c7878ad71a0e0e146f8880b0576336c3478cf90f012ede5c68ba780ae021c001829911da0c542f985ff0d0a1a2c3208fa11106481494986b9264d257e4af8107140b37cc2568e5892bf3ab473648a59c82041c74c40578cd6015c4af8cdd1149257e5d3866b12bd229671c8fb1212642e46c488a492bf40747ce902b1e76257caa149fb940a27ac5058d2513fd015e3068057176e33748c0868d010e409c71c90a71b1204344fd4cdd856e015e02b8b8c990f0a6418a40578532015a63ed0951dca3bb47774b8d85420c521d6d1bf07592d565bc8b7f15f234945b34ae183f24f4253ec0bf0405279e6928b54914b166c45247df94fa317218ac9e7062a0fbc2899265271244fc6e2865d1a3a3da43ef81670365279e4f3831527fa4b5ca5691fd13ad279e18a93fd295a1f7e71e89d689bf132c26f87de8ce72bf45c493a10ce52756110848c918747540ce46d59a06275218ac609062a1e7404380030daa16bc2b084632abe230c0f5869911da559c78748c3862a118c3ce856f010e2e3236ac3150f3a254402b83150ac2118caaf81eb21d623b42f1834c80af0c5423183150f3a15bc2f180568bfb168c66e91aa861f2b8418744cd86ba0d7c4f34315918606cc53681fb190e173c26683150bfa096434492990daa31f2266c8c30366059c0b48ae5099935160868ee8899b17fc2664d358cba48a2266c8c30366059c64385cf14da021c4eb91fd29e6348c9c4825b07d6006c22180db057a0a943be84cd0359348e0438003061a4a62643c609190d015e13890271c723ec402b8d22990f09c446181b322ae0c4492048c38c12321a2fec5fd010e000c52b8799118643ac34c91af2b6a4fcc3934c7d8f32021c0018d2b0e4e2f044598c7d04b1348e84990bb214e04349dd4d0385ca2a2a67cc31106263ed4765830e99470c441a44c879c7a321a157c0db01760abc3184c879c72095464383e113ad321e8138087214e043439cca050e72282a63dc65d274631ea141c2770506380263ec2ad0f9531ee6cb80231ed1312e32e8f4088fb11f426549a994022de45be8d5916ea085c91f40fb81f626a25fad14d12492e8623183f2915b22b49244b93959e2cc64ee844915892b962d783b6885718b439f42ff88560bfc1f74aa9a6ea0fba36ac22d0daa0bda18ac799062907ee0f781fb036929de1ed918494db07b494747939a6a282218ad22b0de60c5439344878f26121a52cd2f71e1528fe6bc8e3493e737e46bc8e1c924b409c4928eda84ab3cb412a8f2d050613324ebcf571bfa424a4d0ce491ef2443c5298fc6932310fc07b92ce92ab3d0c710827d2045203e6f1880f204509c61388bb6919b16bc91c4849a40a0d3216ec66701f20b72405c9d506c228223efc4cb099e137442347cb8b9e1f7a17fc7811a061bfa034c01b003a53c403441c58036071417f4751ab6a46ba040c03701011bee2d686108dab18a431689bc8bc74e241f545c580fa083c3e545718d02471430d44fb842228d20b5c16b26011336711827d1e8d09c6708827089530bfc967444f8eb6345a12ac2551c0506165988257271209640c2967884e309c470143258e5a10e216cc52f25fa1332139c13b027a)) (q (ReplayFast.packedGroup 6 0x1c04c899707ba1da4a6181ab034606a400185d10c3e1dfc032802115ce381c21b82030a060b6226ec4dd1af22ae47a242d98c3e1dfc40494db0a5e0b64a8a454b8a062c62295c05b001e026c1488003132e0f7430f87690eee28dc2a583c51472008c767847f0a5528e604d8e3712fb0aac52e452b801e0a44130897d22f215640f581ed0a62139c16a84890a5525f6580897c946f265c30f94db2842016c007826100ca00846e3499780b602844cb49e9a8ca28e44f48f631d32437451b8ff493d327a465b8f8a932f0c644cb805b0146001c0d49424932f016c0078375132d27a633e8cb71e5635c479b49d1990e3de24cbc319062e016c007829100e60d4415b82d7132e5094265846b077257e45f2821119de299c23d8dd105e258ea4cbd4250bcb2f947058174877f32341df843a8a570aac71b44918a561244629961f0bc9257e0018d01077d028605087eb813e003a338c2611455155e58a8a83165619c458544dd9d6e35e476a42cd8a7a4f4a102c1071ca5016e4cb805b03870aec952405b8632070c02d860f1c21016e15d81c318120a4c13080030c66247c1228205062e133c4af84cf08860f6c166954700b6356a166c8cb059a2742102c1c3132e30241498003123e09142d59441056e09842ee863306a2143c10285530aae0c5c0288c1312be126429384dd1ae633f45ea89e9015a1faa26ec4cb08d60fac1dc87832bf2137410883d102ea107482d8a4692bf336c8ca877a89bb57e45f2888114cd08160e1899718120a4c001891f048a16aca99944110120adc2fd895f1c3a0fac8bc81ed03de45ac10283171986132c26e8c4b07a538760e18997056e30241498003123e09144af85ab2882110c2aa8e1d0a4e0c5c265846b038630240018293123e09141a894250c66107270ec0030c660c5c0288c1306ce3f2a4afc91f1812257c1f59179062e07bc668820509ba0d9c70e495f98120a4c130863308860f6c18b8c1703ee0d9c70e84d11c860b364af82cc9c873edc7fa960d218538ae7a78fad04ce38aa71fc2d7128138d626a89fa8403369c1004e1d9012491c0c84997932e38460e181f713c52eee5dd82da932f0c640e1860f03860c5c1b38997123e18842d5944110121e7c219924703ee0812705caed0ef61b0caa34e07886219a22f2c5e526a537ee26a8a2a9b8f04145154d899b8e369a3f5cd890fd63cf26c4ccb71b124e123f5c7eb1bf1378e2148ddf83ee2d0a67fc83f1ba5330eaa394249087210c7ca94911c15320e9358bd294e728ac4528a2923ca380a52ecdcd05a9145e28b8a5c94d7092401647a18f423b7228bca730a2e29aa4f3cb4716f2279c57a4c6d9e4635e47cf4bd59faa32dc79842d3a0be3a940838e4a83870b4c0e18db7043a0fcc1f7845726ea4cca27cccb309f110b64a0842d16f6193c5a44bbb97aa4b620e1c31903852e2e82490710d56388a02dc9e91ae60c2c02d8ed51e7a31b480a405b862e0c2c99e8dfd1cee33fc79c8eb700b63cfa0e1c2d31bc60adc16981c3062e0a745c582d505ae377c0fc87771775312e00e914283870c5ca1281c309b51e866fa81071cdd070e0e18c82883b374417882cd989627c20bac175149d070e18b9425056e091c12482bb05a60d441ba83171c0e15dc0289297048e092411d8809167618cc1f78cc307e60ee422185411bf6070c1fa949d2cda4f0c16680230eee191c3b8841d0f4244747084dfb899611ec2358dfa838708ec0e18cd11c2331a45638d3d188928c669e8c1505e228c2700cadf05e22782612cca705e229e220eccd10a12139c6348b1d0a1e05bc20e881f94c20bc4645441d8f0a1b8c19a8823103e219c464841d281a30920e1c0511c0200b46e684950386031a703c2bb062e01444048db705a60d44a99819b1ed207d40fc93071c0311ac11d8cc3091215046fdc2f11ba137b610f929c9bc711941f94ddf8f360dacb0b9290922f154c48b4cc399860fca6ead2bb22f136260848e1c893b40dc820849d2075360e40f88c9188e306cade8c429ac7358c6c18f6321c23fd424790c69b0732dc1d78f732ada3cda6b1cebb196e3bd26a9c037008237b2169c2b705a5327664e946699072b6c1f74c69944e0bc46024afda07232dc7a342d385760b4a56dd15d2711296e5e582e718b503de21d843901ee3832501c27b050e377a4f4ce77196e3a2a4c0c24705391de66a98d5a8ce72b6c4f4857b15e10cf66348a5b0af6320a169cafd14060b4c18b83510a660c641ba94210ce60dd419e467397a60b5c1f984430ce617944c082df0ef21b1a57ec2d3062e4d2c4cbc533084b4474134433f9e26481c89142d3862e0b4c14e8b3b2582014414e82490632133c265852f1b3a3694a318dcd0ff10b4e5018b3b0c660c5c1698bd3067e2bf418c836b0572132c212812d088644ba212c0511ac6109219fcbd30c660dec185831906560fbca128b6b1b6e2dfc69c89810d8e34944cb42d385a60cf61b5926a85a70c5c18c84cb099e0144501947316761e7c1bd833d067e08140a982d31b3a14bc6d28f5f24ca1fe2169c79f04420b4c5c5c94128490b4e9d682d295fb08d416b4a0386e62bf418b92d925e60c641b4926b17a60b545018941182d2bf618b805125b24bcc9018b3b06324784265842587e60fbc212846894072e3c5c48b8b1406379457e46738a66) (q (ReplayFast.packedGroup 6 0x279a459cb3d1171221e1ed844090474e7c91c82708c4b24c41f945418a824dbca9d93710ede1ddc3128607252520364598dbd04621fd43da808513de393a403d20513a51aae1558a6a8ce72b841a344f9896a13e22cacaa90369155e1f1928503650cb691981b301320cb22a0d36f048e0aac14c834d01363c321e5c3cb09c5146663184491875129622b823e885b293c1788c6280cb12940178375004201942d989e303de0f841eb960100b6353a032c4a5005e17441b58375000600842d9863306a250843db8db700ca21ec5e9851920ba4a6cb0081ed22d610b228cc3d50e0214465c58f46894b00842d9802f00060dd41b5894100cb19146db8809048a59d40cd402f804200bc25283d907c60adc03280030b660da43228db70f6e48841228941127500be15b84a500ca0c5c01085b306d219144048db72a663024310802f18121edc00185b325b2480c8b89113128209645e9851122d6417494d821d27b1144696c8cb10f6e16cc2ca821d27fe06bc37f8177122e286a208c02302ae120c20844ef83ea4f0c21d44e587c60f8414e44a586e6019207bd175271203da24acc8d0e5a45aa236c4390876019caf7441d8732016486941c599b614440ea406580ca3024032829304c2008418b83d707c21edc0e2905d1db641247d28f4720a2502416ccd491af5071601080650b6619141498003048a57e401085b30c8a0a4c001824517ca0d9c3318a2c826b07dc4ea406580ca0dec190800f062e04d415d830b1bba05d67a390711c460a0416c413589b601961b380210b66191431281c5053a0f641f187b700e604d40178065083a24ec0ba8be52bf21e147ad8a66883b10742588e8c883b138c27287672a0d019602d806520b90b6683a8edb1e8e288480c41c586ce0aec16c8291005e04d4a3383f1088600841da823b062e16cc31983511b6e097c0e284c908d610748378edb1d1e072c2ab441d80062f94afc8a2d27ae208c44393e714ce350c20e41c5803a08ec03f85270aaa071216cc367005e0084148813528ce0ed42d983f11b6e54cc3db825f003a203209ac0210b66000c09a82450c8904d609a80210b660afc18b82b7252e54ccb36943a826b0924125829104c20aec0178317000600842d982b710121914a9987b70336184c0fc81f5057e12641da8f69026a4c1c25896771a720b646ee846d092a201c40187d10fda08c475d94331cf9125615488d5015a3a82236ce1720163a1c79b8ffd020e0bea16cc2bf03ab448c7c48f132012123c880402f805e0da40ea4205843a06ba0eac02f03aa00842d983b700920054008831700061edc3228db71012188412e82451282062c9018205092a486c0a8821d27fd08161028f46805f075401085b3076e012401780111b6e0b6412d8bd312820dec1908f4704621fb48a5833d9f4a41c46eb8e2285b3075401083170b66191431282bf0f6e136ca1d41d586e60752102cedb20ea238c83341099c4a042474841d5804216cc1db8049053a08ec008831706a20d9c6db825f03aa16cc1db804926ca336c2a041d5a6ca16cc32286251b6e20240cd81f903da07d494b82bf0f6e0edc0248015000618cc1ea8ceb03aa125490d84ed1e2213a428786dd287608147008c6902e2360c19a4205857e081416c846d15a2057419e446d8d86441c7ae900e867b27dc5a0857b16650b666f98f151e323c0475d86c30d5508166128a310ce507560018633171a1394298855d0f060754833905120de13bc76d41d58a6211b419e8e01163a1ccc1088b230a36075410282d888db12942a0846d0a46146462c446d85e211b2252cf132246129488a480d80060f5459c84689017336c39c451784923da2288c5110a2d1dfe630857b187116561ea918489233da412f405b80062024a2083251601008601085ab00b60a5c2e88c06886f2d345ff8f6b0b323d9a1d6c1f71535008621b861f0efe1dc43b4877700b6028401083511b6e2024a6d8595075a20348b9880b035206ac051934316c6133c1f489410886467421795230921202e02d83ad086e165400782610c3e536ca10810511962bf21d6c595086e1da402d80a10006008440581a30356023404c8b63075a0fa2405c4370b2a016c0508021001e0a44333876907d211a4470855c8b2b10dc30f94db2842016c2ca8437014606a430f94db0142136ca1247f9988a2b1c3318bf08b2b10dc30f8db700b6003c148802107d2467415d805b004210dc30f8db729b654cc2ca82b7101612641f4800f0136023c13080a1062e1fe422b8669057e00f66b189cf007a3d8a3fcc771000611a4297842f0ff1202e1f4800f01360a443bb80a10006202c22b866905aa03c49ed826106a20d9c515877b232a0bc43758c4318c22cacae38c629017098423486671b8d10de02d84370ba30dd4405452b991a10fa21bcdb700b6028421b81a9011a028c15b83690632097471f9424886f0c6402d800f06ce0c5c148802107d2110c05080730c660d4415b82d70a5611ac21b9425099e0fa4221863317ca57e451693cb2266149c20e4437886e305c7e5443797ca05d4aa386c30f0a10da295c4cb19a23f2a21bcbe52bf228b410886e302e2456a16ccd1714c501968998be52bf24f2c516402180b6028402d899707ba1da429581a92986028c0038021078a187ca6d8b0119f9008602d852b0146) (ReplayFast.packedGroup 6 0x3c9cf800313ee042623183ce80cb05d418c800300ca17cc7d086850d161a3408482bb056e18cc18b955f03160da43e59181084a0ce41f284dd03ee32ca26ec53319a222e43868d7309ba40ea212d55f084a0f945ea91e0884b557c19cccdb1c69019618c806506320adc0848641084a36c4aaf83170bb20ce415f865d25324a5cb3981f50a161ade48981d48673042419c83692abe0d44a0e8fcd0a9917660848339013202340d181ab06160da418b82b70c82000c2128db12abe14bc2998503082217649be8ccf1aba4b122ecc30b062e36c46908d5f07b212c45ff44118a6610446cc433982120da415d84252abe0d441f8913f06711096343868f0212557c15b831706d217641f186b723c2109235bc52f28c64a34356c77d28491766084831708b2110caaf8351056e4b6494c854d17a60b4e11d87370629094e5e9854c834f45340324109821205d618c80648213000c0848319175d042632081090b660aec15b863300060dec1c2920502ea17cc346868b0d0a26d41eb8fa10e7a1ab45938cb3034e29942b094d703d607b494392991b9e096c55480530efa3b6c83a8f4720a23a3c13985a7004d069e007852f12260b4c70289fa82eb069c5328174838b1974706417584a60c641858317034e0dec084800f06a20aec0ba880b04a60aec1a8800f02120dec0d3831706160c640ba85b3056e19043a98003240a2f4c86c8adb0bb258a415f865d2ce63e8484c81c482eb377419083d5048205d453190f484a7069c53283cf06a204241bd81a7062e0c2c18c82530c8216cc00782b700062f4c1f88d9521b1094e1c283210c8216cc00782bb056e000c221868f0d0e4a4c2648cb31f4247dc1e78ddd02ea1cdc1758a18834f042400185b30c820dec9028253076e14cc00881e50d36160432e825b001e2ed40d3448b93d65404505425386f60424258918f097a16cc007835105760adc001830b1a2a1a6c12983f121b20ce65e9880a84a712f425885b30006345434d852f29ae0c8432082bb056e1a3c949873d23ee003c6ee800f0efa05d2084c021001e0aec15b8003062e0c2c18c80510212197494c8d5d03ea07e40ab8baf056e00848c0929901ea2e6494b865d070e0dec1298fa10d6e32cc24589b50d1e4d3a084cba706320c2c18b8021001e0aec31981090c122cdc29987a082132e9c18c830b062e00843208643001e0aec319800306f60e149028c4b1232280c346868b0d0a26d4659873b06721c3467e933d232a2c8c61f8c470a360422501c00f14ca1e8248cc2bb0c66000c7d081e50be61e863bc89191dc6280c3d0477991721c343bc4c4b8006190c3209205070a14cc298846303ca1cec62541e588c61e743218fa10be607925d3c3190042000c5d78319062e133c00180210c8619041bd9205070a0c641858317001e2e9c2c08a310f3a118c1f9868526152e9e00180210c8619041bd92050616003c15d82b71f423c3c2f9869b1a2e36fc6098ba69a2f0c6418b84ca99df55741db4ceb85460a6c0478e2704bd0d2e379834a99bb17ec661c24b05352efe00788ed1e763e748158e1b101e2efa643cacf05e22772634c3e107c60a8a62cc29b07ce0a62487cd550fbe243c9a44c4b936a0fca609c5f30bb20fba608c60d0a260a72603c1f727353006a21824f2af12ffe35e802a821f08549f8810e97bb254c94c4bd597ba14ca0d3c4630d3633141f841a1834e012c0d0848c914b229481c4b619a36015a2f3c6430c8218e40f481eb03da48d48fd8fa1213236442f34b3d94c641ba51bc34104051e8629989fb0f4222e408489608f432cf47718b610f4212b451b4241a8c20902531ce53020e3a9a44dc24f11352946172954891371a3c34384592526294444d8a62946314bc3828fa685a70b4c084ca3102112d0e5a186b724aa3e825c5cd211b622ba45c544a1a0d2128483c45a5801e024c2d24baf8c8619049714a798de656d447b80231ab928f61678bae93ef190c32086091f7251ba4ddca3d14f228744fb873513752e862d98d7f076e02640d94b8d9f721cac2fb901697170fb49c4805696d70f6c7414b639a5a3c225afc4bd1ad92d362ce946b0bd52ce6307872881f7100407d816c84df0d84600400984de00224afd45d12bd11b652f846c966f18245d0409586d6025237cc9c125fd0f2e37c83ca82a718840a94b3383022cda52bc58514ad09164e082448be30d9c2f849b3845e451a4a6c003010e25324cac003010e265249ec003010e24f24c5c003010e26ca4b5c003010e25aa3c4c1f9241d1b9e3c486e6887b1cf421e45e78af2262a1ccc3990bcd0fee3bb83fa95cf4f24a304ae18e7a444a55cd3bd0d2d2aa61158f1c94a308bc8e348a9938235d2325cc1116bd1926324864b113d1e9645487a514a129f62fd859289d3343415183db09d124c69028930892b125448e4a778ed235721e4c3c90a5529ae8678a291ef5298e902834a946f337474d47a588961e92518c10d021637a22d2d01d1d123f4c70d902f0b4a408a4f7ccb113dd0d2e570834a9443000c6798a76902b2dc45bd857b14010b7640a82dc9437188c8f58c4893df480c1f793ff25bd188e3118a7d1891279e1238d0693c7160437b95b4939f37344cbcf5122e124c657089d292434e8c1288777294d245e04c808d005918e63b3863891c32de44fd8b6b1242)))) (q (q (ReplayFast.packedGroup 6 0x5c1b98367062e0d443068643007a00ac04e84e502eb14cc0ba409d99de4b52015c003007a3e84343868f08b2118c2218319062e005c01584e517d900ae1a8823b00fe32cc264850f005500f62318319002e0dcc18b83510c1a0aec01e8533013a13940bac26904820cfa04ec37306a20a4456d80658a66090402fcb3d21e900f62dc801708c611642218319062e1834335826105760adc24c806509ca133c6d28437284a3e6c01e8e850bd222bc458884b0fee21ac02f8f6280cb0d44169402ba5520c5200bc01700ca00ac00783e507ce0f7c04e86090bee583c2d5880900b64ab44a089530335027600b802b001e0274aaf8c08813b005c01585ab00ca18cc60486410be61a2c342809d16a9049e0fb8c70813b000c007859304d62c9c9a094748057019409380170056182415b809d2c0207b43cd887702ea0b544a081eb0e6209c42d5944103de583c15d95330322129438c85a529ae41744928b31153105d630485ab123e54cc55d87ca824f049c00b802b0bee182404e8065123e1884404929b0b5654cca2082bb056e18cc24583390b5608ec3e5807f137a05d400892cf057e066c0fc8ae30622131a0bac7cb14f20c441808d5d259e25040298f431c42419449293f8824f005c0158609013a16ac03282710212510407b8b008213255414188f08057000c15b8065002e0424093809d05763024015848b03ca1584476814b83d6559a093c01700ca0adc0018127005706cc0b485ab18122e8432085f30d0a00ac02b412780060adc0328017079e04262d5882304e219042f986850057164c01586f70f95027600b809d0d1a16ac03282b70c66247ca20953302121e6c2528abb0f9609c440a402b80561f2c8b881f92acd042600b83e10d1a16ac404944116d628844a081f503da07fc2548dfa813b005c3468c088057575c8d740178212005c015809d001e049cb07929b00ca159c5d0817482130194015809d001e5364906942b011a005c15b8cbd19e21e6c0a581091b6e2c0494b92d2821304241428c0e821341847a1827f204500ae093809d001e0424a618767043a47b43b4801700ca0aec15b8003101236dc9108cbd05ae00ac18e83f9065900ae4a0802a8213049c04e801700ca0adc3198809060a32f494d81750b6610340844305802e36dc404809d001e023403282b704b64a5c4a9888d160205d61f480072559049e0a58017024d052e0328cbd013a003c00b82b7029608746db922125a647b44a9877722e1052e04e800f011a019465e8017056e36dc234929704b502760ba809d00ca06cc1f9816917410276032939f002e0aec15b8633060a1afc189831d02ea0fc41f983b91a361edc21284dd013a052c16b94f52492492c4a08787124a15c45478a7b15162a3454987e91bca06ec39a864f01be209425283c517211096407842489bb1edc03282bb056e000c9a5848b076a13722e9c9251521137633988ec884b27ac50589ff04161cd487241278c66109409344cd87aa43d2182c01700ca0aec0ba8729273e0c12245c80f14010c1666d84cd060905d6032939f002e18cc0ba842588ae2052182cdb7047238e485e8a171a063d5c322859928f2281c4818a0b11fe282430987ed0bbe4d120bac065273e049e2218017056e18cc234929702132504470402b93f22df200bc6410c86019415b8003002e0c4c18e81092abe4d040938db10366023404c8bdd283a32f401586d10d5e14cc5d08753226a001c489961f16e500ae0328cbd1a42000c7d0802b078e001c6ac905c824f019400b83130c82190c00181092682557c18e82b70c6606cc1f18bdd12c632f45aa4109802e0c4c03282bb0006003c9cf81091a4236c409383cf03ca1a6c57486d113c6174c4768bbf101e1b54245870c824f1b3c55c410980ca003c9cf86410006118c8a883ce802f19043218065056e000c00b955f02120c440b493411afe14cc0ba8305024e1d4c65e800711962dca182cb6107d905d600b955f021205a42998d7f00ca1904321800306224d040b18167056e110c34786871aba05d41ee941d19c632f46f1896082eb005c0848167056e058c3438d5d0d1e557c0b485331afe0194320864300060c449a0818b05764e7c02b87790476095c9f0807f00a62d0c4064109802e557c001806513ee190432182bb056e18cc18f81091a4206cc046809917ba05d4182817b110647b41808d9712ca4e240f481ed018e14ac1fa8d592b6e2e145818b9d16a621945d243058c660adc0328643000627dc00b8109063e557c0d9817517ba02640468d210316510ca0e89fb084a0f641db802b09920c14297802d09ba16042a584051ab113764ae95b70e2d109626584dc82eb2f74aaf831f03660264046818b000632f49be938904ae0fa43a983010a5605d421282eb13f246e2212c77d13f2266c4ae84b120bd05d60ba95a7137505d63be89f88213019418f80172abe000c3208643056e110c347868703660f8c1ee8bdd19c63ed4084896123c205243d3852f28c64a4c1844109863e3ed41358cbd1396258c3c083011d9609a200bc00300ca27dc007939f02ea0c440848d211b620f3c5c581e5002e1af2084c065001e4e7c084417580ca003c9cf800313ee0aec18f82f502ea34846d883cf03ca1a6c57483030ba623b45df880f0daa27ac50589ff141220b44fe417580ca) (q (ReplayFast.packedGroup 6 0x6430794d92bfe1edc39482a3013625b443b85b304c20aec8a6805b16c501fe0158019002e0dd4634402b802e00643078261056e00ac2d8807f004236dca9982a3013602741f480ad252e34e46ae8ca9166618bc5808529122629aa056c02b003201fc2d880170c1e008414d82a3013651046db82bb056e000c96a83130695027600b80190c1e01fc01082a307ba00aca6d85b12a660a6c04d80a3011e01cc30994411b6e202435f870104c20aec15b86330006159c18e83130696097c24882bf252e207423481f503da07e43cd8845195215740ab86dd0a1e14c423584ed013a2edc3a688e50fae221405693b7042213640cb8b2502ba30f2056cac5159e15ec4ee409d813a22ac7998f5d1ea502763f687ef1006214404e88d5055202b4749409d9fce3f94a148fec80ff005c00c80030c82183c8a8803d802e0dd400c402fac822922015c017003200ac0108b38805700640018bae803303ec18e803d00561edc00c82bb10124d2c5af84b71021006600b801901f600acad5934a803303ec189831d002e00bc03f802b0f6e006413082bb056e000c4048db726962d7c24c83b5096e042c04e85b1115245144e7410b82163b9a07dc2b70576005c130802b007a1edc01793af01f6006482e8fdb1d1e41d47a390512092169c01d8417198103ee017803d01f6005cad58ba081f700bc01580fb056e0aec00b8261005e006401e93af0216052a0c8c1210d861e92085ce971eae3fac0858aa682973fa47aa8e9521362a9c01d880f07ca56dc5d190aa82930f94ae0403d802e0984515802f003200ac00b82bb056e000c01e807f805600bc03f80fb802e000c07d407f805e005c1308d54807b028c0d9920114da556c14c83eb02c6059c2d5806f005a5104063402f805600ba00cc019063a005c0158019007a316411d807f056e000c4048149014648040b1814b06da08740b382a3262216ac4e7414982920064015803d002e31a41308003032215049a88d5483231794515414b9012005c0518a6d02960a8a0a4c14908ae00640b48499002e00ac01e8c6918b20aec31982611aaa1dec4778a730efe0a543858f9a81f703ec9a84149803200ac00b803d18d2110c15b814908d1052e75e8a2082934a5c0b4849904c22bf489995f928be2f9201ec1a7004100660158019269600ac00b802f156a00ac0178017093231a41308003145600f4a4c80fb8a820276afc836117c9006600b802b005e316411d8c69057618cc001831f0032027422b8809029217741ed83e700a203ec7da8b1d002e2ad40019425103e3804aa3878511e615045f84149863e2ad400182a300e6026c1ee80fb1f6a0aca07dc31f1a5e510ca36802320f9027600c8017005600bc55a8c6918b20adc4048db708d24a5c18f823b00fe088404e962908ce31aa04ecfb504d10066015802f063e005c62c823b00fe31a4ad584cb099e1e9c0a4815328860d0c1a084e9228600643cf822108d21e042178202805f0c64017402b802e183415b800300560a8c051809b01f634846d8809d0cba4a6466e8d5d03ea07e47d0940b02ca128a04ec0170c1a03ec6d88d2100560a6c151809b0146023c03986410c8618cc001809d076e052c34d879d03ca191c69f95ef0606559c2518d51137e07ac18f855f0d7e1abc2878c5111de0acc8358215032231944d58c2283230d843c8870715a6568455e417583764b820a5c0170c1a00ac151809b0c8602741db80fb1a42028c047829b0c82098415d82b7000614cc3a99467137e365c498925d080a243a04ec0170c1a00ac151808f0536000c04e869b03ca15840a595ee813b005c30680fb1b62348401582a30136028c047829b0c82190c15d82b70006088404e81750cb624041e881911b2e066c01189130a560f649a44191847601fca33846d09de14ac0c88a1a82eb027400b860d00560a8c04d829b0c82190c15d82b7000605d400b860d00560a6c15180a301f6023c15d81c0813b005c306802b0546028c11080fb1b62348414d809b011e190432182bb056e000c63c8503013a066c0e0c25f0b724d44445419b9b2e1014498409d993a0fa49e293c129ae054404e831e8323120c2844175900e093c49881f31f424684205409d847601fc67a8a37013903ee00b860d00560a8c04d82b70006118c22c8c690d0e03ec66e966d1aba3e840e0852f12264d2207dc0170c1a00ac15180a308c6088400186430536026c15b86410576226c3478c6908b208ec03f808f04be33ac2c0873f0a0605d436d853301f60c7ca368c010046343c49c4175893200f204eccf5081e008c534403da6a25262015c0170c1a190c15b8003062e0c2c18c802b1a4236c401e82bf0cba460494c929715d259b412581f51f4228c478886b6807b00ac18c830b002e183432182bb056e000c8b7829d013600f434d85612d1a196c32c8d150bce4d3c2589434807b005c306802b22de0a7404d831906e60c5c1a88643007a0edc0ba403d802e00ac8b7831906160dcc1b383170442005c306829d011e36c4690864305760adc00181f7007a3e8451886bd0f12133c240862307b2244c49d961d03a900f624c860d1a42098432c85db27620f1ca1289d114a227a2015c319002e0c5c32182b70006118c22c868f0d0e00ac15f838723024a64b36824b03ea3e846598b190a5e1ada015c4630632) (ReplayFast.packedGroup 6 0xa20bbc261013903a683a8f471c4637fc7d24029805205dc09683e104c20a4c04380fd004206dc0744177857600a41498177036e098407e80e8850b1224298417785260ad49d282bb01b2181c1ba83670bba027c04380fd07c20f5c1db935d2b6605dc4d08071020a11c41798f35260e12c4171828501c90bce04f808712ea2614806867b129a24f4542899485c3087c077845f02610b4e62182e7178900a61858028850b25ec33186051751080e2d9802081d303a45148fb70ed63902074cf631e5653b4701402980520a74074916e839b12c41db40e9825a0ad406b82bb053a08acad9935d261e0d4415f91e90496092407492b1252e00b433095f708220734489820320f23b747a48fdd091e414a101d1e925621ddc11583f11a7203ec489809f010e53749048aeb29c9017e1738bd0805300a415d80870042080c2d99393053a11943228adb0f6e18840a8805e840716cc092c08724ad047689282031d5100a62328029024a047414e822b01fa0a141248f3515362cd415a80e925621ddc6da86bd039a36647a88913099a16da142c29d15b600a41ba8367024a0474221826106a203f4170805326be03f49b1828505a62c3c11987b30fde39544a18e4685a70b4c9b142e1813e25fc11580fd1e6a097c54d85b907964d7c04380fd050a4d8c3758b0f05a608cc3f788510bd21cdc1e68ca085a73e2c75d8f6d234a380a074c7710281019633c82f2805303a414e82bd05a20ab494e821f04964e4c1158351013e116cb398065055a092c124822b07aa0f4c02885b70c7200a4355406587de017c032951b15c10a169b19519295619e43d7828380b243da074c29d06ce4e4c15e8da70506087c0948c6b01d21182141c29d15b60a0c07e936320a23a3c4c78f4685070d44221828280bf14bc489805e8507021c39b8a5a84874fbc55f421b964e10ac3c041b585820174121417988b655a20bbce231e8e3e945299072823705dc6ed4061868e0184977409f813e05e408d95ea82f3086c08d83171a6d046e0fb809f02f22164536821b036a05dc141817b02364a548488f3504e2256208dc45b02f229b4900811b0366059c42c821b036a05dc2ca85851e6a352a141d2f52ba23cd20bcc28307c605e2101c2851f1505e60bc8317240505e6141811b062e4b6208dc11b0436080c979817702f2036479a857d076d0ace19593ed07a50a164c791028507021c1b9821b013e116c1bb828301ae036418b90d10b0a2e544f74283813e51a20ffc5a303fd09ae59582e7161509a6249831e849f4c7415141d597e20d5c62241b78b5206da08dc09f023506be17083d2823705a48b6811a8347563c86e411b82d2046c04f81b2823705a408d4081810200dc669411b849e035c06481d5043633ec0d781a30236080c18c91e11c2a53c426541af843634dc18c837306ee086c9ff81d5049e032467d80d901ae021c08e81af21a2478470a81790b1e2e541348ecb05fd09a62a9879e834f4aac0d3424f813e093a129c0210579075604f81d483df313caba41d5849e086c0ea81b502f205dc0f980871e6a162c2be95b32a2e06cc1f084650aae46dc0ac84b90a0e07ba127c21b074a07560b481d483df08ac14e8bd312d225ac49f90b503dd08865dc942d0bad07fe0ff8f930b3e3e520ffc59d0b32165c7cb41ef890e259a0f2cc5d1b4230d20d3caff169e069c5cd41dd9e6a52320eac21b013e06bc0bc8177010e0ddc1b981dd03aa3cd45ca8eae83bb0dcc10d809f035e05e40bb81d512b23cd20eac09f1f5d0706b0b850a834f193c538419b8cda54420cbc1f902ae32320a5c99d0bc5042e3ac84fe818b005c34b40bd922614bc5f04069862e01a41b4955f0216000c00b80bd0d2e17fc2f98dc90996133c0a5808d013203146cc8a148297557c15280170d2e18342ee8da91b9212641a892d907d644fc8bf8da7086621bc3be89a917064174636823d03b9031691680c5029501a600b80bd0d2e18346d4837b02160ad41c286970c1a003c1f585ff1b9243ac2678051032e369403441978ac22ba40f593dc80d3132c267800304421c146ce84df00d21252085c017017a0af40648cfb032e042c0d581a3008a1232085c017017a042c15e41978d2e1834007810b82160faa0a5c4850059042e34b85ff0be637242658d0128ba042c23e847b078a230a085c697099e247466291832d3233843ce810a817b02f41b4837306ee052c23184cf09962f542978d9d28c611ec0cb83e70d121a449238cb10f01065e00b80030eda065c04687fd013200b20cbd2d90a2645fc35640bd8296118c22184cb099e4eb415a852f1b3a11ec05e860d0c120f9c1bd80511a6a1ab205ec2211b3a0c2c00b93fd0eda22fc0cb85f1001e38dc05e8a68832f005c9fe8c110a260dec63793270ef9052e00b814b08c6133c28784cb057a032418593ad19f614bc23d810b032e4cec1b4819b0a6a06ac0d180b50405066e231844306a2320c9548b78832f51746808463032e0d9c6088189008a27520cbc46306a2003c2898252821717cc2ff810a8297363c22c869d23aa0af2085cbd50a5e518c0ce40b195222dd40588b7c81f7008c23f8ece815b091c9c7409d982e2bf204dc415089901fe687850680b7129c24d906c807b06a4007402b9e22244c5f04019802200741e44017802e00ac01e93af00fe))) (q (ReplayFast.packedGroup 6 0x744a8f81410a1e021c35b80d701b20324169818f00be06b42ae809f03a227044bf84370a5e14cc355844300321b5495882a52706593a00cc0a126ba035c4e085810b0e15e4376873b09021b3458c86bd236e26243d48019060d050604386b701ae0364169805f035a15740e886d3086e139c35581410cce42d41d282ed243d050602f81410d6d1b5633090c88d57082c04f805f138236b49548891113a024c414883f1e1a1aaa369d2a303a11ade04382d30142017c0d6855d013e07442028ded291a110c4bf843709ce153c448889d105220fc355c09f010e0e441a8809315c60bd49f7964e89cf10dc0d6852105a506b60d68af8886f2cfc5bc42d398c60bb45bf41d196fa07441694285965a308c63289b9136e4ca20c7c18f16fa0a14169c2eb14990a160c78b7d03a3021c1768c60835b0bb4595418f835a063c04f800f044106b60c7951f031e027c548805f15f2081c5bf808716f214840d6866703a242d45b98dad02ba224c3ee8235a4a22d9a0d6cb7f00be2be45bc8521010e2dec3c392b1054a2d9c0d6867b2bc1074611a805e831f136c02f87990cba10da02fc18f005f00bc02f8c62831f00bc0e88a5b031e215414283612a5a09aa0e8c02f2c4611940179623031e2154050812d01920a14108826b0b12578c41e82d30fc20b8c287852703a206f462a82e717910a160179623013e582207dc0fb050a139a34dc0a12549070e05081c2884f005cae2402f810e00bc21386ab0b4b1834b1a442795460b944ee402f810e063c355860d002e571434b802f0886517c2134537810e183400b93fc858750f4992418f8d560dd434d82e71316063c1618b2a831f1a6c173898b0d56063c2d29623013e2b3a0c7c69b05ca1aac173898b06ea063ca3f82c38c16236a0c7c69b0d6e082c35582e7010e063ca3b8839107a20d441088290a6e2fe40b88c2103764c9416082c3066a1d840f3453786ea1bcc29b8c20831f1a6c17386ab010e1adc105837506aa2fe4379818f14b656a4621815d0a46308492887db0a6f20a40dd932527de1cd416182f526f246b429d8c4c831f0b9c10585370a42496c448889310521f74369818f184206eca2493248da71484105925118411ade34d82e705ca1ab6527808718c51a6e355869b1236588a355ccf9184d1a6e4ba85a48d33196c2d4468f8d2e2c02346c65b27662642345c2bf11a90026401914b001113ce1788db2827b146c39981bd041620f43f08833039e074496384f3027a1efa2e3ccf32105123674e8f56873307dc026848c8453386c811902d20263e74817901f20422b0411486a30b8e167c1cc46878b46167483d4685a3a24ad2339c65d286119b663f884e84df09bc5598ad88cb318640fd46498b9e1d42322c22b1e1e19744f18d048c87323421d464180d211a231ccbbb06f518be1058d328c4707dc24640a58142029217fc05905fd0e6620b861707311116222887887db4e2496783ec86b30d6411e828c8c0b0dac39845e99c36407480f902b1b0e01642df94b68bcf1604a79825c89ef13dc25883b7002600546a045e5ab0a107e0a3841f1a01178ea1b886c88670f1c93d43c9842210ca07dc01501f5007e00f83c88bb707dc45b44618f3a11822ecc4591361109632e842480cf019c51e42038c86080a2ebc25d0b0208ac2ba899704ad16e629b86e68b43098441143bf808a0efa0fdc5a103f50f2600883c8861b27044e7422d845a0c322dbc521080f36b42038831112618cc15287dd172e0af22d4c49d0d31169647d860b06ea52b22cac21d2b49163e3038a7c8b17080c322458581da1be22bec36112f515c60768d308abf098400743cd8da6180c3944161813e0f3209cc1391a1605822aec7950f16318a2abd1a11391152e05080168a83004c05d854a8883264c2204535a4ba0d221a3c183068d144e94b80a32392497448e82a08a0f07dc77944ff852e003a1e3c0ed078d13be3ce927c805300a415144e99c7242e47d88c932125139605084df83ee00a226ec30313c513661d290b4899b1e441af82eb299d131e2058b20894f1e541ab86e3282a374a252c913194912860e684b11a39127604380168937266c1af8d58892b41442d187ce892709e43d9427d8b4e00d413e91368923359c65d448b821a1eca243c59d131a42da196c059065912164a982da88ff458c5a5447da9c2271c3f785691a75101e39a840688ef221c8b5446d8f221c3a02dc49d00b61282233c29b001d107e0a292b6807700ec01a8de088230984007939e87ef169ca26913681c704f401985bf22ca21d4324889f291211dc1fb80e3083d07c60f896488817102c2084069810e01a2230c45d2305117e17e87bd1f7111365e0935a812f025c6e64437802e1a520f1c1e3229110ce176835d072910be10886e106c235f2215c6f310891096306869a8823115c1e283d1268e10fa206c36116b5102e22b83c50ed23752202c09f26120f36007812c878f027c0078130875732dc72043a5813e021c1ae80e487170e2c6d9438785ce276c1d5438585ce0eac46392ae836b171c0da434b852200f219fd5191c450ce6293847b202215743b795308363486c90e814f03610cb601a93f6862b288c4ee866314990c1680d8e1905023ce20cbc1f5032d054e267815309950bfe041921728f90bce23d8912836f313c1a74029862e) (q (ReplayFast.packedGroup 6 0xde2ce858c803304440a080f5006e021c2ae805f037207440fa8207037600645fe8bfb276e2fcc39a85890a761b8441e883503ce506c41480dc8033050401b808701ea06e40e881f5040e157400c805f048e07ec414883507220d44467808883f700dc02f8019048e319c3bb93a5054a074404380f5028206e40fa81bb06fa0bd41b3834883eb157400c805f16562cbc58a8b2d164a08440568361185214ec3708b2127a620d20e8c1b9028200dc00c805f03a2091c9d28c67184630749bf807306ce24a20e8c0f517d506e607a81b90032017c28b8bea837307d40a081b901ea00dc043855d0032017c0e8821107222c5441a8247065620a41bf93a483a307d40a081b901ea074401b41f581ea006402f851717f9074600c805f28ee20f441a889910524c9415293a5048e2fec36c958d17ed06e600c805f06a2279c72f414181ea00dc043855d013e006402f8a83159e2ac456980ad048e06e456293a515a214f432682a5157a1cd49928829105620d447594770dc20d444f38ac881eb00dc04f80f51506082c56980870aba006455e814112362b420a0c087013e2b3c19086e3144a050441a9396828320a404f805f264a0a9494b92b1158a191caec4111806e246c00c40f580be04441568019006e0d54043855d04220e4441c88210fae03d40b889c106ea0504633823b04960cc417b82f5063e05644274141814224a2088c05f003200dc07a92b1274a0504a5c8125022105061aa8037010e157410883911072208402f93a504760cc417a801904924ac433086650ee203b40b8967f01ea027c4e080d901ae0dd4a5c91f90ae205ac25140f586aa084401b80870aba017c1c8883d106a226441480f5271e4e9463382a50c8e050437181d103ea2c6caec8b2083eb006402f86d9264a563460f41d1810e006402f8c3b18c61114ac681d082832cb46329325184503d61aa803702e2021c2ae8211072220e44108837119220f43f08835047634f419a8b2d18ca1d7c4dc805f00320afc61185b92b1a317201bc0f5006e157421682850282006402f837306ea321c0fd8a23149a162469e883504764e3c0fa41fb806e00640a08373190e0dd407a843705e20e920faca23146629345258a410dc60b3207ac03702820d9c00c40378032017c4e0865d09ce0ccc2878037048e1dd412291811b1207d40fc952703ee17d430086911e22481410d8bee806f006401b842500bd00de01b832726a20ccc28784e708861fa402f865d0cd600644e081fb0f22244c1c880170c1a116441a92732c3620a489d82412a3617e40fa80f5081e01fc8d0816b090651b404b83b500d117e600c805f253234c4152869d15ce0742207c1f501ea01fc285944b081e120c23d84b70afe38dc8b443338032017c21283328a2f0d9c4f3433389ce110c193866b03f600dc273801900be0ccc566866317ee0d9c1238c588667139c22180370cd60ccca2f8933126e2af452c8ad289cf006426dc01727510cce541836129050b0e44987dd112220a4161932c806f00641b98036864f006402f837503ee270447d860b1aca1e6432e872518e2330c7d041b98032017c1b782470de6233c95c8141011303b44e0936f048e06e41558c67011224a218ac6d726090c1e307829a828300dc643801900be270419381412a4e091c4f395890532091452280730bf24dfc5264141850a0c9c51981bb14961e5401b8c87060e1fa45118355072220e419987d705ea0c540cc8037190e05640ae831f0dae050218ac019006e0c52193c037190e0bc426d843706aa0c9a26dc01900be2704a93824713ce562414c8245189a01cc2fc937f18c110de1788bf8864f0a141788bf9064e20f4a3b8c62864f00dc643828500321f8461081bb064e0e963318c60864f00dc64380190c1e159c2168d8d02810c1e00c805f02e205cc51189e714890a1659582f113e103c61da8050806f0a140d9803700320a1402f8299093a0924078929905562704a0040f1813e03c46e182cf25d50a16051801883f729341428c5c83a3307c594932518bd059e011897c8283310c1788a42806f006455a805f0032027c0a08c21006e2fe40ac816302ce05a404b8b2b1886191c3338c370a7a1574067842c8283017c00c809f006e0bc45198a230f2a05040ac816302ce05a404b89f11486191c3338a410a7a293c067c20b0e6a567429180cf24a60c9c3f14141956a006204bc5171e8100de9f482470eee0a6416d8ad7012d006601b8141006e00643808e3d03a210dc273948283a300dc26d805f031f087c23283c68283027c26d4037806e050400c870103f607440c7915683a31c041e7418f80be19749d1876713820da40e8818f00260b4ea0081b283f70064043814111d20bac52786e913e1074663d805e831f017c32e93a3001e026401b8d350ece008c6cb4037810e005c0fb805f0cba006438089c10d2a15bc2ff85f307ce0f8401b917f048a015c0fc8593164e2fbc31c403780be15bc22c865d0d2a0f841f385ff0cd6063c0e890bb1c72424c01b81fb0c26185cb3990a083a30064380805f1c7a47f453694f31a4506b6a088d54831f0c6402f865d0d2a15bc22c83e1010e050432081ad031e2de20d6c05f0ade021c32e869507c211640a0864111d2063e1a88efc8283021c02f879d002e254200cc18f03a2006430484da8033) (ReplayFast.packedGroup 6 0x183c20d8a830f3625144a48019193e32445928b1506aa13ec41c888510424e3459780172172210497c90bb0b7e1aa431b863526e5106e222955f08362c945958795013e27c410a837915f2583c22180190c9a599458a8353146a248c5a8883904ea53421bcd60f00db115c1bc80a3108a0eec3078b3924ce453403683ee888b1d54590443786be0d5c57c836d162904563c6870101a6038e108801906c228d441e88991652111443c92830a2a13c4590844328c21acc59240d3842200645968361146a20e446980d316461b0c61884eb0e262c9458a8af906ce463c85e82392895034e1088019165a0d8451a883d10ce20e444287d70f0e25144a48499091217742f080d3164a4b34217817327f64f9c03986c10cda0ee41f880332326110c07187cc81a7084400c8a35107a219c3e4866b128e13442058b21086e27c4254861b01c2138408a8b51015e01e4a1787bb01a510de05092a1043e119421b4489842200641b08a351076230441c88d30f0e251cab28b2508162c8432694c7229e27c422180a12542087c21bc2e325ca04b4ad9876701f703ec79a40bf817e495421b8b2d0de2106c4a786092cba1d8c8a6837906e2215c7e68af8886f027c4f8801902fa10dc594848906a20d7c1ab8af9162a341c37e94072c5208ec5858b2101be1952244c701098e4d0c36e8019013e27c410a8791072a20e4469843716521c0438a88bd0bba110c26383f0817f028c57c80bf06a20d7c5968dc5083502fe04f89f1042a006404c8073000605f43a68b21081612ec9bd83c50ea22ca459686dd0eee29d41ca883911a61cdc221844b0ec214ac21c8b2b0e2a02fc2448c490bba4db23b1d55f165200640d992d906a222f43b0c09f13e205f42218447257a2c82263c019165a1e4404f89f1042a0e5441e8899086e2ca41e295cb164110deaaf84371b56131c1af80a315f1131e21b8dab00e6027c4f8874d098d10de205809f13e22cac1a88dd31076230400c8b21095236841b98af88837027c4f88b2b0de22f7c1dc8761043a583c20d844316161d5432780df164210dc21047618ec2227441f809f13e21e5400c962a8ec3027c4f8964b1651106e5ef83b90de2027c4f88b2b043a583c20d8b210c3610de2fa886906a233fa20dd6830f36087465a8bdf0cce10dc20d47558f361d1a3a8c7950f2e2cac47e8b288e9b085400c80e10e9a2d448f1874f0eaa1f145968863267e2f7a3a6c41501fa12a4223955f165110660f484188e7f01cc1f8473b84ee5022334d0b11db519962eb8fcc8c832a3c1aa8b568b13137c14c4517810e3cd494e96030cd104d60c48134893f45c4967431b893a182424f42d784a2025207ac6f327c1022604380f50112118c22c83d507b60f7439d844305ae14cc18c864085af0ad416b84d906a24e2418c8bd300d2447428b42d7810e005c1a8865d05ae45c411d925d03f24b64332831900d2447445c82210a2e26049548588834300645154185a18e23547fa40f588b20f541ed83dd00ae49740c283dd0112118c1ed873b010e000c68080f5054606cc1e7408988b20f541ed83dd010e022402b92e924ba061605a80b925320a8c0c2408987aa021c0d0831b00d2022239dc49d07b6127a256cebb095a3e3a398c03515491c9600c8e8f1e8e41cc822905085df08746d741e385de112c3c7807d06c6078c9da426d84f209b475a433b86760d0c14c4717a1b628a47c4470d9c4e096a34ac2bf12ea3d42067c695019d129e34a84a683371a540cd47058d2a4e0237cc69528351bde34a88a283cf1a540f346eb8d2a1eb2374c6950ec51b9e34a88ea8db71a5445046d98b5a44c2347c4430d1d1b5636a93551e791b56021803f1da91b4e4d988f68d6f4a5c43941278b5a049c2c94507813e141a19cc3390ece1d9419346ab880a005a34ac0191aad15963cd85648ccb4ff4423463986a238f404986f32cb90426130809f001e0d44084462f813e021c1ae8353156d18ae0d6880f003240b470d8f3b08a6168c1eb87b300b2407a245c059091506b61f081ad08a5182e050929d0749180610a96268bf3027c0018dcd05563be48ee45f582fa34348e445ef8e1a182caa345e5802e176222ec45d0cb61e742d445c38bba3f320c7cbc50b86157404f818f1882021c2f28adf06ba1f522f2c8b9013e2b1c2e1835d0391170e2ae8b728b73198417b458d884a0c7a2c4cadd180634f4644455d978a246c04f892d0ff10b0e31982c28a7b0c6426f453b814252c228bc737171113e63c8885b0c5d139e2d192c3226d0e060dd838089b30a7456d82a2895327c45908449165507de0fb915e883f07dc20f44a383ee1f9a014c1f7005112860fb8fd8890707dc25040c183ee03020d0c1f70341093e0fb824e88ff07dc619443783ee13e2216c1f7095110960fb8b34882307dc3dc440f83ee18aa08fc1f7023d0e960fb9310872307dc3fe437f83ee33a21bec1f719bd0cd60fb8c6a866707dc5d6433183ee2c9a195c2f10896277a193c7e508f64ce2166cb5116e10a16885910122423e24840906e849742048504245843e1e7a10dc1f705a217ba0fdc521041a36b48e5932c83eb0f9c82e41d18422170a0dcce3d135a47f20b3c08709b105067a892b082230bb48aa40f58822245c9cf40dd8b661274a20408983ee179202fc1f708fe590a009c01302cd))))) (q (q (q (ReplayFast.packedGroup 6 0x18341638329204e1a448538239064e1e7432e8087000612144a985cf0c2a4a6415685932ace25e471c810d04aa1ce2194c327139a0c9c4a9865d0652469c19382c70ece4a6415589790132365a194c327058e1a44306807b0cba021c536929905560ad466d81b3000609543c993a328010c9e163879d0c1a01ec0078a94858f12742b783e7064e0b1c24e856f0c1a021c001866b0bfe0f8422c805706521a7415582ad06624d048a0801101b609543924331893a15bc198860d0c710cc612a81ac8653021c94c82bd03da07e42514327858e0c7c24e856f07ce0c9c0d9825500f6183431c865d0b5a376424c8c06864f12741f0856e858f12742b7860d0cba0b1c193837f003a4a541f08056864f12741f3856e858f12742b783e70cba0cc424e856f0886183403d808700060f6c2ff85f307c2118c697859300ae0ab41a19299262629b418883130e7a3ed48ef84cb061e0954a4041e78376079c4178382854f1274939429f8aa21ffc1ac425994120d4c51742418a5e586c0a842178c3a06d2103c6eb190907c62a48f78839309843048a5724e609647e64195a35a0f4c2ea8534827f0d84a7e40d599ee2aaa03dc087002e182447c4077817e1e742318087002e15bc55181950f3a118c04380170ade2a8c00c89dd042a1c042138e3d1a6620d48e781c9157a06ec2ee8019010e277410a87011c7a34cc41a8829239e20e4469880115221e4449b893301be1bac0b78077047a2ac403d86dd0eb20d3c17a838080f7006404389dd042a34cc41c88d30f221c0406a407781be0a341459215058e01ec03b875f0eb6194432982a70e1e0e042d386a3027e49d20e4caa3003208ec9c4868d0d4a2b120cac08713ba006410a8701084e38f46998835239e2a4400b84630f3a1a4c9b68d470c8e2b1490a855104762ac4adf9286822b183414f40d58bba183471e871481a701f41038839107a1f5c3e481e70eae0652062c08709b502fe00c81c9017e2c9406a80d315f2045404389f1018a2a0c03e820f259a1f5c41c8d32818b04540e480d315f202fc59286e1010e27c40f88b290032035445e8443042e13342ee80c483e3557c08ac1c90e02034c57c90331656035405f8b250dc22a7c46c883f01aa00646e984fb03e1034e06a80bf164a072400c81151652034c595821909e207c612089f081a7072405f8b25022a2ca400c808713e207c40698a82822b0454541955f022a2a0c1b680a3162a02fc592801901aa07243c881151506027c4f88215072a20e4410938d27d6234c595883b118220f443388850dc235f438a92f910821a8c2ee85990772050c1f8844308ae2c8424480e109c21a043008617015e00c4292411583921e4406a80bf164a1b8400c8211072a20e43eb888511a64b349fd871500e60ee42ee83f108c62cbc08a8b2a81c7006481340d583920d841af8a8315f2034c21b8b2881a7027c4f885a506562caa05fc1c90032034c4f880e3165202fc54183612c92344c10c8839088e2cac4698b2106522c5406a85dd064d0ca61e28dcf03f247fa193c0d313e2038c59481c9003202fc5418d13088e2c841e2964910721f5c221873f13c9038e06981c9003202fc3f4879115060d841ca88390fae0c9c0718d2f03a22c52071c0d301c6109c19480bf001d0ca606981c9017e2a0c1b080190f220c9c071856103d61fa41ca883910021c041948af9079617741eb828d0476015c1bd86fd250d0f2e1948af901a627c42058b21039202fc541836100321e44071856103d6118c3f48395106a473c277801716164e249b68551250e2c52194c0e301a6109a193c0e301a602fc54189f100fa12ea071c01901a602fc3f481c90f222a0c1b083951076230441e886713e2102c59080e109a225144a48b2b0952122432686812596531c30d86010c2e177c2f083b9285e02bc6978853102e2c5442e857307fe129a069c1c90e02021c04f8b2b15060c9c07187690652034c92f40e3810e4a840e4809f15062cac3c680e2864f027c54181c900320c9c6898b28864f027c54180871656072438080d381a62cba0e4c3cb13e20724120c09f150507261e589f1088a0d442638b2b0836151c596801909f622f441c844324be221405081c915f20dbc3078b1507e20ee41e2824083930f2c4f8844501422cb40e4871f0441072620d8547098e00642228351117a497c2218773165a251c0e48b250de20f443918603064e51820e4c41b098e00642228351165613ec41c88850fae1dcc2878b2d0f8605640e484c908d621041b58b148393106c263818b03922caa1e5c44506a2106c263821916550c9e2878913064e11ec1e5873c84834be459241c98a8e0d7412081c8888b2cb42758a83098e2cac20d8019088a110c22589f10a2a2be41ae90268a2b02843078b3917ea0fca222c445083513ae2638b2b0836027c19589f0898f131c59080870bca2cb2263c08713e2106c22384458032277a20dcb2d16521114043841b0977109c57c441b8c12106c541808713e2083c00c835d09762c842638b0b165e1e2c1ca8835239e154458a836b1921131e231860909dd12ee3049656888b2cb4594841b15062cac3ca8211088a0d741e488390fae547c4f8807d0912102c9668b24891327c4595879500322c842548b50888b2cb4594951f165a2ca4222837515f111165968af91656) (q (ReplayFast.packedGroup 6 0x35120cec63f00d6051410289d7259e08ac2d7804f005a0aac0ce42058c7e0a5410283e12b6606dc14a820507c256cc115814500d6013c01681cd0802130c0094205840a09840a281cd00d618fc115804b005a100424c8dd8840b0a5431f81f903d6080e09481b683bb3cec80e8423196d073631f85cf0c2a0a54997809f002e18fc2e78615052a06cc2e78615052a027c31f81b70c7e173c30a81f303d60a540bd824f031601ac0fc85db0a26098400c8e1b1e76407c6fb832c83873cd494e41b784c2005c31541a78b5a086c366869522e103061be80c1057905e656789dd19362b120a9c0431aa50106020803f295d054600c8ad305962b2a09acad3044a2b2a092c527067103c63868fcc81bb006483040c7806a0bfa029cd5914de4a6a010c0530212005c07e80a11b6e0084014891b016216cc1f083d52a66159c1cb83b70022096c6f888b321e902c600c8aec8053008400b80a1013e042401485b10b4202c415183ce8053005c0508021013e0424058939f00520f3a058c017014200842d583e10b420682010c0170406162c310802107aa0f84a2080a100a60424092850b122603f487a408182fe0772029c017036e028402981090a6612d4a6b852f1b6e12642608b3b010216ac75e813481031ca407e80a107de116c15188d11be213a404f88ed231e05e4188834680a7042415d8c0d101236dc02983f901ba3692029c01701420aec084853301e2303429781531b320adc0928f5f018e00b4029850d096611ac0a892fb093220240db809f01fa143c221946d124202c42ee83db1f06069c0e18d93124a35cc4f9808123cd070e16f8b0904ee09e451f41a781fa08140d38b091dd20eaa058c0a1013e1ca4151939f0161054e31094db2b5e054a0dbc0170142042410180210a6612c42978b3b1b6e510409acb19024b0aec9c941098386005a074c0a1260502f60b8866c80ff1e4c1af825880e316bc8988013010e03f41f280710456162495380e880e3004c1f2807109be01fc1f083e52b66027c04385af2a3e4a841bd92390ece4a1a03fc01307ca01c426f80d707c24d74043822f0b5e01fc85a8109017a48e426a40bd87ca16bc2fb871b0e4221ec2088ae101790426117801307ca01c426f80d707c24d742d78125021217dc38d872108222b84297813480ff004c1f2807109be035c1f0935d045e16bc03f81090bee1c6c390841115c21292084c087124e48e42c2407f80260f9403884df07c2021c613905c80e3004c06b83e107ca56cc9ae809f010e08bc02685af00e2183ca8f81b715c60254490810900fe429c0728c27124901fe94284b900fe0732084c1670212081418895c0840b027c54841b78026027c038860f012601c418a8d2b0026547c30783e107ca4d74043822f0b5e06dc94284b90a12073648990a91eb240a471d8279216906de0098087045e0f941f08eeb063e0ad4a2187cb099209c429790b509da42947aa85e3215d01c600980d707c20f94ad9809f010e08bc1eb85af036e2f6491c91b7109201c4476816b0b420aec7ab8a7f214e092c85d41b7836e004c06b83e5009a0f842d785fb053208140e68ced049a0cec0b5831e840b0f9414c85fb0026035c1f095b326ba021c117804d0b5e163c102822325660c7c97282490d6a1ae4122847e84474d748db8ae1250a0b8c09a4205810e20220e6c29926ba021c2c386ff0ae2093c12f82bb043e0074122946d081e4a1421e8135922604d20dbc01301ae0f841f295b3010e0f5c02685af2ac64c6c697907d246a591425c86110612137c18f4169827e243209ace05050901de03b8ad08057006405f8a47195a1464527401387ca0f5c02685af0056036c0099285039a029c130801914fe41247118f471db60e741858059006a09cc11140138b5e00ac2fd8003287e0ef402680db016e2b84a2e8d012b56183c3068261056a0aec1eb83e100260a14489855b0ab207ac3b387650ed218c44e9825f262a24ea009c0b51a62004c15882472ac604d2015c5af22620ef415a82bb00060f941eb804d07c216bc680945d033a29740159285062e0c440b484b9036e08143b383fb0ab204d2102c4e3026a4fd453288ed128208a20dbcc4f0691067694a92cf245234d4186956f2b3d00ae68083bd056a0aec11783e507ae01341f085af14ba00ac18581b304e2174c13881b30bba250430485f31b920674181956311da3fac7d882c116a62d7457a402b9a02013452e80db016e0ef400183e507c216bc18f837f03d606dc1c089410c1217cc1bd8ae1040a244c297802b22150e062d7800303d606dc82e8381005614bc58085f315c10e0624c821d06f61c04334437f9a02013452e80db016e51741de800307ca0f842d7837f039a0e044a0905d09aa35aa1c0c5f30a8231e21bfc0030b5e156c015905d128217cc7888913221500ae00183e50b5e2c046ac85f3005508be117800307ae01341f083bd1a02190a100d3b3040108be1f083d708e217242d7808707ca20145d8822f0c2211c49d9810509be20149318bb126ba57442ab928514fd08be3b4926309321ddc04387012b2a1c9c1bf822f254e0c5c334437fa4c61dc43bb872d09020c2c35e4331982e0cc21acc0c11ab906ae32e82c7266e183400781a907ca06ac0ed834380325092198d03f1daa405479e91a91d150ca600c906e858f) (ReplayFast.packedGroup 6 0x1c130800907b20284b218017017243bc85190030522415c7e2831700ba0b04783803f006d00261ec8045001202e405080da8013001c029812301c64004130829120a231cc3f687ef001221447e18cd71f79014e0039643014e014c1f18261213e3ffc87682910c3241740da8fc280a7590c053859d000e098433b80e305220c5c02990b7090e1fb47de904300123fea029cec91dfe3b040938ed6800f1facb21895f00be02e405a8b4b002e001c1f283e300c200fc1ec87eb01c6014c886910f21e209fc243867920b9014e029827f224a402c87b91030b46105c42691aa80a710ec0298c951ad5018600383d90fd6590c1f183e5002e2d2c05a80b70666017c4af8eeb1e2e3c147848f011e2a185c13f8cae800f37f43f5895f00be590c05b8b4b016a0ccc089818b002e02e4053945d212e3fe477d90cb207e001c13b873b218a1fb43f981b51006209c7dd82a90bae0afc190817b00c24b3c1b283131cf5086e15f92ce82271fac02f80e30fd6590c5a580b5016e0ccc05c80a700be257ca2e8d010006006408983df07ce0efc1ef85a30fd637f410d84d32356099401f8ebf1de2173c30a923302fe2c0210dd1590fda200c8b3821b05520afc7cc421b9fde3fcc65c8ff0822702fc00c85a30fd6590c5a580b5016e0ccc05c895f00e603246fe9159043600fc8d585fd0fe246f431e903d04fe19dc50081130f8e20ec279421b9bfa3bd2102cb4106c22a1a101c22f00ad07760438020839b18a44e141c3809e02c20d5ce3d073e024a0d3c5232731067655786408313175c16a41878be6384a0c0d4e7007e3e8a0abc21505e2055a0bfc1ab1339055e3c58435074105561618f0a829f006482e41418b4611f2095c32508761abc3588196824f18640da410d8ece07ac98b410581d2005a073c61524cd00a624e80290d55022604483ee8187170413a8ccd26323c6a041c0c3088638e41eb909d00b23d5c01a902704aa043424580830ac6168c3d890bb22ca0f0420a84172142005c6b7812c81870f84853406b8c0a060c56b80339e6a04aa009c033003a4a541308dd900d6005400984b715c9004e00a8ae5002601ac1eb85cf003a097c1f093b3002a00cc94a860d12f208ac25e831302ae07a49ae80c30ab634045808ee680d7007494a80330452007494a897907c201c409681b68067126401980e700d604140aa9131191d0416019831e80d700cc77585af00d5039e0198499003a4a541308979002a18ac18f815524d2323a019c033003a4a544bc81b7003a4a5424c80e70c1e0ea2073c0330026005407381e90c4500ce019801d252a09844bc81ad025900ce00e85cf04be00cc2d6822b020a1abc15a8140820b2f8c24c801515c900ce00e85cf04be25e4019406b9ac2055418f403389323bac00a8033043e2b946b08d9d18f900ce07683ad23860f846474013845607cc0f5863f00d60674019810503024a544bc83a5057e004cad981c30aba0f840a78c8e802707ac019819d0c7e07e42c6806b03024a540f981eb074a0734082812702fe00cc31f819d0476061c0c482610bba0c7ca368013056a1aec94b81dd034e207c69e8c051a7a0bc451341a793c22b7ca638ad483133bac009831f28da1aec6b0418780d6060494a89790c7e06da0c0c3410066067431f831e82ff01ac11241278e020414019819d039a01ac31f81f903d607cc18f8341084a3a8ca3694430d3e1ae42b28533024e42cc2848c52824f3bac2998509024e314c01f8f58824f14246298f59284e42fa082c033033a01ac31f85cf020a48dc12e4105806606740e6806b0c7e07e40f58105048e0c7c2128ea328da510c26583d72ac50416019863f033a07ac0f985cf246e0cd2019c1f90c7e01ac0e68105024e05fc1308223096e16b40ce8eeb03d607cc2e783d707c2060419a83210682081401941818da234c20bfd2cf034e0c9c4664127820a0f9431f806b03f207ac2e7812704b61b6410140339c36404c79d9025006631d41184127839a18fc0fc85cf0456049c19386fb043616e48b84127820a0f9431f81eb03e6091c36c860b036d04162d686bf0c7e06740e6806b03f207ac0f9823b04561774082818703024a544bc83a504c2183469881c30d5e183c0ee87e90da22f8c0938adf191634f46024127a72e0bc43ca8839144e278423a8a60820b01ac08292950b5a07e40f981eb074a34c4368863f03d601ac082929503e60e940e68189029e0afc1308979033a2f8c0c780171a0218aa082c5ad03e6173c115817f024e04a431f81eb00d60734111817f0b5a06742e7822b020a2f8c122865f05ee198430f85170bde409a122c5ad020a1da431f85cf0456091480b41058682067431f81050c8a48e2082c261048e04140ee424580d618fc2e7866104b6409c18a810482531abc17c84b3092e164c3138f10824f05fc2d6806b0c7e07e40f985cf0456049c35782f90966125c24c8f11245a45c4114825a824f05fc035822b024e09140948f350b9e1c740ce81cd00d618fc0fc85dd22e2096c130860d03ba57e45f28a5514cd09160bf82b502530734111819d00d618fc0fc81eb0b9e01440948f69036e096a117c2c7259d049e0ce863f024e2f8c114c2611bb1049e11585cf068a4c4c093862d00d607e424f42258c1a4b3c31f82c684470a5400742059c723d5c84e90a700b2))) (q (ReplayFast.packedGroup 6 0x1604518416f8032079209cc019059102ae055813882cb00649d5415f8b3652a20a8c44d2625052671681ee827b19d40cd413580361502094c26d2399049e235890a82474ecc89f82dc815b36cc9a68d8c80ef01dc5668019277e48ba03bc01915a602fc6d988371192049c091835100ee2b3c3c380ad03561afc3a48735157902b600c8ad3017e36cc41b88c9107a219c3e4812922c22774093812300ee2b3c3c38933126e09840568ac5172605e4326857b23c6186c53880cb0c6e34a42df92190f461c2c2808748815b2b4c09489dd024e048c1a88077159e24d422b80ad0c1e2ce442294d90d7e1bbc11f815705ee100c56540ad88162b2400c8ad3017e36cc41a812300ee2b3c3c38ad126a21b840568aa30c9e1be455e4129814204a41708ac4825302fca8f80a102460d4456980191c7a36ccac6883515460a648e78590824f04a4a8f812713b904a600c8ad3017e148c5638db3106a146c56581251592048c03b8acf0f0e2b4471e93510dc22af437c864d0c9e2b140568aa2824f006456980bf0a1e148c5638db3107a219c28d8acb02460d4403b8acf126a1e6c1e696112c662e3456281e90afe13841fa8f10824702fc56981230e02547c4ee81271596146c09441278246049c56386d700322b4c05f8db3107a219ca8f89dd00ee2b3c29396332c2207a456294c709c217741fa81c0825300645698db3106e232441e87e100ee2b3c3c38acb026a05443998cad039e45f40658cd8824f2b4c05f8523003236cc41e87e10246547c8b08127265a2af2093cad3017e00640848077159e032455e873525b6325a089c6bf0f0e044a091c0bf02462b4c56886c30a4600641c787592b8d048e56880bf15a600640938db3107220f444288330252048c562840b159204f42ac855b0eca1da40f481ed22d610fc1fa83b925922b2c284846b09ad04f605f8ac7024e04a40918ac508162b244ee801915a636cc41e88330fc2082c2878527159604d465681bd258e4c840e7846f01960ff43e9815e825302fc5698ac7003236cc07e82e3027a149c5654123882a082c5698077159e24cc49b801913ba2e4c0914127817e2b4c03b8acf126624dc00c844308ca115c4ee9161158a048e070864d0f0e36cc5a894c7257e2714300883d106a17842ef86350196219c2108d290f621e8c44f85010dbe1b6a089c5dd03361b74391410f878a018203bc0770c7209841a88083034101de08780770212570a03bc1130c1201da089c6090c1a38f4087cacd00324efc3b94083821e020c086c01920ba03761f080dc8107110c00a802b07ca043464a8e3d0105043e306802a821b04341eb802a821b00ac30683e5002a020c0438639093602ce5368dce80570054010801901ba417434b810f005602cc58093a713f245346e581b3156a0f6494d93b3087e4f347e640b38056043c01080dd0d2e006482e80152cfa043405980491b720edc4fc83d9014615d46308a4d16fa11247e68c3927664b4a086c0dd005659f405f810f0032417400a84bf097a149c91989f918ae05bc5268c650a72040c656402b821e02cc1ec80030042037434b801920ba00542338063021a048c01589f918c229342248113187100ae06494470ab2078400b8769087200aa091c0630006417458081139a020efa086c10f0166003c13083d90092000c01080dd0d2e006482e80150226043458093a713f216d48a68cc7096e1b4498f8313032d044e79d902d20563a24976901e821b037408780b308ce08ec00780210d2e005400c93512a7604344fc8c6115a22f3c3278a4d041e1a1490a410d8092332c2ad855906260432087c0a10167005400c810f016503761f1801500320374087d14d020b27e4151939f16f903761f180b2802b00541f183e10e524534059c1b300320a8c9cf85d2802b02cc2d783e507ae18243078015020a2b946dd9131002206cc0878149159a2b4c5638a910a3a2eac967919b27660374885410f8c1206cc00c8405124a2f5a082c015016618241eb83e5004200641da86d7065e0c5403895ed080a41745eb8b01124a059429540dda8ae143c2ee8019160205245678acd158a11cc4ee40158166183c2fb83d707ca21dca8f879b2c1e580400181e903d6591400a84bd0356020a00ad4570b5e2b9429880150e7a03743bb93050252017443e40dda8062f0498986ed28d902ce2b380b310ee547c17e879b19525804394920d29b21ef43a9853100063ee424181e9198e143400884031b1502ce0a78567004253643de875319ca44c41ec80b3025a4e7c94d40b38ace1ef43a983d90545018639682c480bb15fc2078b1880a7225445c403794462fdc2258bf88043041424e80208013002400bc0a112bd00260038009052e038a004c0070012028400b82611a11005eb2183e307b20f9405c80dd006e0a4400b4037803240aa00bc019209641547ef80b31f51002600380090032098451490388013028400480170c2e18cc003826100e60324b2180a7017202d41ec83e3275210ec01b80e321e24014148905d036a3f1a01bc6771e3600645258c37116a0384428810f0f2217b200bc3d90142002407196430172029c00b859d000e0984148831707c600dc77090631f56413416c90b6806f014c8798fc11e06170401b40538b7e014c10b9007006e3b42029cfc91d8a00de01f84908013) (q (ReplayFast.packedGroup 6 0x310c51a883d10ce20e44108115178a40b40518e1b04c217742cb82a1005608ec123901d17e21c449f58059187a17a430d83c5185d04560108019022a40b400c8115021a01dc04f8a43042a0224010808b188628d441d88c1107e193c3ca815f0d06110c731960f06da311405f8bf1188e1b8c05c84f882bf00640868077013e290c0448021022a022c621864f042a28d441a91cf242a08ec05193668117098400c866b0c1a020c815902d203a022c0af41158112043403b80a3003204bc41e88351132473c0b280c5022a116411d86a5185d05960368c41013e290cb258c4280db02241b6821d03aa01b4b00412f813e290c10a8019255e4ad4620955f1885043600c8211021a31043cb8165025e473c41a839282cb0434620808900322f140c78165117a110c0628e6282cb02241b08355188a2fc43079526825f00640b2823b0d4a30bc071810d004202241b08c451236176409741658112038c1b08307188904be7318164821b0434044860f1922038c1aa8bf0821b07a462241098d7e349a07dc44923c502265b980190112043408481c9188204bc07d823b03a24a0441c8821188e06e45f8922127d6495461e41b9813e290c1b886f32cba06e20e8c01906a62fc4379957518360bd4623838b017d072604f8a432c1e59942218bf106a60772084c10d01122dcc00c800f00ee07443cd81092a3e290c1ae8e1b03ba110c05f836b17e207240b88c43003e11240698c2f01be1ea45e241dd8032417423184571b82310a0e8c077001e04340448b7306ba07420edc53300a638920e8c01918824a0441c87d71c3601dc1b581d117e104365b9810d00ee01f4521835d0112547c62080bf2a5a311a086c07301122dcc00c809f1486085407d879b2abe1d1cb079665188630bc2218bf10c9a0d4c51a8923107209d42e18821227e4fac5ef8c3c81f702245b98c41188e04bc0ed81dd0f3203ec03d938907de0ddc08641dd813e06e452141db8112311c620809f148618240dccc4302c3379405f412f9882027c52180191f9a170c384860917e2310c73188f520ba4a2c5e240d5813e01da044cb7301aa021c5218019011241742318c41047e35a2044c0d50886018c06a80890886021c521812f185e03ecaaf8b7300ee006403e85a90cba2f1432b89a50bba17fc0c3829f17e245e40ee8c0a825f022406a845d01f7110c0438699152d03566228b7301aa03ec731809f00ee0d8c2a140fb81aa110c04494c31e5e02245b98c4500ee0d8c621878d0032530441c88d32aca30f407d840b185d03ee2e292a1148503567978c43188a006406a840d00ed035604f8a4301aa006482e8c431e5e08fca638457185d03566218f2f16e631040b0809f148608fc10c408996e604bc6218f2f01f6022406a81619882311400c807703c6084c46281ef1485022607d812f1e5e310c5b9801901aa01dc507864d011230ba07dc12f1e5e310c3b487670f0631145b98019088606e406a830f2982003c03b883911a6559461e8c4316e626942058c2f0b8a290c1718161043e56cc97280fa8373110c7318f25013e11c403b83b9078a0d8c4408c3c825f1e7411f854281ab311c621823f013e290c79794c7185e1d9c6228791003208541ca883b118220e4469883f0f3e0224221967d0a1e4dec61e86e10e1e02e4227867e817319bc3a086e88113115c82e406380421a5a022c08907e500de580814e805b09fc38385bd28f500960508003006e0f9c1ef802d00c6011414b860f011e028cb218d0112be0efc0dc80250ab6053c2ac81eb24ee085a012c0a107ca0f9c1ef802d006e018c02282970a96183c30385fb2c86257c0dc80b91a0228e4051800301aa04bc9a88d0706920c44189914308a2083c012412f87f6313c92340d5800604bc62780d513b207641749030837302e400c8bda825f40c4afc8be506b656045164045801e00dc0168063008a0f9c1ef80a12986017cb218d0112be1da405c86c9128204bc5ed4063808a02842e78063052a029410e86150c4504be09781b9045238f2097d60f025d00b601b83e707be152c05083e500e617740fa800f01320874a61960f0f062f6411e802d03524b741a880031df2062c9d98019017e41741058d6b072a20e4400828f061637f40ed8330805b07d40078099006e087404680a1000608f408d802c847b00dc1f381f5001e530c3b487672c1e087404c854b01420f9411e8023001e173c4ce861506b108f60dc823d0722094a11ec0191cf107d61f28261034100de05081f504a2028c94d824d006e0f9c58083df2766096411e899d00323e9212ccbcb179a112c508424d849a17c4071424d814207d412880a3049a4a6a128c01907ca19c400741f5803207d2126c01907ce41741a883e7014209841f28b0107be4ecc0a58388849705c438242458e02066a11fcb7306be311200dc6ed0d790046008801b04a2529a114c7672985089689c8bbd05ca28ea111c499211610a210bc9d903b21124137420f85f209a20f7c64f031d0776967948b029503a60ee80e883d30d8407141e5824a2dd20f0d20114da0bba0e7c4f3273a4b220e0c6f30dae0dac9fa41b584c219920d5d1db050e09ec704419b91da0dec071419787d601c41f841358c1a1a3202fc7eb00bd009601281348087010c398417b810e109a00fc7950791007600e801e82f3) (ReplayFast.packedGroup 6 0x10b4096403381c624ac0088119013e23b495087672b4602840088349069a060c0a6803282f719e4758415582aa192207ac799093a52b4906927301e903c624e961b01e105be1ae927082d712749fe413f8a46074a096c0a100220fc208fc07b013e021c072c57d01c90446aaf817b001d03f61f2806281db127415e40e9863201c206ec4b1287d03561bb80d5036601241f287290ace331a06ac04f041a0f941978ae4818f0ddc06383e528ae06ca063c729097a16d46dd87291b7206ca04ac36701c502060488081012a09e460b4095940a3902048c0910102025411b827b182d0256761817f004902460408263182d02062568f6280f700440a74051814200440964029924a01da009c07702ba02fa008c09f08ca25fc00980290886035403d801100a20202009c01100f600a4221809f0026024454e40138022035401480a10886027c29e82a30bba0e1404a8be915e624b446f8012812b028429e82a30bba004404f846512fe00a4221808728be06e449694a10025020604f8095010230b4a2f8ac2812b2a3c048d45f16f9020604f8081163e1cdc2908169255624b4b054081813e517c54087370a4204fc955892d05ce2a82028c5b7017d004648d84430052037405f85212556027c232897f080e035417389750e6e0d4403d80c701422d1c0ce86f300220204048956706020c4c1888f3500a2025491485c71305037603d80dd12362c1206ec91b01ba0d4401480d500f6031c23280a10886027c54e896f115a2dbc3799259171e1b5c5cf811100220204ab3809105ea0c04188924d1e6a014415292290b8e0af206ec07b0052110c954851f16fe01ec06383751bb1035603d8029010e2dec48d809f08ca25fc2218087293e081406a85b7013e021c55f945f1855035604f808715e2517c653407b81ba00a403d8797013e11944bf80a1088603542a792a9112220a44e08261013e021c1a8862f0a8a0d743798011150e2bc4040809105ea090a06ac0dd0052027c04380d50359037600c8029013e110c06e835d023d037607480190356027c232807b12fe27040768029018e110c4918583146a191c287816f00a620e416d92b105721b5c400823b055605ac262828b24ca0374a0740e988b600640d5807b1382098401484650142110c04f80e901fa46e42c140e98bba0d4407482890ace076a0d6d49f005106ae01482ed06be110c2c1809f0886344c9df416f88ca46e2074c2ed06be0d7454492aa80f703a41ae807b05da027c0148443023f4efc95540e9888600a403d858300f609840148443010e22f408885210d8d03561ae8f4b150d01ee03d80a104a901ee06a8261018e0dac03d8cab1f9901ee1b58261014201ea06ac029010e0984221809f0a8a1cda03dd1af09a900a6014846516f2116c07480d506ba0bb403d8029013e11944bf8443135e30d4326892301fb177423280c70142170c1f79265227e49746c588d101020dac42381ab205101ee074802900f60bb4014809f08ca0f3a03dc09f08ca223c4bf8443146a20ec460845b02de2de2014c0a1123601ec1518261013e11943ef81ac802724b44e080a105460a6412480291e6a107c009402981420a8c04380290472078a074c465010e316a06ec7210e36073408f4095812a07bc02840c787c2028411080a107c203a41ea80dd018e06fc04380fd1f1612342728b7b0cf23d1a07ec0e901ba0f8405083d5037e07fc07e81d11caa43dc02c849320e1074607480dd07c20284063808703a2396438580e309ca0cfc5bd41d181420f8407483d501ba031c0df808701fa0bec87d870b01c613945bd8679209106fe07e9362818f0f5407483e1014203f49b180dd07c203a41ea81bf01c61394050808701fa07fc1108b7b067e07448389049018e3d1a0e8d4ab0cf20a0c24941bf81420d444d1820e81bb0c6406e41ab85e6014a0a1c1ab1cb904f618b802da19a07c40fa8229005a0f6418e910d21e216fc7bc8213169900b601090cd229a43340f881f504524434887859707e239240718159222256dc7bc803504fa4cd401687ed0fe61fbc2dd8311100604cc43a88bb10a242142f681430ad60744362813d0e8a21fc257414387721a841fb87450e821d0c37b86e71b0231dc442882b1112050c19092f908f2519c27a868b037d08be3f686190de908a67bc831d07ca39241eb90f100b244449ea807119b508662e7822f0c21084e1f8834b2b6d083e39482a316f908368a6872883eb07c4866914d03ea0c5c39495b705362df20fac317063a0c441f28fc701c6392488890851ef209f419187ed2296261c1eb90f083e341740f890cd1ef241741f2827b221907be0e189b283d34d748e1824e83c7168431541dd8ab2156c3b395dc825f083409741d18b3a0ec429f41c9a0ba5704afc41b995e20e1c556418f88da206c6994165842a082c4fa404180823ae201bc469006d057e043945d0405055637991ae825f0554692411580420af2086ceb705023b7a045d32b060901b6036808906e60dd41b387f880f7028429e406d811204545e2808b00da310c29b807b25720752036c10d00ee022c097883d113201b4620809f1486014c8f8408b811204545e2810d00ee027c52180a30042098400c808b1886057ca63902b185e199c07c847708a60ef40db415f8032043403b809f1486085404480210116)))) (q (q (ReplayFast.packedGroup 6 0x2d1405f40c38032030c24e90728187031c061801904c219ac82890451e8d031e00c8e8e8187007405dc69d01d902de05d80da80b7016c03640b38382048a055c08300ad029e1bb8566807305740c680390dd502961b7842a813b06dc15140918af205e2045c78b019d00e601c80aa81130d9c65f407ba83a4d5a02ec57700b90186010822a808707bc04881b8803b116400e402381aa0fba00ec061004601ec00e817d25b24af200ec08900c617fc03d8043093a4ea4030865b003a0fb409a929521b2179c116408980f6010c02b831900460d0a03dc04300c2008c03183df1b9e372c18c8069093a4ea4aaf807a808703f4030802325b2010c6e7406180c61274230808900c20c64034860d004601ee299807a8113183424e85d900c20dec27f8319004619ac1eb80711b9e04d45378ddd03da07e464c8561030e184c201808b0a52314c044408b8c1a12742ec83d700c20dec6e7813501e6196c1da81eb060243ac0ff40899f1217f4890407ba23a0222030c60d093a176471e80e280870f5c03140238386010c32d801d040a03cc437849d0cb6007434c8043275201ec102802314ee07ac9c483170942015c030806280f7127432d801d00864ea418b869700c2080c1ef856d14dd010e18b865b003a12749d4804300f61a643b385d90d2e17fc1eb82191b9e07e4943819a80f712749d4865b003a015c1f682c70d2d01861f283d70165010e02380a48083070c7b480230da500fe0a980430081006e00c801b04c20c5c04580e90032006c18b82b506160c640bb8261023e059c11c807b014e018426c8edb1e8e388c01f9019083a412203dc16706a2002414883d907c614b2030c26100420afc030807b013a3adc6f78ec71dbe08bca3c409d9e8e1a1c01f91370fda200c6a68fda80f73f847708f4d20ae1a1c01f950880c30a4451c405f962e2a1c69e8b408037006400d83170116027400d805f056a047c09681670472013405a806100f6008471183d520ba3e948289073018641c203dc5d727124a5c69a83d5035e4172030c143047200847a3809d0d0e006c02f8317025a018489885751db60fc401f90b70fda1fd48a587b51c4601ec12d94bb1a3e083c2aa821e80f703740c5833d0a220c841224061813a017c00d814300420c2c2588239016a013466581670a1e047c09680c9032e0ecc10680610aaa149cae1855306fa01ec5bd80c716fa1e3464d80ef125e043a030c239016e059c1208060818f031ca10961702a1027618c8071013903765608084813b006c18b808b8632027200dcf470286017c18b82b5023e04b418c8999047203740458def0252006c08640dd908638ac00dc0dd0035022e05a949b0fda04cc04580dd09aa006e2d7804d259e218494a8d1f1a6a0c343b8801b1199022e7e681b506420cdc045414380be0c5c15a812d0032059411e81671e8e0c640108df7017e050c7128e291bde00fc11f4143804237dc01a826702863b8411f8edc828737dc0a1823f1fba461c5f09053043641e20a1d07f1fc2050c82b8fab0437086c247423fa3561fb48b3823f0e8a146c7f1944f20b108fe8d587f1237a45ec4738fd6847b399418c84cf00d9059600c8317056a0084194831920e63d1c76d8fdb20ea186401f874509cd000e0018916802300440b24225802208920e4c011039108e6008875c846f000c16942178022085a02ec00300b904ae001812a830f000c0c3400d800600320dbc011036d08ae008868e845300443f4421f802219ca109c0110935083e0088398841b000c2204205800650020ffc00316d107d6001845e832300440c841ef80222a5a0bcc00302f1019e008806683d7000c29541e9802230920edc011055d01fe008807e83a7000c44141d180062c620e6c003082506fe008899a837300446ac41af802235aa090c011024106b6008929a8357000c9e1419d800643220c1c01112e105fe00892e882cf00441de414d8006140a098c01113b104b6008945c823f004468040db8022036a08cc0111401043e00889ea81ef004451d40ef802227fa075c01113d903660088a0c81af004450f40b180222842050c0111491027e0088a1c810f00444fa406b8022292a030c01108d101460088a32806f00445274033802200da001c003002300cc050853d01420044110803300a20c6403880b08023004401983510a99004600882e30066547c18c869b00c2027c050853d06f60c2c10f8011253e065c3b385cd00d501ee5c08afb195a2e1a035c0a1002256cc219834e80c300cc04f951f014214f41bd830b043e0084008808707e201aca8d86250962463c030406b8022028403583f080c30184098406b8d3600cc04f951f014214f41bd830b043e00441f991310a7615d417092e5035d01860fc80ef01d64974159403381c6028400880d71236043c019807b1c660464035806101ee10c49c4919b1a3e036416b407b9236027c04940618022018486084708067246c019816700f5043e48d803300f6027c0b380931c66246c08c86030bee0284008806b01ee48b408790d900c1046600884dd2ace07ac1e340d78022028401980d72b66245430395d104c2047c04f801926a2559c03083d71455035e04f8e3c8067014408c80330456087c0508011253e1d9c98780d719da07a2009c01300d90466019821f014200449ae83c72712) (q (ReplayFast.packedGroup 6 0xa4016c1b3006d00a60ce802103860c74695930503b5003630780190bee001437686f30e321bc46cf8019065e003490e827100b6039c2994005802a183c002802107ae0f842d783e500520c740d9802d2766022401780f301ea3324098402f87ca00540168089000a0f841eb93b300520c740d9860f01920ad4a2382b1005e03940b48087122207ec0fe402f800a038a016c00507ca00a418e81b306260054307802107ae0f842d780fd005a0af40268167288e04ac07180e503ba03d2016c029063a00141f283e1036603f400a82990c1e098401083d70b5e0a9415a82011b4e03cc6ee80e5006200bc03f9072805300141f280150532183c01083d707c216bc1d38071057a03cc1528201014200a40168ab52b06058c027813d018e025c0df80c5019e022c89e810d20e900b60148021057a0804072814e8053008415e8299005a00a4018d351006e0c4425f81dc805b2ad49008163043a078402785f9049d00a610082a500420e9c014802f005a570403b402f845203d40368247010600bc077810d02ba069a014c20104c2417483980f5048e369c7478e23006201fa00ac00507ca005400c8057036600a202bc021063a01c415e4015800a005415a8005004216bc1f280ab00d603cc02b81d300b9015e2d783e5000a03a45be80690b960ad401080f300d648ec0908037803200a2002c00507c2053a002c5af006e043c18c802107ae0f841f2831700e20c2c002405180ae018c42f86ac800b377466d8137000a3e3433d8050800b04dc26a82310fda1fd43f881330f6a1f048de8fbf1bce396472b8e2f000a03446c2904f0cf61154097863a826f13548398e231e8e2b04586403786320d4401083d707c20f94380801920e6388c82490751e8e01642cf831700e20c2c76d8cdb203239ac01b87aa826b0d7c640412981c2531a02ac0ff0dd6063409b8054806f02fca8080368247396c0e58dea82430c5c651411f8e061b6a070c0e10c9a1e541788215107a20d441d87c910ce230407d84210d0201d42df86370c6a4dcc2f5872f114e1b6c8b286e50785042e085921282273e3451490de814719345b84087a946241a037c0a308ce038c0378061004202a2030c0bb048e01841b0808280df1264130802b15f9018603080872a7601ba076d17103121ddc97740dda19a3ca481e867d1b45010608f816c807b037402086630079022e04581ee818f03b40df405f89da017a061c36102e610bc9f394c91211029e361950115a1022e0628523019d01fe7a384951d1d01761a88271001a2bdc1a881b302b2560c13880f7001a2d940ea807f16fa2db43c387350d8608240ba400d96fe003400c80c3018e2de2006d60f08ae2dc43cd805d0b0e15e4367800c80bb044cb079683014e14c43cd821d03620484045872b27ea01741f381f30e9504860ce81f481171bbc10e811b01ee1934b4180a70a6259942bb808b02b235dc20c800308120742045c06d017e2d640458b6682270874b0786f10be9044607b87870032046405f962b1b36055c53881131069029e1978025014d02a6a6e80a880bf525c35b4017802e017a072c01701c900ce00b80328023005c008410f802e4662086c017044903f600b81c881ef005c5bd40f5802e085a079c01703c503c600b825281df005c13540ed802e0642074c0170b41037600b81e881b7005c0d740cf802e0482062c01724bd030e00b81ac8177005c0ec40ab802e2f62050c0171fa1021e00b952e8107005cb04406f802e2152035c017247101a600b861080c7005c07b4061802e2bba02bc017010d014600b806a808b005c5884043802e2f32020c01715e100f600b8c148077005c5f34025802e009200ecb7d03aa192c57b950316d9005e02080c3007600f4007801d2abe005c18c83e507ce01a4021814e802f005c24e82bd054a00ec00e80c3001e557c030808d00820d4402282a701e204e2022c03b0186003caaf801d00e61e64022403b8076005c24e82bd054a00640208351017e082c1c688351052014402b801d2abe30ec62f844713bd015e0208351264a0074aaf8c19183e111c39b403b803201041a880bb002e030c03b8211022a00ec15280bf071a20d441493b900fa014601b932500a100ee00b849d0cd638a470f8df90c2e00ec2fe40418082031404180190142018c05d80c301c601bc02b86090d121a4471e8d2f03664804ac18ddf236a24e4509406f814202ac06191fd0c1203d202bc08301420fbc020c0a10156020c00c806301860f6c0379389227e05ac067804100ae00a2062c46300c50286061806307ce05acb2e801d022201cc2218045818a30d40508c5d16f203841af8044818b02fc00c8b450e6e2dfc1af8c6480c7018c00e80c50222036c07140c58106031205dc01d002e02ea02bc16b00ae030c609926503664504020825a81b7030c1f3860901b5011600c8c5d0e9e028200bc31b0036011406e83e707ca030c163814b0032053c1ef8111003a0ad400b821317b5037602280c3093a19ac007806307c603740038d1900323cf436a8f4d0cb23cc206ec507008b006c02240db8426053a022c0c30106057c02240cf81860712022c0830089031602b806301860b1c0a540c3818a030c231853300a6033c1308c690e2d030e0618019093203141f1826115f9030e061801b11ad033e00d80c2818f) (ReplayFast.packedGroup 6 0x3c6200ac0031c45004600d80050042004489280150b3a0084008907304c200940148027020e0bec87c9105208e0f5488740298632098401a82310fda21d40028003004213dc013810726c644a488c84d900be21b2013c0211d55005618c80210022098401a82310fea1f440048025004e4234894912102760052013c02100223aaa012c0211e2e004600880190049004600880190b4609841b98009203241447478edb0276075c013807500ed0046130803504621fb48b281150d3a1054a44801904c200d411887ef10a2412400883d520b9009600290708047000c72b401f8006379a00ac4ab2865004e3f988bb0fda04cc3518d8502b605c412581e702ba1a9a008c2610cee33342b48ce680130044004800500060c2c188939f0366003a003c003000d004600480050006514a005c0030209001e0d9800680130c441898342800f000c0078271273e16b4006806a8007002400381a502c6067c01080c10005001e0048007062e0094015400780120c5c0048021000e003c012804705360c74008800b08ae004c020816d21160af40a2814700ce47742aa801900b5004e003849900322bf2005c009004a0c7407180470026422c29980530446002a009c0090042001c007802505360c7439480e3093232dc81c81a300c100460048021004a001c007831d0e520c44071808f0026151c0084013804a0c74394804700de422c00c853300b5004651490cd1c1e0fa406e823301761fd40ca887101350026009800906e6001c2e88b7d0f2217c40108351004a01cc04c808d005e007c1ee80150032004200fc007015203da00ac0f914be07dc0a680cd0355004606d82cd0231002600883e300260d440048013000e003c1488021057a362400c800700424174839818100fd004e012802b00230684003c0070022038c13f8277004a37f481e4007800e0a9400982eb05da0d4402840138abe06a40088904800f004400380f08023098400a855f07c600447e6807b06d200aa008c261002a3f34003855f0a9601241f183a703e209841ec93b30476023400a8073057a0aac16782ad0006007c00980e303ee0734008827b0ff641ca008c01105d6047200fc0d50abd004614694cb0021004e13083510426087408d4011871a5304008400784c2001a007cb7f01ee01dc108802300324ad441c87d7001e0464018879b017e007c22180db22ea4ecc33383f5078a21dc0e78b7516ee149c27e80131782024c944401f80ee084400c8119017e256c4ab80f7256a20f43f08835001e007c8d8802900ea03fc01c8234805301dc10880230032046407b92b5107a1f24018811701f6077c5b880ad2c22115c03685270165007e03b80230032046405f80310f361c04287887712ae03dc22b80a30065003e5bf80bf004600c4010801f023203dc03b821100324ad441a91cf23ea089c007864f0f361c0401480330a1e149c5bb8cad0222032466a403381ee256c10892b50ab255fc221803716e100a600c80f70232007c03b8211256a20d48e791f5054a20f43f0806d0d9604fa011c11916fe01dc0188b7d017e03dc40c883b118220f443387c91072221417882110f2a578c4ad895700da008c06d8b710c9a138430d80fb00521a0464d8033015e185c2df805900f217845bb80c303c9008e010803108ae008a019c837119220d4399811f134d00c607b8b79023205845bf402f823203dc00f8795003258ac41a91cf23ea0a9406f80210046110c36592e6804703dc00c80a9000a28aa00fc031004601dc01d801f16920dcc1b680e306ae2ea2011cbd100462f2c10880430f2a007c02282f1005e02fc279851b037a073c6568839107a20d41d1839b015e032c3eb87c900760d844b98055006500be05f8bc9005e04942938045008613cc41c88850fae0bc4108803b06c22f1c217817327ce066435f8126805f00bc5e2804d2bc62f3a026cbc5008601141788211003e2d2402683610d8635f43718095160d01360178b12808b00bc04f8361003e2d2433180e306ce036201dc02f179d00de0708a70805f007c5a4860f00861e540178bc5006e035c0848d27063a03ac5d983bb03761cd42828076806f010c3ca82f1005e007c5a48031014a2ea41bc807700260d5405e402f8046010c3ca801f16922f440588019179658ac05f802f1792146c307810902ad00be00f8b49014a2ea43cd897712e602c45e8870100861654293807710ee58441aa844302522f0a011c02f00460cac01d402f81ae008e058802306560112011cde50085007e130804300622d2400c8bd1017e36cc41c8801003e01cc0078025011a3f3411d8257026a59945e7401f803200c45e880bf1b6620ec460883d10ce20fc010907300861e5405882151692007c03b80231786115c205814f2c1e2f1c33b8bcf06be1b8401740238892368430d8029179e0ee42ee8022803f006402180b1042a2d2400f807d107a1f2407d8b49016201f400c816f06ba00c405f8bc308ae102c0a78bc7003605cc6f0810301a500ce07d8bc308164b345e34031808602c45e88161179500be05c818e805b00140128271034100a6326914e801b0094016800d063a4c149fa80290d3e0c7400c8701000a0c4404888cb133e060c0bf8033016a11da014c02d001a183c00c85f7004200140ce8029057a0c441568c5102aa56d402e8d9e8053))) (q (ReplayFast.packedGroup 4 0xc151800502250006009803504c255ac3fa884b0fda200c000801700960ad400f82bf016e225c0c2401f8022000c00b82990546173c15a80010096004c01a82612ad61fd442585a3001202dc096860704be05240208499075e006481c40178022000c1518299057a005c1238249055608dc00693510139005e15e8da7002609842d18a291d32000c45281d7218d000601a801104c20024001831f04621fd43e887b5002e47640098085003e000424c87d90d5e0a8cb3383a8803f3c5c00bc0170022007c00181b300ed007e0c980e2802f168c01a826104621fd442588dd1dea004e0088003000a0a8a008c3170632098400b8013002200848f78cb6802f004c010801121bd004e18b801b04c228a400980030022008486e8e99114a0a4c4c782bd1b12431a009c2610006004401f956b0fe2204c1b385dd053a28a42ee88a52072019415f91ba80230c5c0088021004600440098003000a3952009c01b04c2134c3f6813300220014001829d04760d9c1b9837506a2002418c80150cf204541148017007a0a9402880130a1e37cc01284b11296393400f8e591c5e344447181c7020205c41034025845201b40ae8ad1014e042a009c6790fe246f42d182610012000c01281230e8a37a47188141038e040409d86c300264622012cdf502f6) (q (ReplayFast.packedGroup 2 0x70c0ac9583001a00b401785cf05a2039c914801d01c5002e002800304a9001e005831d00020014003800a8013000400480ec8017006400287290015001600c831700260c6400a80050021005600182208027000407b83510036530415e8835054a20a49dc40118102505a000c019002a0084000801104c2) (ReplayFast.packedGroup 1 0x647a380210002002c0078005005e000c5368007056a04b40044007800200140018007057a002c00781b302c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38166 : (runProg 6 (evenMask 217) (s38166,get4 s38166 0) p38166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h82 h86 h88 h90 h94 h100 h102 h108
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R (R Z7463 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R (R Z4775 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5630,Z1897,Z1897⟩,⟨Z2686,(R Z6757 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R Z163 u36 36),Z3716,(R (R Z7573 u44 44) u108 108),(R Z163 u36 36)⟩,⟨Z986,(R (R Z4909 u78 78) u93 93),Z986,Z986⟩,⟨Z2115,Z5843,Z2115,Z2115⟩,⟨Z2883,(R Z6916 u82 82),Z2883,Z2883⟩⟩,⟨⟨Z356,Z3982,(R (R Z7808 u44 44) u108 108),Z356⟩,⟨(R u90 Z1264 90),(R Z5070 u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z6182 u82 82),Z2338,Z2338⟩,⟨Z3071,(R (R Z7140 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4360,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5287,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R Z7277 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7504 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4826 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2002,(R (R (R Z5677 u38 38) u93 93) u102 102),Z2002,Z2002⟩,⟨(R u113 Z2731 113),(R Z6799 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3767,(R (R Z7662 u44 44) u108 108),(R u100 Z186 100)⟩,⟨(R Z1021 u88 88),(R Z4954 u93 93),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,Z5869,Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z4038,(R (R Z7844 u44 44) u108 108),Z390⟩,⟨Z1341,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1341,Z1341⟩,⟨Z2364,(R Z6219 u82 82),Z2364,Z2364⟩,⟨Z3115,Z7171,Z3115,Z3115⟩⟩,⟨⟨Z594,(R (R Z4590 u38 38) u102 102),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,(R Z7311 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7530 u88 88),(R u1 Z44 1)⟩,⟨Z939,(R (R Z4868 u38 38) u102 102),Z939,Z939⟩,⟨Z2029,(R (R Z5798 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u86 Z2783 86),(R (R Z6843 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7685,(R u65 Z237 65)⟩,⟨Z1130,(R Z5000 u93 93),Z1130,Z1130⟩,⟨Z2181,Z6007,Z2181,Z2181⟩,⟨Z2966,Z7060,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),(R Z4124 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R Z5190 u78 78),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6332 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,(R (R Z7207 u82 82) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R (R Z5453 u93 93) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7368,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R Z7549 u88 88),(R u65 Z116 65)⟩,⟨Z970,Z4887,Z970,Z970⟩,⟨Z2066,(R (R Z5814 u38 38) u102 102),Z2066,Z2066⟩,⟨(R u127 Z2847 127),(R Z6884 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R (R Z7762 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1188,Z5040,Z1188,Z1188⟩,⟨Z2235,(R (R Z6083 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R Z7093 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4225,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1413 32),Z5244,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2505 u108 108),(R Z6396 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3242 63),(R Z7251 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4744,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1856 100),Z5504,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2658,(R Z6717 u88 88),Z2658,Z2658⟩,⟨Z3456,(R Z7409 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R (R Z7479 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4782,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,Z5639,Z1917,Z1917⟩,⟨(R u100 Z2690 100),(R Z6762 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z173,Z3735,(R (R Z7618 u44 44) u108 108),Z173⟩,⟨Z990,(R Z4919 u78 78),Z990,Z990⟩,⟨Z2122,Z5848,Z2122,Z2122⟩,⟨Z2891,(R Z6947 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z366,Z3992,Z7816,Z366⟩,⟨(R Z1287 u93 93),(R (R Z5090 u78 78) u93 93),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2344,(R Z6196 u82 82),Z2344,Z2344⟩,⟨Z3082,(R (R Z7153 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z562,(R Z4366 u126 126),Z562,Z562⟩,⟨(R u32 Z1623 32),Z5294,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2535 113),Z6558,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7508 u88 88),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4832,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2007,(R Z5702 u93 93),Z2007,Z2007⟩,⟨(R u113 Z2739 113),(R Z6804 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,Z7669,(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),Z4963,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R (R Z5935 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u49 Z2932 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4048 u126 126),(R (R Z7848 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1349,(R (R (R Z5161 u38 38) u78 78) u102 102),Z1349,Z1349⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6226 u82 82),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R Z3121 u108 108),(R Z7181 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z605,(R (R Z4598 u38 38) u102 102),Z605,Z605⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5434 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),Z6623,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3322,(R Z7317 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z949,(R (R Z4872 u38 38) u102 102),Z949,Z949⟩,⟨Z2040,(R (R Z5802 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u63 Z2808 63),(R (R Z6864 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z247,Z3847,Z7745,Z247⟩,⟨(R Z1153 u31 31),(R (R Z5023 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2185 u108 108),(R (R Z6012 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2990 u26 26),Z7074,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4155 u38 38) u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5213 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2468,(R Z6356 u88 88),Z2468,Z2468⟩,⟨(R Z3200 u30 30),(R (R Z7211 u82 82) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z686,Z4678,Z686,Z686⟩,⟨(R u100 Z1798 100),(R (R Z5476 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2621 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,Z7381,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7553 u88 88),(R u65 Z127 65)⟩,⟨Z974,(R Z4893 u126 126),Z974,Z974⟩,⟨(R Z2080 u102 102),Z5818,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2855,Z6892,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3879,Z7767,(R u79 Z328 79)⟩,⟨Z1192,Z5047,Z1192,Z1192⟩,⟨(R Z2240 u108 108),(R Z6103 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),Z7112,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4238,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),(R Z5251 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2514 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z7255 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4750 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5508 u126 126),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2670 u36 36),Z6727,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,Z7427,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7483,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z4804 u38 38) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1922 u102 102),Z5648,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2695,(R (R Z6774 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z178,Z3758,Z7646,Z178⟩,⟨Z1004,(R (R Z4928 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2131,Z5854,Z2131,Z2131⟩,⟨Z2902,(R Z6955 u88 88),Z2902,Z2902⟩⟩,⟨⟨Z375,(R Z4004 u93 93),(R (R Z7826 u44 44) u108 108),Z375⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5099 u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2349,(R Z6204 u82 82),Z2349,Z2349⟩,⟨(R Z3094 u44 44),Z7162,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z576,(R (R Z4436 u38 38) u102 102),Z576,Z576⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5299,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u113 Z2539 113),Z6568,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7289 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7522 u88 88),(R u1 Z36 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4837 u126 126),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2015,(R (R Z5790 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2750,Z6814,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z212 1),Z3800,(R (R Z7673 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1065,(R (R Z4982 u38 38) u102 102),Z1065,Z1065⟩,⟨Z2167,(R Z5963 u82 82),Z2167,Z2167⟩,⟨(R u113 Z2947 113),Z7033,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4074 u93 93),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1362 u31 31),(R Z5166 u78 78),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6268,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3126 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4608 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1737 u38 38),(R Z5442 u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R (R Z7338 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z87 u82 82)⟩,⟨Z960,Z4876,Z960,Z960⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5806 u38 38) u102 102) u126 126),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2821 63),Z6873,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3858,Z7751,(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,(R (R Z5027 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2189,Z6023,Z2189,Z2189⟩,⟨(R u90 Z3001 90),Z7080,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z5219,Z1394,Z1394⟩,⟨(R Z2479 u44 44),(R Z6375 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3232 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4726 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1808,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7391 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3694,(R (R (R Z7558 u44 44) u88 88) u108 108),Z139⟩,⟨Z978,Z4899,Z978,Z978⟩,⟨Z2104,Z5824,Z2104,Z2104⟩,⟨Z2865,Z6898,Z2865,Z2865⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R (R Z7777 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u32 Z1202 32),(R Z5055 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2301,(R (R Z6151 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u127 Z3050 127),Z7130,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4252 u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R (R Z5277 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2522 49),Z6454,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R Z7264 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5618 u38 38) u102 102),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2678,Z6738,Z2678,Z2678⟩,⟨Z3491,Z7445,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4809,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1989,(R (R (R Z5672 u38 38) u93 93) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2707 49),(R Z6793 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3762,Z7651,(R u100 Z182 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4934,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R Z2909 u88 88),(R (R Z6996 u44 44) u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z379,Z4020,(R (R Z7835 u44 44) u108 108),Z379⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5125 u78 78),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2355,(R Z6212 u82 82),Z2355,Z2355⟩,⟨Z3099,(R (R Z7166 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4480 u38 38) u93 93) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5306 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6595,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z7293 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4845 u93 93),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2024,(R (R Z5794 u38 38) u102 102),Z2024,Z2024⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6824 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R (R Z7679 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u86 Z1112 86),Z4989,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2171,Z5990,Z2171,Z2171⟩,⟨(R u113 Z2956 113),(R Z7043 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4088 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1370,(R Z5180 u78 78),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6295 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3140 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R (R Z4615 u38 38) u102 102),Z618,Z618⟩,⟨Z1765,(R Z5448 u93 93),Z1765,Z1765⟩,⟨Z2594,Z6666,Z2594,Z2594⟩,⟨Z3372,Z7359,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R Z7545 u88 88),(R u1 Z92 1)⟩,⟨Z965,(R Z4882 u126 126),Z965,Z965⟩,⟨(R u100 Z2062 100),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2837 127),(R (R Z6877 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3864,Z7758,(R u86 Z285 86)⟩,⟨(R Z1179 u88 88),Z5034,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6035 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3011 90),(R Z7088 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z459,(R (R Z4218 u38 38) u102 102),Z459,Z459⟩,⟨Z1402,(R (R Z5238 u38 38) u102 102),Z1402,Z1402⟩,⟨(R Z2501 u108 108),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3237 63),(R Z7234 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4738,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1848 100),Z5495,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z6703,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7404 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3703,(R Z7563 u88 88),Z152⟩,⟨Z982,(R Z4903 u126 126),Z982,Z982⟩,⟨Z2109,Z5828,Z2109,Z2109⟩,⟨Z2872,(R Z6905 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3938 u38 38) u102 102),(R (R Z7789 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1251,(R (R (R Z5064 u38 38) u78 78) u102 102),Z1251,Z1251⟩,⟨Z2327,Z6163,Z2327,Z2327⟩,⟨(R u127 Z3061 127),Z7134,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4336 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1440,(R (R Z5281 u38 38) u102 102),Z1440,Z1440⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4767 u78 78) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R (R Z5622 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2682,(R (R Z6750 u82 82) u88 88),Z2682,Z2682⟩,⟨Z3498,Z7451,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7466,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4777,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z5634,Z1911,Z1911⟩,⟨(R u100 Z2687 100),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3718,(R (R Z7592 u44 44) u108 108),(R Z164 u36 36)⟩,⟨Z987,(R (R (R Z4912 u38 38) u78 78) u102 102),Z987,Z987⟩,⟨Z2116,Z5844,Z2116,Z2116⟩,⟨Z2884,(R Z6918 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z357,Z3983,(R (R Z7809 u44 44) u108 108),Z357⟩,⟨(R u90 Z1265 90),(R Z5071 u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨Z3073,Z7143,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),Z4361,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5289,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2532 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7505 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4829 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2003,(R (R (R Z5678 u38 38) u93 93) u102 102),Z2003,Z2003⟩,⟨(R u113 Z2732 113),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3773,Z7665,(R u100 Z187 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4957 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,(R Z5870 u126 126),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z392,Z4040,(R (R Z7845 u44 44) u108 108),Z392⟩,⟨Z1343,(R (R (R Z5158 u38 38) u78 78) u102 102),Z1343,Z1343⟩,⟨Z2367,(R Z6220 u82 82),Z2367,Z2367⟩,⟨(R Z3118 u108 108),(R (R Z7174 u82 82) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z599,(R (R Z4592 u38 38) u102 102),Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5311 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6616,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,(R Z7313 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7531 u88 88),(R u1 Z45 1)⟩,⟨Z940,(R (R Z4869 u38 38) u102 102),Z940,Z940⟩,⟨Z2030,(R (R Z5799 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u86 Z2792 86),Z6844,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R Z7736 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1132,(R (R Z5001 u93 93) u126 126),Z1132,Z1132⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨Z2977,(R (R Z7063 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4142 u78 78) u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5191 u78 78) u126 126),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6343,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R (R Z7208 u82 82) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),Z4638,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1789 u36 36),(R (R Z5473 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2607 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,Z7370,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R Z7550 u88 88),(R u65 Z117 65)⟩,⟨Z971,(R Z4888 u126 126),Z971,Z971⟩,⟨(R u100 Z2073 100),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2849 127),(R Z6887 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,Z7763,(R u15 Z315 15)⟩,⟨Z1189,Z5042,Z1189,Z1189⟩,⟨(R Z2236 u108 108),(R (R Z6084 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),(R Z7094 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4227,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u49 Z2509 49),(R Z6398 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4747,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1857 100),(R Z5505 u126 126),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,⟨Z3458,(R Z7410 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R (R Z7480 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4783 u126 126),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1918 u102 102),Z5640,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2691,(R Z6763 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z174 100),Z3739,(R (R Z7624 u44 44) u108 108),(R u100 Z174 100)⟩,⟨Z992,Z4922,Z992,Z992⟩,⟨Z2125,Z5850,Z2125,Z2125⟩,⟨Z2896,(R Z6949 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z369,Z3998,(R (R Z7823 u44 44) u108 108),Z369⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2345,(R Z6198 u82 82),Z2345,Z2345⟩,⟨Z3086,Z7154,Z3086,Z3086⟩⟩,⟨⟨Z565,(R Z4368 u126 126),Z565,Z565⟩,⟨(R u32 Z1624 32),Z5295,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7509 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4834,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,(R Z5705 u93 93),Z2009,Z2009⟩,⟨(R u113 Z2743 113),(R Z6805 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3795,Z7670,(R u1 Z199 1)⟩,⟨(R u86 Z1052 86),Z4964,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2155,Z5947,Z2155,Z2155⟩,⟨(R u113 Z2940 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z401,Z4061,Z7850,Z401⟩,⟨Z1350,(R (R (R Z5162 u38 38) u78 78) u102 102),Z1350,Z1350⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6227 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R Z3122 u108 108),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z608,(R (R Z4600 u38 38) u102 102),Z608,Z608⟩,⟨(R (R Z1734 u36 36) u38 38),Z5439,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z7318 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7536 u88 88),(R u65 Z66 65)⟩,⟨Z950,(R (R Z4873 u38 38) u102 102),Z950,Z950⟩,⟨Z2050,(R (R Z5803 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u63 Z2811 63),Z6865,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3848,Z7746,Z258⟩,⟨(R Z1154 u31 31),(R (R Z5024 u38 38) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2186 u108 108),Z6015,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2991 u26 26),Z7075,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4160 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R Z2476 u44 44),(R Z6362 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3201 u30 30),(R (R Z7212 u82 82) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨(R u100 Z1799 100),(R (R Z5477 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2622 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R (R Z7388 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R Z7554 u88 88),(R u65 Z128 65)⟩,⟨Z975,Z4894,Z975,Z975⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨Z2859,Z6894,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3880,Z7768,(R u79 Z331 79)⟩,⟨(R u32 Z1199 32),Z5051,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2241,(R Z6115 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4242,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1424 90),(R Z5255 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z7256 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4751 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5589 u38 38) u93 93) u102 102),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2671 u36 36),Z6730,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,(R (R Z7429 u44 44) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z7489 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4805,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z5650,Z1923,Z1923⟩,⟨Z2700,Z6775,Z2700,Z2700⟩⟩,⟨⟨Z179,Z3759,(R (R Z7647 u44 44) u108 108),Z179⟩,⟨Z1005,Z4929,Z1005,Z1005⟩,⟨Z2133,Z5855,Z2133,Z2133⟩,⟨Z2906,Z6974,Z2906,Z2906⟩⟩,⟨⟨Z376,(R (R Z4014 u38 38) u102 102),Z7829,Z376⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5100 u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2351,(R Z6207 u82 82),Z2351,Z2351⟩,⟨(R Z3095 u44 44),(R (R Z7163 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z579,Z4446,Z579,Z579⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5300,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u113 Z2540 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7290 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7523 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4840 u38 38) u93 93) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2016,(R (R Z5791 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2753,Z6817,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z7674,(R u1 Z213 1)⟩,⟨(R Z1075 u93 93),Z4983,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2168,Z5970,Z2168,Z2168⟩,⟨(R u113 Z2952 113),Z7035,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4085 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1364 u31 31),(R Z5170 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6274 u44 44) u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3127 63),(R Z7190 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4610 u38 38) u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1752 100),(R (R (R Z5445 u38 38) u93 93) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2573 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z7340,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7542 u88 88),Z88⟩,⟨Z961,Z4877,Z961,Z961⟩,⟨(R Z2055 u36 36),(R (R Z5807 u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2824 63),(R (R Z6874 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3860,Z7752,(R (R Z272 u22 22) u38 38)⟩,⟨Z1174,(R (R (R Z5028 u38 38) u102 102) u126 126),Z1174,Z1174⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨Z3005,(R Z7083 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z450 65),(R Z4206 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1399 32),Z5220,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2494,(R Z6378 u88 88),Z2494,Z2494⟩,⟨(R u63 Z3233 63),(R Z7230 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4733 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1817,Z5484,Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7399 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R (R (R Z7559 u44 44) u88 88) u108 108),Z141⟩,⟨Z979,(R Z4900 u126 126),Z979,Z979⟩,⟨Z2105,Z5825,Z2105,Z2105⟩,⟨Z2866,Z6899,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7780,(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),(R Z5056 u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2318,(R (R Z6152 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3051 127),Z7131,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4333 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1434 90),(R (R Z5278 u38 38) u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2524 49),Z6467,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5619 u38 38) u102 102),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 Z2679 100),(R (R Z6743 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3493,Z7446,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z7498 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z789 79),Z4810,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1990,(R (R (R Z5673 u38 38) u93 93) u102 102),Z1990,Z1990⟩,⟨(R u49 Z2717 49),(R Z6794 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3763,Z7653,(R u100 Z183 100)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4935,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2141,(R Z5859 u126 126),Z2141,Z2141⟩,⟨(R Z2910 u88 88),Z6997,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z380,Z4028,(R (R Z7836 u44 44) u108 108),Z380⟩,⟨(R u90 Z1330 90),(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2358,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2358,Z2358⟩,⟨Z3106,Z7167,Z3106,Z3106⟩⟩,⟨⟨(R Z590 u44 44),(R Z4490 u93 93),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6608,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R Z7307 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7527 u88 88),(R u1 Z41 1)⟩,⟨Z917,(R Z4846 u93 93),Z917,Z917⟩,⟨Z2025,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2025,Z2025⟩,⟨(R (R Z2777 u22 22) u38 38),Z6825,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R (R Z7680 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4990 u126 126),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2172,Z5994,Z2172,Z2172⟩,⟨(R u113 Z2958 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z5183 u78 78),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6310,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4616 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R Z5450 u93 93),Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3373,Z7360,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R Z7546 u88 88),(R u1 Z101 1)⟩,⟨Z966,Z4884,Z966,Z966⟩,⟨(R u100 Z2063 100),(R (R Z5811 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z2840 127),Z6880,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3866,(R (R Z7759 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5035 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6036 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3012 u126 126),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z463,(R (R Z4219 u38 38) u102 102),Z463,Z463⟩,⟨Z1404,Z5239,Z1404,Z1404⟩,⟨(R Z2502 u108 108),(R Z6387 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7235 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4739 u93 93),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1850 100),Z5496,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3451,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z153,Z3704,(R Z7564 u88 88),Z153⟩,⟨Z983,(R Z4904 u78 78),Z983,Z983⟩,⟨Z2110,(R Z5834 u126 126),Z2110,Z2110⟩,⟨Z2875,(R Z6907 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z349,(R (R Z3939 u38 38) u102 102),(R (R Z7790 u44 44) u108 108),Z349⟩,⟨Z1254,(R Z5065 u78 78),Z1254,Z1254⟩,⟨Z2328,(R Z6174 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3062 127),Z7135,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4356,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1445 u96 96),(R (R Z5282 u38 38) u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z7274 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4769,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R (R Z5623 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2683 100),(R Z6751 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3500,Z7453,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R (R Z7469 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z758,Z4780,Z758,Z758⟩,⟨Z1912,Z5635,Z1912,Z1912⟩,⟨Z2688,(R Z6760 u82 82),Z2688,Z2688⟩⟩,⟨⟨(R Z165 u36 36),Z3719,(R (R Z7613 u44 44) u108 108),(R Z165 u36 36)⟩,⟨Z988,(R Z4917 u78 78),Z988,Z988⟩,⟨Z2119,Z5845,Z2119,Z2119⟩,⟨Z2886,(R (R Z6927 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z359,Z3984,(R (R Z7810 u44 44) u108 108),Z359⟩,⟨(R u90 Z1271 90),(R (R Z5072 u78 78) u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2342,(R Z6186 u82 82),Z2342,Z2342⟩,⟨Z3075,(R (R Z7147 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),Z4362,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5290,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z7279 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R Z7506 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4830,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,(R Z5680 u93 93),Z2004,Z2004⟩,⟨(R u113 Z2733 113),(R Z6802 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z188,Z3774,Z7667,Z188⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z2146,(R Z5871 u126 126),Z2146,Z2146⟩,⟨(R u49 Z2929 49),Z7018,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z394,Z4044,(R (R Z7846 u44 44) u108 108),Z394⟩,⟨Z1344,(R (R (R Z5159 u38 38) u78 78) u102 102),Z1344,Z1344⟩,⟨(R Z2369 u38 38),(R Z6222 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3119,(R Z7176 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z602,(R (R Z4594 u38 38) u102 102),Z602,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6619,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7532 u88 88),(R u65 Z62 65)⟩,⟨Z941,(R (R Z4870 u38 38) u102 102),Z941,Z941⟩,⟨Z2038,(R (R Z5800 u38 38) u102 102),Z2038,Z2038⟩,⟨(R (R Z2800 u102 102) u126 126),Z6847,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7739,(R u65 Z239 65)⟩,⟨Z1136,(R (R Z5021 u38 38) u102 102),Z1136,Z1136⟩,⟨(R Z2183 u108 108),(R (R Z6010 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2987 u26 26),Z7066,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4153 u38 38) u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5209,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R (R Z7209 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4648 u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u100 Z1796 100),(R (R Z5474 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2609 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,Z7375,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7551 u88 88),(R u65 Z118 65)⟩,⟨Z972,Z4890,Z972,Z972⟩,⟨(R u100 Z2074 100),(R (R (R Z5816 u38 38) u102 102) u126 126),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z2850 127),Z6888,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3876,Z7765,(R u15 Z318 15)⟩,⟨(R u32 Z1190 32),Z5043,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2237 u108 108),Z6095,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3030 63),Z7108,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4232,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1418 u26 26),(R Z5246 u126 126),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z7253 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4748,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1860 100),Z5506,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2668 u36 36),Z6721,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R (R Z7481 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4800,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z5643,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2692 100),Z6767,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3746,(R (R Z7625 u44 44) u108 108),(R u100 Z176 100)⟩,⟨Z995,Z4924,Z995,Z995⟩,⟨Z2128,(R Z5851 u126 126),Z2128,Z2128⟩,⟨Z2897,(R Z6952 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z372,Z4000,(R (R Z7824 u44 44) u108 108),Z372⟩,⟨(R u90 Z1317 90),(R Z5094 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,(R Z6202 u82 82),Z2347,Z2347⟩,⟨(R Z3092 u44 44),(R (R Z7158 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z567,(R Z4422 u93 93),Z567,Z567⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5296,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u113 Z2537 113),Z6562,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7510 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4835,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2010,(R (R Z5707 u93 93) u126 126),Z2010,Z2010⟩,⟨(R u113 Z2744 113),Z6812,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,Z7671,(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),(R Z4965 u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2156,Z5959,Z2156,Z2156⟩,⟨(R u113 Z2943 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4063,Z7852,(R Z402 u88 88)⟩,⟨Z1355,(R (R (R Z5163 u38 38) u78 78) u102 102),Z1355,Z1355⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z6230 u82 82),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R Z3123 u108 108),(R Z7184 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z612,(R (R Z4602 u38 38) u102 102),Z612,Z612⟩,⟨(R (R Z1735 u36 36) u38 38),Z5440,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7319 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7537 u88 88),(R u65 Z68 65)⟩,⟨Z951,(R (R Z4874 u38 38) u102 102),Z951,Z951⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5804 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6869 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3849,(R (R Z7749 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R Z1155 u31 31),(R (R Z5025 u38 38) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨Z2994,(R (R Z7077 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨(R Z2477 u44 44),(R Z6372 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3202 u30 30),(R (R Z7213 u82 82) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),Z4714,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1800 100),(R (R Z5478 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2623 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R (R Z7389 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R Z7556 u88 88),(R u65 Z129 65)⟩,⟨Z976,(R Z4897 u126 126),Z976,Z976⟩,⟨Z2084,Z5820,Z2084,Z2084⟩,⟨Z2860,(R (R Z6896 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7769,(R u79 Z334 79)⟩,⟨(R u32 Z1200 32),Z5052,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z7114,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4244,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1428,(R Z5256 u93 93),Z1428,Z1428⟩,⟨(R u49 Z2518 49),Z6438,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4753 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1867 100),(R Z5596 u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2672 u36 36),(R Z6731 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3488,Z7431,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7491 u88 88),(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4806,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1977,(R Z5651 u126 126),Z1977,Z1977⟩,⟨(R u49 Z2705 49),Z6776,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3760,Z7648,(R u100 Z180 100)⟩,⟨Z1006,Z4930,Z1006,Z1006⟩,⟨Z2134,(R Z5856 u126 126),Z2134,Z2134⟩,⟨(R Z2907 u88 88),Z6975,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z377,(R (R Z4016 u38 38) u102 102),(R (R Z7833 u44 44) u108 108),Z377⟩,⟨(R u90 Z1324 90),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2352,(R Z6210 u82 82),Z2352,Z2352⟩,⟨(R Z3096 u44 44),(R (R Z7164 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z586,Z4458,Z586,Z586⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5303,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2541,(R (R Z6583 u44 44) u108 108),Z2541,Z2541⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7291 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7524 u88 88),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),(R Z4841 u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2019,(R (R Z5792 u38 38) u102 102),Z2019,Z2019⟩,⟨Z2755,Z6819,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3811,Z7677,(R u65 Z221 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z4987,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2169,Z5978,Z2169,Z2169⟩,⟨(R u113 Z2953 113),(R Z7037 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R (R Z4086 u38 38) u102 102),Z406,Z406⟩,⟨(R Z1366 u31 31),(R Z5175 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,(R (R Z6275 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3128 63),(R Z7192 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4612 u38 38) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u100 Z1753 100),(R Z5446 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2575 113),Z6660,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7355,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R Z7543 u88 88),(R u1 Z90 1)⟩,⟨Z963,Z4879,Z963,Z963⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5808 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3861,(R (R Z7754 u44 44) u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5029,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨(R u90 Z3006 90),(R Z7085 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4208 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1400 32),(R Z5221 u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2495,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2495,Z2495⟩,⟨(R u63 Z3234 63),(R Z7231 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4734,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1845 100),(R Z5487 u126 126),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2634 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z7401 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3697,(R (R (R Z7560 u44 44) u88 88) u108 108),Z146⟩,⟨Z980,Z4901,Z980,Z980⟩,⟨Z2107,Z5826,Z2107,Z2107⟩,⟨Z2870,Z6900,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7787 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1235,(R Z5058 u78 78),Z1235,Z1235⟩,⟨Z2319,Z6158,Z2319,Z2319⟩,⟨(R u127 Z3056 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4334 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1435 90),(R (R Z5279 u38 38) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2525 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z7269 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4765 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R (R Z5620 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2680,Z6744,Z2680,Z2680⟩,⟨Z3495,(R (R Z7448 u44 44) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7502 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4811,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1998,(R (R (R Z5674 u38 38) u93 93) u102 102),Z1998,Z1998⟩,⟨(R u49 Z2719 49),(R Z6796 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z184,Z3764,(R (R Z7655 u44 44) u108 108),Z184⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4936 u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2142,Z5860,Z2142,Z2142⟩,⟨(R Z2911 u88 88),Z6998,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z383,Z4034,Z7839,Z383⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5135 u78 78) u93 93),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2360,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2360,Z2360⟩,⟨Z3108,Z7169,Z3108,Z3108⟩⟩,⟨⟨(R Z591 u44 44),(R Z4502 u93 93),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R Z7308 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7528 u88 88),(R u1 Z42 1)⟩,⟨Z922,(R Z4847 u93 93),Z922,Z922⟩,⟨Z2027,(R (R Z5796 u38 38) u102 102),Z2027,Z2027⟩,⟨(R (R Z2778 u22 22) u38 38),Z6826,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R (R Z7681 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4993 u38 38) u93 93) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2179,Z5998,Z2179,Z2179⟩,⟨Z2961,(R Z7054 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4110,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,(R Z5184 u78 78),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6330 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4618 u38 38) u102 102) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),(R Z5451 u93 93),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),Z6672,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z7362,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u1 Z104 1)⟩,⟨Z967,Z4885,Z967,Z967⟩,⟨Z2064,(R (R Z5812 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u127 Z2841 127),Z6881,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3868,(R (R Z7760 u44 44) u108 108),Z300⟩,⟨Z1181,Z5038,Z1181,Z1181⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨Z3018,(R Z7091 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z472,(R (R Z4220 u38 38) u102 102),Z472,Z472⟩,⟨(R u32 Z1411 32),Z5241,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2503 u108 108),(R Z6390 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3239 63),(R Z7249 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4742 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1851 100),Z5499,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2647,Z6713,Z2647,Z2647⟩,⟨Z3452,(R Z7407 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3706,(R Z7565 u88 88),Z158⟩,⟨Z984,(R Z4906 u78 78),Z984,Z984⟩,⟨Z2112,(R Z5836 u126 126),Z2112,Z2112⟩,⟨Z2878,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z353,(R Z3978 u78 78),Z7796,Z353⟩,⟨(R Z1259 u26 26),(R Z5066 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,(R (R Z6178 u82 82) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3063 127),Z7136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4357,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1468 u30 30) u31 31),(R (R Z5283 u38 38) u102 102),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2529 113),Z6538,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R Z7275 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4771,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5624 u38 38) u102 102) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2684,(R Z6752 u82 82),Z2684,Z2684⟩,⟨Z3505,(R (R Z7456 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7472,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4781,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,Z5638,Z1913,Z1913⟩,⟨(R u100 Z2689 100),(R Z6761 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z172,Z3722,Z7615,Z172⟩,⟨Z989,(R Z4918 u78 78),Z989,Z989⟩,⟨Z2121,Z5847,Z2121,Z2121⟩,⟨Z2888,(R (R Z6941 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z365,Z3990,(R (R Z7811 u44 44) u108 108),Z365⟩,⟨Z1277,(R Z5089 u78 78),Z1277,Z1277⟩,⟨Z2343,(R Z6194 u82 82),Z2343,Z2343⟩,⟨Z3080,Z7150,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),Z4363,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5291 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z7282 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4831,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2006,(R Z5694 u93 93),Z2006,Z2006⟩,⟨(R u113 Z2738 113),(R Z6803 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3793,(R (R Z7668 u44 44) u108 108),Z194⟩,⟨Z1037,Z4962,Z1037,Z1037⟩,⟨Z2153,(R Z5872 u126 126),Z2153,Z2153⟩,⟨(R u49 Z2930 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z397,(R Z4046 u126 126),(R (R Z7847 u44 44) u108 108),Z397⟩,⟨Z1345,(R (R (R Z5160 u38 38) u78 78) u102 102),Z1345,Z1345⟩,⟨Z2375,(R Z6223 u82 82),Z2375,Z2375⟩,⟨(R Z3120 u108 108),(R Z7179 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z603,(R (R Z4596 u38 38) u102 102),Z603,Z603⟩,⟨Z1712,(R Z5431 u93 93),Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z6622,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z7316 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7533 u88 88),(R u65 Z63 65)⟩,⟨Z948,(R (R Z4871 u38 38) u102 102),Z948,Z948⟩,⟨Z2039,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2039,Z2039⟩,⟨Z2806,(R (R Z6851 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z244,Z3832,(R (R Z7743 u44 44) u108 108),Z244⟩,⟨(R Z1150 u31 31),(R (R Z5022 u38 38) u102 102),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2184 u108 108),(R (R Z6011 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2989 u26 26),(R Z7068 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4154 u38 38) u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5210 u93 93),Z1388,Z1388⟩,⟨Z2454,(R Z6354 u88 88),Z2454,Z2454⟩,⟨(R Z3199 u30 30),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z676,Z4658,Z676,Z676⟩,⟨(R u100 Z1797 100),(R (R Z5475 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z7378 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z126 65)⟩,⟨Z973,Z4891,Z973,Z973⟩,⟨(R u100 Z2075 100),Z5817,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z2852 127),Z6891,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,Z7766,(R u15 Z320 15)⟩,⟨(R u32 Z1191 32),Z5044,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2238 u108 108),(R Z6102 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),Z7111,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4234,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1422 90),(R (R (R Z5249 u38 38) u93 93) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),Z6414,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R Z7254 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4749,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u100 Z1863 100),(R Z5507 u126 126),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2669,(R (R Z6726 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3462,Z7425,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R (R Z7482 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4801 u93 93),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z5647,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2693 100),Z6772,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3756,Z7630,(R u100 Z177 100)⟩,⟨Z996,(R Z4925 u93 93),Z996,Z996⟩,⟨Z2130,Z5853,Z2130,Z2130⟩,⟨Z2899,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2899,Z2899⟩⟩,⟨⟨Z374,(R Z4002 u93 93),(R (R Z7825 u44 44) u108 108),Z374⟩,⟨(R u90 Z1318 90),(R Z5098 u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2348,(R Z6203 u82 82),Z2348,Z2348⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨Z568,(R (R Z4434 u38 38) u102 102),Z568,Z568⟩,⟨(R u32 (R (R Z1628 u30 30) u31 31) 32),(R Z5297 u126 126),(R u32 (R (R Z1628 u30 30) u31 31) 32),(R u32 (R (R Z1628 u30 30) u31 31) 32)⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7511 u88 88),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4836,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2013,(R (R Z5789 u38 38) u102 102),Z2013,Z2013⟩,⟨(R u113 Z2745 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,Z7672,(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),(R Z4979 u93 93),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2158 u44 44),(R Z5962 u82 82),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2946 113),Z7031,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4064,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1361,(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),Z1361,Z1361⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6256,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3125 63),(R Z7185 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4606 u38 38) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1736 u36 36),Z5441,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z7336,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7539 u88 88),(R u65 Z70 65)⟩,⟨Z952,(R (R (R Z4875 u38 38) u102 102) u126 126),Z952,Z952⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5805 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,Z7750,(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,(R (R Z5026 u38 38) u102 102),Z1167,Z1167⟩,⟨(R Z2188 u108 108),Z6022,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z2995 90),Z7079,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨Z2478,(R Z6374 u88 88),Z2478,Z2478⟩,⟨(R Z3203 u30 30),(R (R Z7214 u82 82) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),Z4722,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1801 100),(R (R Z5479 u38 38) u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2624 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R (R Z7390 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z977,Z4898,Z977,Z977⟩,⟨Z2096,(R Z5822 u126 126),Z2096,Z2096⟩,⟨Z2862,Z6897,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z335 79),Z3882,Z7774,(R u79 Z335 79)⟩,⟨Z1201,Z5054,Z1201,Z1201⟩,⟨Z2300,(R (R Z6150 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z7117,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R Z4250 u126 126),Z512,Z512⟩,⟨Z1429,(R (R Z5257 u93 93) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2521 49),Z6442,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),(R Z7262 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4756 u78 78) u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5617 u38 38) u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2673 u36 36),(R Z6734 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3489,Z7444,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R Z7494 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4807,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1978,(R Z5652 u126 126),Z1978,Z1978⟩,⟨(R u49 Z2706 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z181,Z3761,Z7650,Z181⟩,⟨Z1016,Z4933,Z1016,Z1016⟩,⟨Z2135,Z5857,Z2135,Z2135⟩,⟨(R Z2908 u88 88),(R (R Z6977 u44 44) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z378,Z4018,(R (R Z7834 u44 44) u108 108),Z378⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5124 u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2354,(R Z6211 u82 82),Z2354,Z2354⟩,⟨(R Z3097 u44 44),(R (R Z7165 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4478 u38 38) u93 93) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5304,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7292 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7525 u88 88),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R Z4843 u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2022,(R (R Z5793 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2764,Z6822,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R (R Z7678 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z4988,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2170,Z5982,Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4087 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R Z5179 u78 78),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6276 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3136 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4613 u38 38) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1763 u102 102),(R Z5447 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2593 u82 82),Z6662,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,(R (R Z7357 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R Z7544 u88 88),(R u1 Z91 1)⟩,⟨Z964,Z4881,Z964,Z964⟩,⟨(R u100 Z2061 100),(R (R Z5809 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2834 127),(R (R Z6876 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3863,Z7755,(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),Z5030,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6034 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u90 Z3007 90),(R Z7087 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z455,(R (R Z4217 u38 38) u102 102),Z455,Z455⟩,⟨(R u32 Z1401 32),(R Z5235 u93 93),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2496,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2496,Z2496⟩,⟨(R u63 Z3235 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4736,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1847 100),Z5491,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),Z6700,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7403 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z147,Z3699,(R Z7561 u88 88),Z147⟩,⟨Z981,(R Z4902 u126 126),Z981,Z981⟩,⟨Z2108,(R Z5827 u126 126),Z2108,Z2108⟩,⟨Z2871,(R (R Z6903 u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),(R Z3927 u93 93),(R (R Z7788 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1247,(R Z5060 u78 78),Z1247,Z1247⟩,⟨Z2326,Z6162,Z2326,Z2326⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4335 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1436 90),(R (R Z5280 u38 38) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2526 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7271 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R (R Z5621 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u100 Z2681 100),(R Z6748 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,Z7450,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7503 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4812 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R (R (R Z5676 u38 38) u93 93) u102 102),Z2001,Z2001⟩,⟨(R u113 Z2727 113),(R Z6798 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3765,Z7660,(R u100 Z185 100)⟩,⟨(R Z1020 u82 82),Z4953,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2143,Z5864,Z2143,Z2143⟩,⟨Z2912,Z7007,Z2912,Z2912⟩⟩,⟨⟨Z386,Z4036,(R (R Z7843 u44 44) u108 108),Z386⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5136 u78 78) u93 93),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2361,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2361,Z2361⟩,⟨Z3112,Z7170,Z3112,Z3112⟩⟩,⟨⟨Z593,(R (R Z4510 u93 93) u126 126),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7310 u88 88),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7529 u88 88),(R u1 Z43 1)⟩,⟨Z937,(R (R Z4848 u93 93) u126 126),Z937,Z937⟩,⟨Z2028,(R (R Z5797 u38 38) u102 102),Z2028,Z2028⟩,⟨(R (R Z2779 u22 22) u38 38),Z6842,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,Z7684,(R u65 Z233 65)⟩,⟨Z1129,(R Z4999 u93 93),Z1129,Z1129⟩,⟨Z2180,Z5999,Z2180,Z2180⟩,⟨Z2965,Z7058,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),(R Z4122 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,(R Z5187 u78 78),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6331 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7206 u82 82) u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4619 u38 38) u102 102) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),(R Z5452 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R (R Z7365 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R Z7548 u88 88),(R u65 Z115 65)⟩,⟨Z969,Z4886,Z969,Z969⟩,⟨Z2065,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2065,Z2065⟩,⟨(R u127 Z2846 127),Z6882,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R (R Z7761 u44 44) u108 108),(R u15 Z308 15)⟩,⟨(R u32 Z1187 32),Z5039,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2230,(R (R Z6082 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R Z7092 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4224,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1412 32),Z5243,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2504,(R Z6395 u88 88),Z2504,Z2504⟩,⟨(R u63 Z3241 63),(R Z7250 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4743,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),Z5503,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2652,(R Z6714 u82 82),Z2652,Z2652⟩,⟨Z3454,(R Z7408 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z162,Z3707,(R Z7566 u88 88),Z162⟩,⟨Z985,(R Z4908 u78 78),Z985,Z985⟩,⟨Z2113,Z5839,Z2113,Z2113⟩,⟨Z2881,(R Z6914 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z354,Z3981,(R (R Z7798 u44 44) u108 108),Z354⟩,⟨(R Z1260 u26 26),(R Z5069 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,(R (R Z6179 u82 82) u88 88),Z2330,Z2330⟩,⟨Z3068,Z7137,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4359,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R (R Z5284 u38 38) u102 102) u126 126),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z7276 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4772 u93 93),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z5626,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 Z2685 100),(R Z6754 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3508,Z7461,Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38166 ok38166)
