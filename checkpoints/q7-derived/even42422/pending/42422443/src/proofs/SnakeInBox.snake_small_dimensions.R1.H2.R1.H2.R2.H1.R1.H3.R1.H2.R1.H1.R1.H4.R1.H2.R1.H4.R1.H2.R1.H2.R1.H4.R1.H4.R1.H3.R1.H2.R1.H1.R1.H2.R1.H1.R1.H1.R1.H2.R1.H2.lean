import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 6509830173) (lf 7084306408210998558736) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 138546787516492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 129755660517446) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 1044936279962468516) (lf 7822320292945868685340) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13893198023) (lf 7453331357280361742344) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 8707908145663846449220) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 900827138327379996) (lf 9731940489) (lf 9731940489)) (node (lf 16443220153) (lf 9298113868637915480104) (lf 16443220153) (lf 16443220153)) (node (lf 1540295949585793046) (lf 120955675049996) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 136905775456441)) (node (node (lf 101165808386184) (lf 954870335869190202) (lf 101165808386184) (lf 101165808386184)) (node (lf 103916399583387) (lf 7822320312737077985344) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 115459727441956) (lf 1843297) (lf 1843297)) (lf 2105583))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 134155183489116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 9150539909450900865052) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 8707809033486695284744) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 8707908148962381332554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 900812295390167080) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 7822320302841473335342) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 127553281785876) (lf 138003542139091) (lf 138003542139091)) (lf 16980599003)) (node (node (lf 33537319477269) (lf 109964249628744) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 7896161332227578953792) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887)) (lf 17249050873))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 6715371533333206204444) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 90169080578056) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 120958627840056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 103363488743436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905641205973)) (node (node (lf 1220741) (lf 1135014319756378152) (lf 1220741) (lf 1220741)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 129752305074196) (lf 51133398294605) (lf 51133398294605)) (lf 114852675792889672658419772)) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187618913452064) (lf 1135012667536048192) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 129753781469226) (lf 7315693637) (lf 7315693637)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3342675) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 9150404801462079504412) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 97865662087176) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 7822320299542938452008) (lf 12550824083) (lf 12550824083)) (node (lf 134704470319301) (lf 103363488743436) (lf 134704470319301) (lf 134704470319301)) (lf 16577880279)) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1116992771199991862) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 107763145932836) (lf 123709890978005) (lf 123709890978005)) (lf 139104664395965)) (node (node (lf 270359) (lf 117660831318102) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 9298276015816687157320) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1138821) (lf 1138821)) (node (lf 1319069) (lf 9150341744470226436112) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 9150593983432754987092) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 129755928952906) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11342585993) (lf 3309923) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962452104) (lf 927827290380402716) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13893165199) (lf 8707709954294892953608) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 8117477228414757322822) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 954870333855924252) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 9150593959243499175976) (lf 12684927125) (lf 12684927125)) (node (lf 135254360342726) (lf 8560280119092047478796) (lf 135254360342726) (lf 135254360342726)) (lf 1153058410315284712)) (node (node (lf 6107389979) (lf 105564055633984) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 900825486107148352) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088905760) (lf 134151425392676) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 140754267586798))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 8265042144118633463824) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 6936606350433440595976) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 103366038880306) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 7315218469) (lf 9150593952646429409308) (lf 7315218469) (lf 7315218469)) (node (lf 63228026200147) (lf 134149546344456) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 134154512400466) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1243039678521843730) (lf 954855490918711336) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 101717107957911) (lf 954858784151928878) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 8560117993903508357140) (lf 138003542139035) (lf 138003542139035)) (lf 16846250203)) (node (node (lf 51131384569869) (lf 1008916280780783688) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107741) (lf 9150539929242110165056) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 103365233573926) (lf 1925315) (lf 1925315)) (lf 17249018049))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7822176177757792567324) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 8707601867903835865096) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722662989) (lf 107764756545596) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 85771370446980) (lf 3539325) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971431) (lf 9150422822457658785832) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1146892) (lf 64327672045651) (lf 64327672045651)) (lf 16980549845)) (node (node (lf 14295474325) (lf 878307492130979886) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058262908968) (lf 8265042165009354391606) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398229021) (lf 9003056024455457079316) (lf 51133398229021) (lf 51133398229021)) (lf 139105067245805)) (node (node (lf 121508719763613) (lf 1117005970372755534) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441222253865271328) (lf 109958679593032) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 6778560549) (lf 8707908131370195288106) (lf 6778560549) (lf 6778560549)) (lf 3326217))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 837755300114546716) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 108860778528776) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 8117477227315245695044) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 954870333050617872) (lf 13892968591) (lf 13892968591)) (node (lf 12685090995) (lf 9150485872852442087464) (lf 12685090995) (lf 12685090995)) (node (lf 121510330671253) (lf 107761535320076) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 10134659209) (lf 900819985864507427) (lf 10134659209) (lf 10134659209)) (node (lf 12953526441) (lf 864793390553235514) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 127554355527716) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345000124)) (node (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 981901273039798348) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 127555966140476) (lf 16040927463) (lf 16040927463)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1138823) (lf 1138823)) (node (lf 1319057) (lf 7379517363785671557136) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 9298276022413756923988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 129756465823826) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3959775243) (lf 1008892084881031196) (lf 3959775243) (lf 3959775243)) (node (lf 13893181585) (lf 8707745983091911983112) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 129755660517446) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 107212853608476) (lf 10134659219) (lf 10134659219)) (node (lf 846777896962130068) (lf 9298275998224501112872) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1108003719927611542) (lf 90169885884436) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315186360)) (node (node (lf 14698127515) (lf 954868685058244672) (lf 14698127515) (lf 14698127515)) (node (lf 1126003273486385306) (lf 954868679756578880) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140752589652128) (lf 97867675353126) (lf 140752589652128) (lf 140752589652128)) (lf 8658067553))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 11342749829) (lf 954842291477512208) (lf 11342749829) (lf 11342749829)) (node (lf 1477237857281671176) (lf 76974940848136) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846266603) (lf 7453367412465659838520) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 4093943821) (lf 7379481348182792060968) (lf 4093943821) (lf 4093943821)) (node (lf 120410953392339) (lf 81373255860236) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 134155183489116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 981891932425502760) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 8043735274921919152174) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 8117450179329202356244) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 116561319460940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9298122889031309770816) (lf 16980091067) (lf 16980091067)) (node (lf 1597603) (lf 8707908129171172032550) (lf 1597603) (lf 1597603)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 9297915703657241051164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 8560036922513145774088) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194637) (lf 111063291478076) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973575) (lf 3473791) (lf 1140973575) (lf 1140973575)) (node (lf 130853629116558) (lf 7822284270745919422504) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327135158293) (lf 134149814779916) (lf 64327135158293) (lf 64327135158293)) (lf 8121147507)) (node (node (lf 3691175943) (lf 954858784151683107) (lf 3691175943) (lf 3691175943)) (node (lf 1515703) (lf 954863182198439990) (lf 1515703) (lf 1515703)) (node (lf 53332555767837) (lf 8560036937906308562980) (lf 53332555767837) (lf 53332555767837)) (lf 139105067049149)) (node (node (lf 121508719730829) (lf 981901280086278228) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620096901280) (lf 8043735289215570313288) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15638241445) (lf 127555295051826) (lf 15638241445) (lf 15638241445)) (lf 3457297))) (node (node (node (lf 40134926016521) (lf 3473755) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335497) (lf 864776895462899740) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468941) (lf 127552476479496) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 9002956971651933814852) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 1116999919636250640) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685041829) (lf 92366493548584) (lf 12685041829) (lf 12685041829)) (node (lf 990909030104334484) (lf 108861046964236) (lf 990909030104334484) (lf 990909030104334484)) (lf 66528306077753)) (node (node (lf 12416458901) (lf 963877534855512118) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 8560118002699601379364) (lf 139103322218653) (lf 139103322218653)) (lf 1056891)) (node (node (lf 1319055) (lf 1135030264486920288) (lf 1319055) (lf 1319055)) (node (lf 97926681115941660810297348) (lf 1135023662652096588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1605700) (lf 16040911047) (lf 16040911047)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 8264979093723850162192) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 9150593986731289870426) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474212521) (lf 1933420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 7822347314543632957468) (lf 129205167022219) (lf 129205167022219)) (node (lf 13826064528) (lf 8117477194329896861704) (lf 13826064528) (lf 13826064528)) (node (lf 16846315699) (lf 8117513259410799607882) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675118133396) (lf 7379562416274619760686) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12765561280206010400794) (lf 103364025614356) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8389615675)) (node (node (lf 14698111115) (lf 1008913531800387648) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 105560633081920) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1359910) (lf 1990885) (lf 1990885)) (lf 8658034753))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 9150539902853831098384) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 81372987424776) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 111063023042616) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351139265865924644) (lf 819747496258879528) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 120410819158163) (lf 90169349013516) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 8707908158857985982556) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 107213658914856) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685179542) (lf 9298113871936450363438) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 115458653700116) (lf 53332555817045) (lf 53332555817045)) (lf 68727329366077)) (node (node (lf 121506572230805) (lf 13087146060) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 1008911877164236864) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 107763548586026) (lf 7852597349) (lf 7852597349)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 7084369465202851627036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 7231889363602151653384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906717924) (lf 134153036005436) (lf 15906717924) (lf 15906717924))) (node (node (lf 9731956875) (lf 107215269134371) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 9150449844055423057960) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 101164465455116) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 1237127) (lf 981891932828155950) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 9150539923744552026166) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556749) (lf 93469494558756) (lf 68725718556749) (lf 68725718556749)) (lf 141304224653501)) (node (node (lf 8117414157133615939724) (lf 1117009268907638868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 1008916275210747976) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 108863999754296) (lf 16443547845) (lf 16443547845)) (lf 3195157))) (node (node (node (lf 9740205152083120300038) (lf 3408225) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128105521160357) (lf 864776897878818844) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 101164197019656) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 134153572876356) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79724190736521) (lf 878297595318222876) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138213) (lf 9150512894450206359592) (lf 16443138213) (lf 16443138213)) (node (lf 1098999269653250196) (lf 8707773006888699510796) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13872496543863466164280)) (node (node (lf 87970997764232) (lf 1135014320695902262) (lf 87970997764232) (lf 87970997764232)) (node (lf 11585104750433446281242) (lf 1116994970222952506) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9298167940976811344028) (lf 8707745998485074772004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 974959)) (node (node (lf 87971266216078) (lf 7379400270195359711248) (lf 87971266216078) (lf 87971266216078)) (node (lf 125907571875973) (lf 123152819290188) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 134153572876356) (lf 15503777959) (lf 15503777959)) (lf 3326245))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 7379454313390888255504) (lf 4362346513) (lf 4362346513)) (node (lf 8412670170696942895236) (lf 1135043453861691468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 1654858) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (node (lf 1044928033423917192) (lf 900805694897848348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714443) (lf 7748479262460251439112) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 9003056050843736145988) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10805715085) (lf 89620667269148) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 8265123222106065813544) (lf 12416491669) (lf 12416491669)) (node (lf 135804116164807) (lf 127552744914956) (lf 135804116164807) (lf 135804116164807)) (lf 141303956283625)) (node (node (lf 1269787) (lf 107214866874426) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 7896107289032050409536) (lf 138001394393259) (lf 138001394393259)) (node (lf 193522637217884) (lf 120957285662756) (lf 193522637217884) (lf 193522637217884)) (lf 2056439))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1135043453861691504) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 129757942218856) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 9298113862040845713436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 120955406614536) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 120960372670546) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 900827139132686376) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 8265042160611307880494) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439131) (lf 129752305074196) (lf 121510733439131) (lf 121510733439131)) (lf 16980598971)) (node (node (lf 33537050976269) (lf 954873083104755784) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 8043735284817523802176) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 101166210285606) (lf 1892547) (lf 1892547)) (lf 17249050849))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 7084306414808068325404) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012041) (lf 6789140484234552836104) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 127555697705016) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 3441021) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1360147563759878182) (lf 7379535391378320605224) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8929206034056095482002) (lf 107761535320076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712114405)) (node (node (lf 14295408773) (lf 878301994572759086) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 134150351650836) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672658288700)) (node (node (lf 121506840682645) (lf 981897981551394894) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253865304120) (lf 9298276011418640646208) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7315693605) (lf 108863060230186) (lf 7315693605) (lf 7315693605)) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7084387479601361141788) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 101164197019656) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 8707755023276515573828) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 13892706443) (lf 13892706443)) (node (lf 16308986035) (lf 8043681228427855724584) (lf 16308986035) (lf 16308986035)) (node (lf 117112149942421) (lf 8560136003903971360780) (lf 117112149942421) (lf 117112149942421)) (lf 16577880247)) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 12282159239) (lf 12282159239)) (node (lf 1515689) (lf 7379562422871689527354) (lf 1515689) (lf 1515689)) (node (lf 139103322218715) (lf 108862657576996) (lf 139103322218715) (lf 139103322218715)) (lf 139104127525053)) (node (node (lf 270351) (lf 1135024766928781398) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 954876376337989708) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 107764756545596) (lf 7047274567) (lf 7047274567)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 7379481334988652527632) (lf 10805813393) (lf 10805813393)) (node (lf 56630151028807) (lf 9298167936022699835476) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500509225) (lf 1720402) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490069641) (lf 3342691) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 954848888547278876) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 9002857859474782650376) (lf 16040714383) (lf 16040714383)) (node (lf 16577896691) (lf 115462009143366) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 963877533110681628) (lf 3422724115) (lf 3422724115)) (node (lf 16443220133) (lf 9298167911833444024360) (lf 16443220133) (lf 16443220133)) (node (lf 118211594469526) (lf 8707854071681992327180) (lf 118211594469526) (lf 118211594469526)) (lf 9445854497302812360888)) (node (node (lf 10537361555) (lf 105558217089088) (lf 10537361555) (lf 10537361555)) (node (lf 846779546229620890) (lf 9150485886046581620800) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 193522637217824) (lf 8707908128071660404772) (lf 193522637217824) (lf 193522637217824)) (lf 2105473))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 900799097828081680) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 7231754255613330292744) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 115460666966066) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093992973) (lf 9298167905236374257692) (lf 4093992973) (lf 4093992973)) (node (lf 50033483997203) (lf 8707854069482969071624) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724918087124272316500) (lf 9003002015344788996178) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1243039678052057092) (lf 954870334661230632) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 1116988373153185838) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 103364025614356) (lf 120410684874907) (lf 120410684874907)) (lf 16846250171)) (node (node (lf 85835946946058649289785356) (lf 1117002671837872200) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559227) (lf 9298113881832055013440) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 108862791794726) (lf 1925283) (lf 1925283)) (lf 17248821441))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 8043537106642709839900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 91268592222216) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194661) (lf 8117450201319434911804) (lf 7584194661) (lf 7584194661))) (node (node (lf 85771571798148) (lf 3359103) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218677297294) (lf 9297996775047603634216) (lf 96218677297294) (lf 96218677297294)) (node (lf 51132995624981) (lf 120955675049996) (lf 51132995624981) (lf 51132995624981)) (lf 16443547861)) (node (node (lf 1237015) (lf 95668450983982) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695592) (lf 900819988549009462) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 68725718605853) (lf 91270471270436) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245789)) (node (node (lf 103914386137229) (lf 1135020368882270286) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 1117002666804346952) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 101167015591986) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 9150422815860589019164) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468997) (lf 115457848393736) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 8707773037675025088580) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606373) (lf 9298059825442386935848) (lf 12416606373) (lf 12416606373)) (node (lf 134705007206549) (lf 8117450174931155845132) (lf 134705007206549) (lf 134705007206549)) (lf 9150697582724241866934)) (node (node (lf 12416376981) (lf 900819985864613942) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184553) (lf 9150449853951027707962) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053766813) (lf 129753378816036) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513899808129212)) (node (node (lf 1288047087359016974) (lf 1135026965952036954) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 46734412161093) (lf 1008922871206674508) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 129754989428796) (lf 16577798375) (lf 16577798375)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1204359) (lf 1204359)) (node (lf 1581217) (lf 7822239221555506102288) (lf 1581217) (lf 1581217)) (node (lf 118211393167559) (lf 8265123247394833252438) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608430249) (lf 134154512400466) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 85769423781916) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 108860778528776) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 134153707094086) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675520901284) (lf 7822239238048180518958) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (lf 1153058410180968632)) (node (node (lf 12550627475) (lf 954870336271843392) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 963875879145537600) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067521))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 15369314469) (lf 1116971880478769168) (lf 15369314469) (lf 15369314469)) (node (lf 13490512069) (lf 8117197971152999383048) (lf 13490512069) (lf 13490512069)) (node (lf 15906726091) (lf 107764488110136) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 3473785) (lf 1946296333) (lf 1946296333)) (node (lf 7315365925) (lf 7822203205952626606120) (lf 7315365925) (lf 7315365925)) (node (lf 133605092925651) (lf 81373255860236) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 129757942218856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220755) (lf 1008898686447255592) (lf 1220755) (lf 1220755)) (node (lf 828762948696850582) (lf 8265096203806836424750) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820175514) (lf 8560172037099036901396) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 68727732084845)) (node (node (lf 85837127663780156267462668) (lf 117660831105100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 8265123235300205346880) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 9003056034351061729318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7379481341585722294300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 8707610875103090622472) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389501005) (lf 115461338054716) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 1071952929991475342) (lf 7896071247040891846696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045637) (lf 97865930522636) (lf 64327672045637) (lf 64327672045637)) (lf 8121147479)) (node (node (lf 5838659591) (lf 954858784151855150) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 1116992771199696950) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057741) (lf 8707610890496253411364) (lf 68725987057741) (lf 68725987057741)) (lf 141304224719085)) (node (node (lf 6936696433977169445004) (lf 1008922875703066708) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140750441906336) (lf 954873079682203720) (lf 140750441906336) (lf 140750441906336)) (node (lf 16443613413) (lf 129754318340146) (lf 16443613413) (lf 16443613413)) (lf 3490065))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128105521160359) (lf 7822284264148849655836) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153092) (lf 129751499767816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 120959433146436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 1135014318145765392) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685041813) (lf 1116985074618302504) (lf 12685041813) (lf 12685041813)) (node (lf 1098999269653364884) (lf 8707754992490189996044) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13872528070710259515496)) (node (node (lf 12416360585) (lf 981891933365026870) (lf 12416360585) (lf 12416360585)) (node (lf 33539064487979) (lf 9150485882748046737466) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 9002839860469435924516) (lf 139103053717661) (lf 139103053717661)) (lf 1056887)) (node (node (lf 1269911) (lf 136352529055856) (lf 1269911) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 1008923970718318668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 120959433146436) (lf 16040911015) (lf 16040911015)) (lf 3195173)))) (node (node (node (node (lf 1335435) (lf 3211577) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 7379562399781945344016) (lf 15101075617) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 9298167939321234718810) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 1998964) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 837765199679471754) (lf 8043735265026314502172) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15034073232) (lf 8707773004689676255240) (lf 15034073232) (lf 15034073232)) (node (lf 16309182643) (lf 129755928952906) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520786580) (lf 864786791067549742) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12765696388745191374874) (lf 107762072190996) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8255135803)) (node (node (lf 14698373275) (lf 107215269527616) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 1116998268757835840) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 120957419880486) (lf 1876163) (lf 1876163)) (lf 8657969249))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 9298113855443775946768) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147913) (lf 6936642379230459625480) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 8707773031077955321912) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 1351139264657915916) (lf 7822239234749645635624) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8929206034056162730178) (lf 91268860657676) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 9003056064037875679324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 1116985077504344104) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 7379562420672666271798) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 8117513229723985657876) (lf 53332555817037) (lf 53332555817037)) (lf 68727329235005)) (node (node (lf 103914386186381) (lf 136352529055820) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 9150593972437638709312) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 108863060230186) (lf 7047258181) (lf 7047258181)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7379517370382741323804) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 7453250292487068925960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913375466) (lf 8707854098070271393852) (lf 16913375466) (lf 16913375466))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 9298023796645367906344) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 8707691942095406694412) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 1499287) (lf 1008913530592428078) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 9298113876334496874550) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 97867541135396) (lf 51132995575837) (lf 51132995575837)) (lf 141304224522429)) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 9150593976835685220424) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1507384) (lf 16443547813) (lf 16443547813)) (lf 3277077))) (node (node (node (lf 9740205152083120300036) (lf 3440993) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128104447385737) (lf 9150449837458353291292) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 8560117987306438590472) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 8560280149878373056580) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 9731956877) (lf 9731956877)) (node (lf 16443138197) (lf 8265096200508301541416) (lf 16443138197) (lf 16443138197)) (node (lf 1761367) (lf 115458116829196) (lf 1761367) (lf 1761367)) (lf 13872528070710259417144)) (node (node (lf 101165808402580) (lf 878307492936286266) (lf 101165808402580) (lf 101165808402580)) (node (lf 11585104750433446215706) (lf 9150539925943575281722) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232520860) (lf 9002893903664964468772) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1720445434587955310)) (node (node (lf 1318945) (lf 702640711807500304) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1117015860944044108) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266164902) (lf 115462009143366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 756683907336044560) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 120959835799626) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11342520453) (lf 3162467) (lf 11342520453) (lf 11342520453)) (node (lf 8560118005452542083208) (lf 9150485866255372320796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893197967) (lf 103363220307976) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 9003074065242245660740) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 107212853313564) (lf 10805715081) (lf 10805715081)) (node (lf 16443187365) (lf 9150566937645734903848) (lf 16443187365) (lf 16443187365)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (lf 136905641238713)) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 8043681241621995257920) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556802080) (lf 127554355527716) (lf 193520556802080) (lf 193520556802080)) (lf 2056431))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 900799095412162576) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 5460866824533992112136) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129196200) (lf 134155988795496) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476885643) (lf 3309941) (lf 11476885643) (lf 11476885643)) (node (lf 4093992997) (lf 8265123215508996046876) (lf 4093992997) (lf 4093992997)) (node (lf 63227757764691) (lf 127552476479496) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 127557442535506) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509587) (lf 107213658619944) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512781245968597014) (lf 900815590502498350) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 138003542139083) (lf 134150351650836) (lf 138003542139083) (lf 138003542139083)) (lf 16846315739)) (node (node (lf 51129237020685) (lf 954873085252239432) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 8265096213702441074752) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 8560118003799113007142) (lf 1892515) (lf 1892515)) (lf 17249050817))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 7379454319987958022172) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 90169080578056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 134152767569976) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79174300680324) (lf 3473789) (lf 79174300680324) (lf 79174300680324)) (node (lf 1360147563759878158) (lf 7822257249148155150376) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1744981) (lf 111060070252556) (lf 1744981) (lf 1744981)) (lf 16712114389)) (node (node (lf 1745045) (lf 837765199141748782) (lf 1745045) (lf 1745045)) (node (lf 66524816023593) (lf 900819986133090358) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 8560280123490093989908) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672121417788)) (node (node (lf 103914654638221) (lf 1008919579315667022) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664571351072) (lf 954873077803089992) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7852564549) (lf 129753781469226) (lf 7852564549) (lf 7852564549)) (lf 3260681))) (node (node (node (lf 13355901063) (lf 3408215) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 7379535384781250838556) (lf 57728185999397) (lf 57728185999397)) (node (lf 59929625469003) (lf 103363220307976) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 7748542345840383574084) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 107212048007184) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 8265042157312772997160) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 9002857861673805905932) (lf 134704470319253) (lf 134704470319253)) (lf 16577781975)) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 864793388137316410) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 1343524) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513900345131228)) (node (node (lf 221207) (lf 1008926176385433690) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 1117005965339246668) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1540156) (lf 7047274535) (lf 7047274535)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 1335429) (lf 1335429)) (node (lf 12953329821) (lf 7822203192758487072784) (lf 12953329821) (lf 12953329821)) (node (lf 43435608825863) (lf 1117009263874408532) (lf 43435608825863) (lf 43435608825863)) (node (lf 108807751456828358694338600) (lf 120960372670546) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959808043) (lf 963856087936237596) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 7453367386077380771848) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846332147) (lf 8117513257211776352326) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 16443220117) (lf 1116985074618597416) (lf 16443220117) (lf 16443220117)) (node (lf 135254360342678) (lf 8707908114877520871436) (lf 135254360342678) (lf 135254360342678)) (lf 1153058410315284664)) (node (node (lf 10537361547) (lf 107215269232704) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486450858) (lf 9298059838636526469184) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17248821469) (lf 9003056033251550101540) (lf 17248821469) (lf 17248821469)) (lf 8658067577))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 9150485859658302554128) (lf 1351717) (lf 1351717)) (node (lf 1477237857281687620) (lf 7305541231908302716936) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7181262891) (lf 127555295051826) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 7315365931) (lf 1134992876326748188) (lf 7315365931) (lf 7315365931)) (node (lf 102158438002440724053245970) (lf 8707908112678497615880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 127558113624156) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 963877533915988008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 7822347324439237607470) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241098) (lf 7748515297854340235284) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 16846119099)) (node (node (lf 85837127537679366701088780) (lf 1135017070347386952) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 8043744292016778559552) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 120957419880486) (lf 1990851) (lf 1990851)) (lf 1157563659344150720))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 8264898035527627112476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 6789149491433807593480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 8707746011679214305340) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 130853629149350) (lf 7379562412976084877352) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327135158341) (lf 127552744914956) (lf 64327135158341) (lf 64327135158341)) (lf 9298276040563618513108)) (node (node (lf 3691175955) (lf 107214061273134) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 9150485880549023481910) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767885) (lf 6789149506826970382372) (lf 53332555767885) (lf 53332555767885)) (lf 139105067180253)) (node (node (lf 121506572181645) (lf 963886881576763476) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115490054304) (lf 1135017065582264392) (lf 106115490054304) (lf 106115490054304)) (node (lf 16443580645) (lf 107764085456946) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 1114120) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 115461874925636) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 927833887450169384) (lf 12416606357) (lf 12416606357)) (node (lf 134704470204565) (lf 8560172032700990390284) (lf 134704470204565) (lf 134704470204565)) (lf 2039929)) (node (node (lf 12416376969) (lf 107214598144054) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 134151425392676) (lf 139103322218709) (lf 139103322218709)) (lf 9335178535360133824700)) (node (node (lf 1319067) (lf 123158389456992) (lf 1319067) (lf 1319067)) (node (lf 97926090784102505085681668) (lf 116555749425228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 111063828348996) (lf 15638257863) (lf 15638257863)) (lf 3490079)))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 1335431) (lf 1335431)) (node (lf 1843361) (lf 9150404794865009737744) (lf 1843361) (lf 1843361)) (node (lf 113812943986823) (lf 9298167937122211463254) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 1802332) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 1116978477548535836) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101141137) (lf 8560181037701221892104) (lf 15101141137) (lf 15101141137)) (node (lf 16577880243) (lf 8707854103567829532742) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520901268) (lf 7379535394676855488558) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 51133398278219) (lf 93468420816916) (lf 51133398278219) (lf 51133398278219)) (lf 2056315)) (node (node (lf 14698111123) (lf 963877535526600768) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 981890277923455040) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 103365233573926) (lf 1892581) (lf 1892581)) (lf 8658034801))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 1026913085091496068) (lf 8265096187314162008080) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 8559919828922833928200) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 8707746009480191049784) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315169293) (lf 9150368779262130241576) (lf 7315169293) (lf 7315169293)) (node (lf 118211795902611) (lf 90169349013516) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 134155988795496) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408787) (lf 1008913530189774888) (lf 14295408787) (lf 14295408787)) (node (lf 1107986675685277862) (lf 954858786031042606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020317460381850) (lf 9002893894868871446548) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 70926889558077)) (node (node (lf 85837127663781805736230924) (lf 119859854393420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 9150566950839874437184) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 101166478721066) (lf 1876069) (lf 1876069)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 3457359) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 783712102170083356) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 93467615510536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 127555966140476) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 3539327) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 7231952416195958210572) (lf 51132995510293) (lf 51132995510293)) (lf 8121147447)) (node (node (lf 5838921751) (lf 954870335063883822) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 8265096208204882935862) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555702301) (lf 9002758795676143108132) (lf 53332555702301) (lf 53332555702301)) (lf 141304224719069)) (node (node (lf 8117288054694580748428) (lf 1008922877850550356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140750441873568) (lf 9150539933640156676168) (lf 140750441873568) (lf 140750441873568)) (node (lf 15906676933) (lf 103366441533496) (lf 15906676933) (lf 15906676933)) (lf 3522833))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 8043645193033766928412) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124496039062568972) (lf 134149546344456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 756694358065217564) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443220147) (lf 1134999473396219944) (lf 16443220147) (lf 16443220147)) (node (lf 1098995421161226388) (lf 111060070252556) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 113643749955258445950943288)) (node (node (lf 12416458889) (lf 1008913531129298998) (lf 12416458889) (lf 12416458889)) (node (lf 67624059232299) (lf 9298059835337991585850) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520916) (lf 8560136017098110894116) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1056879)) (node (node (lf 1269903) (lf 138551552344176) (lf 1269903) (lf 1269903)) (node (lf 125908377215173) (lf 1008926169741606988) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781959) (lf 127556503011396) (lf 16577781959) (lf 16577781959)) (lf 3260709)))) (node (node (node (node (lf 1597579) (lf 3277113) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 864770298393133072) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1117015860944175200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 127558113624156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422562) (lf 8265096193911231774748) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 123159128375440) (lf 115457848393736) (lf 123159128375440) (lf 123159128375440)) (node (lf 9224480056519836713138) (lf 134153975529546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191309338) (lf 1212436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16980599027)) (node (node (lf 8043618171440365453450) (lf 1116999922857476160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 1135012667535753280) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 127554489745446) (lf 1876131) (lf 1876131)) (lf 8657969217))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 9150593946049359642640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8117233999950018412552) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 115461069619256) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3375485) (lf 86321394720907) (lf 86321394720907)) (node (lf 1351139265865924620) (lf 8264961092519480180776) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8043744303020015894674) (lf 93467883945996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 9003074085033454960744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286293) (lf 1116999921246863400) (lf 1286293) (lf 1286293)) (node (lf 1515577) (lf 864791189114060854) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 9002956945263654748180) (lf 68725987057755) (lf 68725987057755)) (lf 68726792364093)) (node (node (lf 121506572230797) (lf 138551552344140) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 9298167925027583557696) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1392682) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3227987) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 819740899189112860) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 93467615510536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 8707908141265799938108) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745239183) (lf 878294295977984016) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 900812289551695912) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206611) (lf 7231970430594467725324) (lf 134705007206611) (lf 134705007206611)) (lf 16712130775)) (node (node (lf 1761431) (lf 95668451278894) (lf 1761431) (lf 1761431)) (node (lf 12953526441) (lf 963870383332311094) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 101166076067876) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527069)) (node (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1117002666804641864) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845)) (lf 3293461))) (node (node (node (lf 9731907719) (lf 3473761) (lf 9731907719) (lf 9731907719)) (node (lf 128105521160329) (lf 9298023790048298139676) (lf 128105521160329) (lf 128105521160329)) (node (lf 1504262753983479822) (lf 7231970428395444469768) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657386792662171752) (lf 8707854102468317904964) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956873) (lf 878304192388087836) (lf 9731956873) (lf 9731956873)) (node (lf 12685090981) (lf 954855487496159272) (lf 12685090981) (lf 12685090981)) (node (lf 1540295949585891398) (lf 8117513225325939146764) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 13872528070710125199416)) (node (node (lf 101165137297544) (lf 107214866579514) (lf 101165137297544) (lf 101165137297544)) (node (lf 103916399648939) (lf 900825483691229248) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 108862657576996) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105595)) (node (node (lf 2214830097) (lf 7822122127965194256400) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276696404162) (lf 1135030259721961548) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 1622086) (lf 1908841) (lf 1908841)) (lf 3309863))))) (node (node (node (node (node (lf 1106053) (lf 3522861) (lf 1106053) (lf 1106053)) (node (lf 6510092321) (lf 7822176171160722800656) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 9298140914424935563348) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 127556905664586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13490004101) (lf 3260771) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279962468488) (lf 9298059818845317169180) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714439) (lf 8117414143935113560072) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 111063962566726) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 927848736091652124) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187349) (lf 1008898683024703528) (lf 16443187349) (lf 16443187349)) (node (lf 135804116066455) (lf 134149814779916) (lf 135804116066455) (lf 135804116066455)) (lf 141303956185273)) (node (node (lf 6107144219) (lf 105558217064483) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 8265042170506912530496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088905760) (lf 129753378816036) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 2023663))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 7822320286348798918672) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 6272523563778688778248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020815994978472) (lf 134156257230956) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13624369291) (lf 3342709) (lf 13624369291) (lf 13624369291)) (node (lf 2885984269) (lf 9298140883638609985564) (lf 2885984269) (lf 2885984269)) (node (lf 47834460741651) (lf 129751499767816) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306045013) (lf 129756465823826) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046450943836164) (lf 927848736896958504) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 9150485876150976970798) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 97866467393556) (lf 121510733373595) (lf 121510733373595)) (lf 16846315707)) (node (node (lf 51131384569877) (lf 963880284506996808) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 954868681635692608) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 9002839861568947552294) (lf 1990891) (lf 1990891)) (lf 17249018081))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 756690504405811228) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 9003056044246666379320) (lf 8389501035) (lf 8389501035))) (node (node (lf 85771571798154) (lf 3506557) (lf 85771571798154) (lf 85771571798154)) (node (lf 1360147563759845390) (lf 8264979106917989695528) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 51132995625029) (lf 115458116829196) (lf 51132995625029) (lf 51132995625029)) (lf 16980549861)) (node (node (lf 10537312389) (lf 878304193596047406) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331240) (lf 7822320307239519846454) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 68725718605901) (lf 9003001981259928535060) (lf 68725718605901) (lf 68725718605901)) (lf 114852675792886373586534460)) (node (node (lf 121506840682637) (lf 113262784806990) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441222253865304096) (lf 963880277192048712) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7852564517) (lf 9003001993354556440618) (lf 7852564517) (lf 7852564517)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 837755297698627612) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458688525) (lf 107761266884616) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 111063828348996) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 927848735286345744) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 900812291967615016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 7453367388276404027404) (lf 134705007206597) (lf 134705007206597)) (lf 16577781943)) (node (node (lf 14429905047) (lf 878307492667850806) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 7822284280641524072506) (lf 2039993) (lf 2039993)) (node (lf 139103053766869) (lf 120957285662756) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131196)) (node (node (lf 221199) (lf 119859854573658) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 963886874261880908) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 120958896275516) (lf 6912794663) (lf 6912794663)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 7084369458605781860368) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 1135023662652325972) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 127557442535506) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490266249) (lf 3260777) (lf 13490266249) (lf 13490266249)) (node (lf 7181033515) (lf 981870486714155036) (lf 7181033515) (lf 7181033515)) (node (lf 15101190345) (lf 107761266884616) (lf 15101190345) (lf 15101190345)) (node (lf 16443662547) (lf 127556637229126) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 1008913529384468508) (lf 5570453523) (lf 5570453523)) (node (lf 16443023509) (lf 1134999473396514856) (lf 16443023509) (lf 16443023509)) (node (lf 135254360244374) (lf 90169885884436) (lf 135254360244374) (lf 135254360244374)) (lf 1121531563521933496)) (node (node (lf 12550643867) (lf 927848738507571264) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450842) (lf 927847081589702720) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101304993) (lf 9003074047650059616292) (lf 15101304993) (lf 15101304993)) (lf 8658067569))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 9298059812248247402512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857281687560) (lf 7453115184498247565320) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040960235) (lf 103366441533496) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315218445) (lf 9298275991627431346204) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 9003074032256896827400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 129757136912476) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1243039678521843716) (lf 981877088682983464) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 100617327796375) (lf 7896161322331974303790) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 107762072190996) (lf 990912328639266970) (lf 990912328639266970)) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736280084) (lf 113262784528460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 8265105220901695832128) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 127554489745446) (lf 1990819) (lf 1990819)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 91268592222216) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 108864268189756) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973579) (lf 3408255) (lf 1140973579) (lf 1140973579)) (node (lf 130853629149326) (lf 864783492532666408) (lf 130853629149326) (lf 130853629149326)) (node (lf 46734814781461) (lf 129751768203276) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 5838659603) (lf 927848737299611694) (lf 5838659603) (lf 5838659603)) (node (lf 12416639145) (lf 9298059833138968330294) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 91270471270436) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 121508719730837) (lf 981901277938794580) (lf 121508719730837) (lf 121508719730837)) (node (lf 140750441906360) (lf 9150512912042392404040) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 1458226) (lf 15638241477) (lf 15638241477)) (lf 3440913))) (node (node (node (lf 40133315338245) (lf 3391835) (lf 40133315338245) (lf 40133315338245)) (node (lf 128104447402149) (lf 7379562406379015110684) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 120955406614536) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 8117513256112264724548) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 107212048302096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187379) (lf 954855485617045544) (lf 16443187379) (lf 16443187379)) (node (lf 1098999269653364932) (lf 8707745985290935238668) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528440295481)) (node (node (lf 10805747849) (lf 927848737836482614) (lf 10805747849) (lf 10805747849)) (node (lf 16711622825) (lf 7822320309438543102010) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 101166076067876) (lf 123709890928797) (lf 123709890928797)) (lf 9445872510601273245884)) (node (node (lf 1319063) (lf 1117015865977405536) (lf 1319063) (lf 1319063)) (node (lf 97926681079912863791333380) (lf 1117009263874179148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 115461874925636) (lf 15638257831) (lf 15638257831)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 7379535378184181071888) (lf 12953329809) (lf 12953329809)) (node (lf 127007486173319) (lf 1117010363386036310) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835899561) (lf 1900648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 129204361715851) (lf 1134992876326453276) (lf 129204361715851) (lf 129204361715851)) (node (lf 15034073288) (lf 111059801817096) (lf 15034073288) (lf 15034073288)) (node (lf 16846315731) (lf 115462277578826) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 819747502097350696) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476094877844) (lf 7822257252446690033710) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 67626072694859) (lf 101165002326036) (lf 67626072694859) (lf 67626072694859)) (lf 8389615707)) (node (node (lf 12550627467) (lf 981891934036115520) (lf 12550627467) (lf 12550627467)) (node (lf 4362575931) (lf 1008911876090331200) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 107763280150566) (lf 1925349) (lf 1925349)) (lf 8658034785))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 954842293356625936) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 8707493781512778776584) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 108863999754296) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167521805) (lf 3539321) (lf 5167521805) (lf 5167521805)) (node (lf 7315365901) (lf 7379517376979811090472) (lf 7315365901) (lf 7315365901)) (node (lf 133605361361107) (lf 6936714439023520940044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 134156257230956) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 92369916395560) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277846) (lf 9150539919346505515054) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 111060607123476) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 86322065875085) (lf 123158389325900) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 9298140903429819285568) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 103365502009386) (lf 7315726437) (lf 7315726437)) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3490127) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 7822203199355556839452) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 6936741458422261956616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 129754989428796) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 95668450910254) (lf 5301985295) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 864783494948585512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 7453313345080875483148) (lf 64327672045589) (lf 64327672045589)) (lf 7986667575)) (node (node (lf 1237139) (lf 981880387217866798) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 954863184077553718) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 93469494558756) (lf 68725987057693) (lf 68725987057693)) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 116561319690324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 9298113886230101524552) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 107764488110136) (lf 15906676901) (lf 15906676901)) (lf 3178773))) (node (node (node (lf 9740205152082650513412) (lf 3375457) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 8265006121918684200988) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601103884) (lf 6936777487219280986120) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1076488969238724782) (lf 129755526299716) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1224996691971768328) (lf 878294296783290396) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12013838485) (lf 8265069178910537269288) (lf 12013838485) (lf 12013838485)) (node (lf 9003002017000365523092) (lf 8117477196528920117260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872528070710259515448)) (node (node (lf 828750302433935496) (lf 107214598438966) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11584825526706189451290) (lf 954865381221695546) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008927827197329564) (lf 107763145932836) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1007727)) (node (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 117111478853765) (lf 1135026961187029068) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 129755526299716) (lf 16577781927) (lf 16577781927)) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1135030259722092640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 129757136912476) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624254603) (lf 3539313) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981793255562) (lf 954848890426392604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15034024080) (lf 8117513223126915891208) (lf 15034024080) (lf 15034024080)) (node (lf 2007157) (lf 8707854105766852788298) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 878307491728326696) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 900815588086579246) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 120956211920916) (lf 121510733439179) (lf 121510733439179)) (lf 16980599019)) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 7822347334334842257472) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 129753513033766) (lf 1925351) (lf 1925351)) (lf 8657838145))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 9298167898639304491024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 6125057697579801018376) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 8560235107285029503032) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351139265865875468) (lf 9297978760649094119464) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8929188018558074372242) (lf 101164465455116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980582645)) (node (node (lf 14295474325) (lf 1134999476013858856) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 7822284278442500816950) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 120956211920916) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672658419804)) (node (node (lf 121508719730843) (lf 954876383787122766) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 1116998268758130752) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 127554758180906) (lf 7852630117) (lf 7852630117)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 3277139) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 7822239228152575868956) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 8707628889501600137224) (lf 51132458688581) (lf 51132458688581)) (node (lf 16913375460) (lf 7453376426261984362564) (lf 16913375460) (lf 16913375460))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 13892722831) (lf 13892722831)) (node (lf 16308953267) (lf 7600959370658021179432) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785941) (lf 7748479264659274694668) (lf 121510330785941) (lf 121510330785941)) (lf 16712130743)) (node (node (lf 12282159251) (lf 107214061568046) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 9150593966940080570422) (lf 1581241) (lf 1581241)) (node (lf 68725718491165) (lf 103365099356196) (lf 68725718491165) (lf 68725718491165)) (lf 139104664527037)) (node (node (lf 270363) (lf 1008923977362178134) (lf 270363) (lf 270363)) (node (lf 680003) (lf 1135017065582559304) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 129754720993336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326229))) (node (node (node (lf 11342520455) (lf 3490145) (lf 11342520455) (lf 11342520455)) (node (lf 828755251310133384) (lf 900805692481929244) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1504262753983447054) (lf 7305757404690416893960) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1657395039200723052) (lf 9003002007648207601732) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 88520417976457) (lf 878307490923020316) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685090965) (lf 9150539916047970631720) (lf 12685090965) (lf 12685090965)) (node (lf 1540295949585891350) (lf 8707809035685718540300) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 136905775554793)) (node (node (lf 101165808402568) (lf 954865386523361338) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001394393267) (lf 7600959383852160712768) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232471708) (lf 111061680865316) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105591)) (node (node (lf 4362346525) (lf 6715371526736136437776) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 136347495825484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642343) (lf 120959567364166) (lf 66528037642343) (lf 66528037642343)) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p28965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c7f2502384260f4a810c7dd1149407e2ea8404a03b08540bf501b80b6019c222501980ce17e4210471d84561c8c38e82e6a02f0394070802287e30f641f85015801e166c06550138b46005c12750118dbe403e0ad8336a01b1e7c2c3500b8ada1642804cd1f1bce068c665500587324012803d00709a2133469750079a72136473644bf87ce12fa802c5511fed400e112803d1f8a1654065500189a239ba7ffc19901b207e27fec7971fea128c436886f119a230443b88650b0e078427f4ffb8402220c0d787e790661f9a7fcc1af056e06b27fbc2071fb93fd60c4871b1fe7128c28d4ff1842205da7f7c72307193fb67a481ac9fd700fc2014fe98bde188a7f3c15b066530f643d88af916222ba61dc2010aa2161a612cc3b187a069c0d48c24987b30f40d18c329f1b17bc30f4c3b987630a40d28c869d5717747c64e7f9a8e39fc2678eaa9fcb0f6401a812b1f1e0fc225fc69b097d3f8e1f383e109e929ae5b58a7b072e29aa372c6e50a1d384e6fc8d25099e384a7f0c21502f512fe09084be9fbf3f7c554854d15293f7e2a8855b17f53f763cf85871e6e0f1a7edc3e50c7e16ca7ecc5a3002e09427ebc2150f4616427eac1ed03e605da7e9c2150b213f4602584049f833f047e7c20903e6075a7e6c11709813f2e7e18fc49f9336042638d769f8f0b9c0118293032e0e427e2c05b04a13f0e2fb85f30f110b5e11182d69f8308240bb4b6b873a0e8c5b54b7b95422dec1cc8ba89f7f0adc65a4fbd87ce045c25f4fbb8e460e3a7dcc7a507a13ede1f384be9f6b175c06547c790ea1f1a7d9c213076e0f4241fc0d30cd21e6c7a08681101320fc4044fb181a60b1a7d7c723072107660c781d89f5b18fc05482a09f5715c424f4fa9841a0f327d3ccbd19820ab46674fa58b7618327d1c2cd1f4319cc33785b287db0f641f64f9f888a121c2104e75944a02cc53f4d0b9a1639d42148e609a1710ac2138e8e99f31eac1ea4cf799ee33e467584611a1533e667b8cf908be33ba7cec42b0b760fc267cc46519ef33e467b846b19cd3e6e3c1877d0e213e660ae850c9f2f00c47c94f9583da07cc0bc4f938b820fca41dc87510753e460f681f302fd1f7643a87dc9f1f20f43efc8250fbd3e3602580ca9f17167c2d0872e9da317e47684f898f56086c1e84f878f56086c1e94f858cd2034c1624f838f1e1c5c32685470e8a19fc7c0c8bf118222527bfc3b91efb1e941e94f7b8f22081c7bcc3a5078d3dde334864f0cfd3dd63c983c49ee71e6c2c44f71901a1f5a383c71f0f421e22380c7010e0e1e22406c8b9101935ee327865117f935e66bc85c70b863a126bccd790b7e35ea0c0cd6104b2365a0bec17d03de06027b7c14509f13db609084c29ed700b41f78073106f1f0c41b4f698ba2032a7b3c02d07dd3d961f1806101d210827b1c3271da13d862e88f5f8086032a7aec8271eb723344044f599a1e09646894f578b1206b47aac8790fc323043f04f5382ba05fa7a8c79b0cce11fc3408f4f907e214238fc71f0e3a16ca11ac6370ced032e1128234818f031c00480ca849f089c1274f4d813e1162768c2271da13d2e2e687050c3d3d260f380f29e8f1c842b5876a9e8b061c28e4f438cd21a027a0c66904720b1a79fc09f08b53cf62e58f3b8c66196279ccf330b123cde417887f910221fa79ac33f1e67081c1e44f31847219a416381e906493cbe020811100453cb62b7859083bb037410b810683b7076c0f681dc9e571364085812c845f16f41174f29842205fa793c0751e4b1fcc3e1c8bb0f853c8e080844301211c4e0cf857c8e1f1c4c3bf870e9e43087c1174f1f8872143a78ec2b71c5d3c6e3b1865a9e33166c2ca843908393c5e104817a9e2b03040db81c103f13c4e1c081f89e23071407f80c09e1f16742cb829e9e1b1ce435647b98f72228c3564f0b8dd2059c19b4847908e22e43f84f0982de05a40fc4f078b8a00d426c83f29e0b1344086812c9e071ba40b3850c9e0304b477fc7f50fb722443ed4efd8dfe1c0c3c44efb808a100277cc1f103de0b443c383389def1c842984ef5813a0302779c3e51de509ce2f782730656018c1284ef38c7e02a422c4eed8e560e32088c113022207e2773c02b01da3b9c6b280291dda00942ee83e1080a032c0a48d1c9de31d7c32d4eef901a22e44504eed805a00a40128d1b027a032a3b7c67509191db63b6877d0edd3bae0ad835102ed21063fe887510813ba63bd8681119620fe46688928f631ec441f4ee7804e3322426c89b10993b7e1f08ede9dcb11946f94ee382ba07e242fc7b910bd22362f184108f6b1ed444648118f7220423fdc8bb0ff53b862e783e1087a100276fc5d909da101276ec5891db703dc3e8c87d0cbf226c3e8416182c20594011465b8cbe165c32d4ed982c6057c0114ed782b2055c0114ed58e4206442984ed381a603d2768c06704a13b3e10683d28f83207c46688bc8f7f19a43cd80d3040a162443b887d0f821efc43687d11132147407984690cfd3b3665e82b51b8138ee71984c71c7938d60c6819108b538c671a8e3b08de38c271ac46908c638d20e1c1b9038607e2649c4250856324a765c9b5094626ca764c05f00c607e2763c35902b605f2762c04508093b0e15b82ad1979355e15682b31aad3b067608d0508da3aba760c46f08d6340275fc2070789) (ReplayFast.packedGroup 6 0x19a4069887710fa3d6c32f88991f0a440c07951138efe1e0c3b551118f260e94875510f9996330c22f8cc4a21b1f2c333844910a211f2885c4631bed442622491078cd611f234ac6950f11441633582c4a2070abc33f4e05905e21fc2c544679c0a11b42338dec9c0b37cc2318e04a20308240bf50ff81a619a47fe50fd874e1e4c1e350fb8f221622811c7a5204543e643e88990cbe21dc7ad80d30cd23d0c7d8826101e943de3c28390a1eb1c641bd50f38c6a0a72878c793078e43be3a290ed914620a2875c203016e42da874c13b0262008a873c7ab2189439609f817ca0d741ac33f504b8f36412c81c50d981664362871c04507fd42ce3ce90b2a1c30b2c168866f0541437e0f390b6a1bb1fe441e50db8fa2162a86cc0d3051a03cc7c290d79eb61f2a86ac089042242fc869c1f702ed43462b18590a19f1c6c224851ca19b3b6419c4ef789723bda865c0d708fd43262ab8f54a18f1cb429a50c584260da41ea4f55840202cc81c8f5510fa079c32f80f2a1871024860c6d702aa140285fc089217b0844083507f8cce41fa85dc0d3216d42e602080c2a16f0f1c84480f285cb1c9c0c982e5072542d633490b3a11a41c433f50b18c9a1e3c2af81870e2e11243a290950a3923263a287e78fce2322857c1890a3942b60f881f702f142ae0ad8338a153016c12750a78f22154c329904c9e933d240d850a58bde093a851c5d507f9428684483c6a13f0644299509d8cce11f284dc5f9083d42660c3854b212f1c5c28e5095904a231a849c75f09f13d561008f54a123082409f81d4a11f1c6445f8669051a419e4498f5b103e419c162468383361cb4299467d8d061dd433e508d83fe422e3ce83c6a1131f4c417508781ba0b3a842c57120d1420e3cf83c69eab40e47aa81b0a103056c0bd507f81aa11f283ec8990d0141ee0c281b0a0f3027c064507783623d542c450758e4214ca839c667081211fa838c831113d41be10c8590a0db02ec32882bea0d7417c2c55069841e1642833c1e706f5419681f8090a0c7061c38b8ff2a0c3199c340505f90fe227282ec8510f95416e33a82ce9c27401c70950598b9e0ff282bc0f51f961a0282ac0f70cbe1f8a829c85f10711ede44887b6a0a31c5c28d4f819f021d12827c1f702fd41362c3904b8e8a41264518878a08f40e43e880f4a08b09846b45043826a05ea820c20d07a93b7610280b71db940fe02b805903f140de3dd87eca06b172c30f502b84260f5276dcedb20713ff6079867f1f971f5444f4fc78b8a40aa7dfc5cb1f193e76209850e9f2f1c5c7a24f9381aa03d27bbcd610b8a35b27b5c7910aae161a7b3cccd1c460abc6df4f578166333a79ac0e105953cae44c867e9047208c4414f2384563f1a78ac0411e291efe29d87be9e23089c81b48d5844e40d2469c6d31ff923461138fca919f08047ab48cd87b23daa460c7970b0d22fe3c78f76917711bc7cb48b9805a3e72458c2b31f7d22a61ec8f9291370f647b3488d87b62232117c21f045d22063cf8f3490eb00e47884873806a3caa226c0391e450f761ee844c9067080c769423f844208fa11dc221047508f6110823c85b3088c16c43ef87b20fba1f9c3d907e512b61ef84ac88230f6c20847e990661fa2418c8331061208e4198822900f20cc40347d590661f520f5c88103d51f9644087e4909f220442748579102215a412c88110e51f4e44087d2800b209400247f9904a1fe23e4c8250f91205641288148f7721d43dd48999136226242ac89b10a9201644d88049003226c40048679162219a422c8b11089228e46088be90df2304437484b9182212a410c8c11041200e4608802910f2334443486d919a21b2431c8cd10c521464668850903f233440f48919122228a40ec891103921264548848903722ec40d4885917222123d7c8b90f5d216e45c885a8ef723443bd48cb91aa1dea445c8cf0ef52226469877a910f232c3bd4593910e164a442c8850b251fbe44585928fdb22242c941eb8fda07aa3f5c7eb03d51fa63f781ea8f7b1fa40f540058f7a00123ddc7bb00091ede3db80048f671ecc00247af8f5e001281ec04909d21012225c3dd089512be1ef84aea03f0f8480f500d840e4032801c26d20053fae1f08fea99f3086c67c4fc5844e3f12762c3e11d893f461f08fd09fb708a47ed4fcd87ce3f3281dc35f1f653d8e2fc8f62a07308147b94f338f3e3cca7b6c69b1ed93cfe1f28f3e9e0f0f647834f2d841e3cb278cc05d1e313d361f28f4c9df70f8477d4ed58ad63b5214dc22905350a7e114829e853b08a414e440387c2100a200c3e108010ffe1f083fe880b0f8420243fd87c20ff222ec3e508b9115e1f2845688ab0f9422a44bb87ce12ea128c22704a10936113824c84a7089c12942a184520a82261c3e7098512f61f384bc8497089c125441f87c6107a173c22b05cd0a8e11482a288430f8c210441d87c6107220cc3e30831106e1f1841a88b30f9422c445b87ca116a260c3e7098138d61f28e34a0330f8c80c501186b640427ecc5d71ebd3eb61148fac8b6316c47ec4f7f841a3dfa770c0451dc109ce11382729dbf012476f5037849609442f982cea06b3b4412885ef088940ce29181f8a06304b4817cf8f07e11ffe45887fe90d7220443548179162205a816c18f03a540ae355902987e2409e41d88a4a04b)) (q (ReplayFast.packedGroup 6 0x3c143568513033e0694398857d056a3aba6bec5970b2a49343eb885b1af94936086812a9e1b3c340d188a50fba3c126bec685021a12b425784fb0a26107c22d8d871afe35f4234842917893406342810d1972099c79087f10fee1fd442d87dd112212bc78286ad0a26067c398854b1a01492e19382509a0315f46804eb79d6e341a924c5e30852183275bceb7056a36226bdcd7b1d65491e3ef812aa48b1e0c3bf92438d8e1d9a920c0a701520e428cec6e9233907661d981d8a0a7414c1f9523f82f209f40bd523d91220b6443983a10d5948ee0ff9128a473043c34484aea46f1e6437b83c9246b20c445b523385b220543f752318f320f22917c5970b4e1b32916c01900160312915c011018948a600c80c8a44f1d8c32e52258b961872786c4d10d0a3c32911c6f10d5543763478fb687df3c8486e83eea443072c064521f8b96196290ec02d07e220dc03a521b84d200b441e87c900ed1f1e3e38fa4a433167c32a52178d92196a90ac5d30d9a169c32a52138eba1952908c595241f167c32c520d822a0b9a905d1db10123ec2904c33f16b1409626c90248f6b00dc3da8f209f4b014c03b47b58fe61ed47d25125a24a3c82446c4791119481e31f80a905451efe0c4871b0f7d4816015822e9dff042c77f52038bf2019c1295201a24e06ba8ffc5cf207947f62408ef28c5b147c79f444b80ba107a04bc0970c5a112a8fdc5d909ce3b128fcc1210d360b9a8fbc6330ca947d601f8400a3e71a1c08591f305ae204c3ee812aa3e70d0c09590210d5547c604e829a9dff04ac77f822ea3df17647f551ed811e05fa8f5c03302563bfc7904fa5884a178c7d251e98bda107a8f3c689021e12b28f2c8910fe9478e01f8441080147863478fcca3bf05140bd51dd80b6092a8edc6690cfd476638c8886a3af1e7485bc203216d3a66114822705991a661f3898d131e26544cb8993094611242a08e988d2b1a6434a51d58e321d128e9c5d91df5474610a815d0b221dfc28751cf8da61bca8e6c6350ca9441e06b9106a39705740bc51c98f2e1bda434c0d510d2218c42a887708fe1dd48c251c784260f328e2c02b04c6171c03b8f259e4a3c828e1c19b0e5a14c28a9c79122a547063d3870ca37f036406d8022a37b06340c591bb810601f40115089a1120f228dcc1850e320de28d8c7910a7a16228c2c2050b15410e36b815506490dae1b591b083bb085c06e81dd20860b3c165878107a60f541da835d230946de2af88c8a0870d7c82151b591321dea8d5c5571601469e1318d68a0870774114809d2086085c06e91ab07aa1dfc1e683ab0542167c2d491b7076a469c79791b504a146de01c805b235a3f128dac15b22fd46ce1b091b18f520f52464c3a1119146be6318ddd04ce35728d6ced900460b7419b51ab85a21e041e983ab21c146a6333867ea34f001c0644f2f813a08a479751a5813a03228d1c04102f9410e10b835d07aa1ea41e681dd076a0eac89e8f7d013a0a842d485a70b2e08a4064800b0082010c173831720861b3285fc0430511077606e90bf03b935ee66682b51ad1307e6bd8c1f0ca62fe2458c8b11c4546867d682290a6a02940ca82a10b52008a830c60720c1467e6b28e19056a33228cec1670a21466e36986f6a333047c08d81f8a2173a6c8858d04a32f154c2aa853b154d462e2468496a30f22c470c41dd83ba085c06e918723163eb41d5835f0799465621f9132a3170d7c8c55193823a3c8a8c5d18b0f56077406e878105a21dfc10b83cd0116125c2468ed12323403c0ad82f302f5463e2218624a31b154c2aa854d1545462e10b835f07a933de2338cf6a31314ec3288eaea30f0b3c16587810ce60f541ae834d1f893df61db8f7ca30b0d347889183800e00440645181876a0d7c7d4517f86be05da8bec18f075e074a8bdc18f03f145e60c78390a2ef04fc0bc51759abe33041538db6a28f05548a3517386f645c41e35083851a0e5c38d818921060dec8b8c821105145be04e916d8c6a0a7a88bc3b3222d3dae103908283b315c410781d89e57157c326878f04023dac795904c8c4f07f43c780b52245189631285950c4d3d260fe87d30fca3d228b4c0b522d145ae06a916983fa3dac8b3c7d101e5459609a81430045447688e80f2a1b7081486d80f4a2c712c42865055a0aa06aa8a5c675229545863d58590a2bf08047b5515d8e2e1d128adc65b199d2aa68ad8aa90abe2fea8adc5570aa62a528acc15f0665455e42a887ca2ab059c28751538b0e41243a151518516416a826c7912099453e80b82d0a29b0f9c1f2852ea29703a41685149831e075a8a3c6d70645410e821817f02fa050c76b504380fe021476b9043004545163c781fd0c9e450e0598ffca28306540fc513d86aa0f543bf878122791f9e3f381b09193061438c88c90361412e32787912072412c795c87d0eee3caa89fc1870a3544ee12082cd05961e1c89d513d84820b4489dc1f70671416e074905aa273011480f5137807640fc0115135a092161a899c03f07fd44c61d19128a25f17d420f512d90ce21ea895c86f10f144a61e381b1224f1f944175125a1ba0fc2891c64d21fd42163d19084a1eb061487a512183160634011511f82ba143a87ac3a121e93df610b8f7ca23b197c3f5511b90de214a88cc60900e2415a88bc18f1f5d4456203847ea207) (ReplayFast.packedGroup 6 0xd0497147c385b648123d9c7c30f6541ee100839d20f54d1e20486d30a0122b645188aca2bb1e6c2c550ed8f36160a7bac8170649342e0f4847e9927342c6494e319eea43b48ae4cdb86ba4bd266bc38503f11d1e2ac8746823b04740fc4cd59c62336c66a846119ad4d169a28c9b08c630da9a2c461192d4d0e23088a8a683066c0c984c0a67f059c19c533d99f2127a99dc0371e414ce645786f299e73434677842519e54cde36385dea66b22bc37a40ef8fa203ba11ec5e704794cce0ff83a71ee94cc64378828a65f4664260532d830e1f9c8ae4e91994e39dc2138e90a48708643c08590836b128c75441b38366077c0da50198f0a1e049214ecf876a3b3a7b2d0191eca0b2a995c37d062d2d5e6068ba706822d5a994c23305114c9e12892dea64b018c1285323813e0312990d30f207d4c7e5f6864f17e14bae3cb92eaa63b193c5ce489f8c9e19445e64807900e227a98dc19b07252f7e5ef86531791019e033824ea627018c98953038c9e194457a52f780a201d26a4c0e1260532963c2878125ed324e6528c93191d34ce6998d451a914c6633a8496a62f1e043c38710a62b406c128531386560942988c46908f94c3e04d81bb01914c3640b90429087218c421530b8f021e1c361870ca6130e041505307840e4baa982c1f71dae4c0e04e82caa603074427c52ff8812140296bc4831de64b5a97cc20725f14b9697292fd83ee041a97dd00d1e6e3afa97cc79f1c0a3afa97bc56d0ec94bd610b83d4a5e715bc24d52f183a2031a977d19909854bb60a2831aa5d73e942c552e984820ce2973c2411ee14b962cb859525b2041c94d80dd0ced4b8e36a86fa906f0bb40e94075805a01d441b889aa5c322bc44b52df81ba0b2a96ec87d113219e296dc09d01894b660f681f5020d4b5e33b8f3508b14b56080803901892c3e5788653161d4b4e2418f4c95832b6c1cf8ac0a5a300d426c86871f8d4b3e02e841ca59b1a1c08582d8a597121c78c52c995b60ea452152ab8416041a93ec10b24f948ce1ef92329e0b134478252238b72488a354c5bf0d513c362df8f0c9dff00cc77f520b8cd2482a3dac5bb0f6946461a89190a16b1e7485a508f873e423a85dc20321754a662f492aaa4cb080494c5167840a459a018c03124c945fe109917ea213035c88450cf8312433a864c3a921913f761028fdca0c7151483152a382c64a8a963c3a321193dc60ad8f70a3730e848dc50fd83fe43f2962c2151ea54a7e3d1900a91770f6445d48b987b222e275fc79f1d7d478601e929e89cb13948f0503b8f4a40ea961c35d07794b060229078a57f147c22d52bda1c20a6a8aac6e922a94aee2f485eb0f11478e2e791e286471b5419152b984fe174414352b7813a026416752b58b12455c23f52b38032002c08181c7018545de1049176a563168c2cd861ca55f019420d52ad83e607bc0ea445d8c6e1172955c62f0b9616ca954c5f108394a9e3c381650a1e4a9603081f8a547091419c51a784d2469a6a2c4d309b23512780c10b1e014a8617682e903ad4a7e13d8f68a53b3f0c7648250a537037c0fc52998a7e161a94bc63f015215ac22d52958cda16ca8b3c0d322ce40e2898c2010f3e44c2949c64f0f1e19fa948c0d50cce11fa8b0c21b22c14a3e053852708b54a3604e82a0a5171e043c287648e131e84384528984223ffc8a091baa49f1ea492752878cce494a86ac20921aa022405f80bd1dae05da942c36702f546c610291b0a50708040d852818f2e466a93fc8311e6549f634382d6895b216c256468f8d1e130a780c0331e023c8293dc26d012149e61678252a3cb479479047d98f861f62095c033025509c61388fc4a4ef169c2cc865ca24b00dc8925275813a0a7a680c4c708be3402939c5d51df53b6e1028edaa467043c34492328d531cdc3544fd18bba3f42938c30f06121d9a90dc42b243549be36a8886a4db18d41504f39840e1e7c79c50db81aa436a935c049203d49a682f867ea473145491c52678ba61d7c8e6441180aa179c2084f058d0a40847824fa5987a1bea792cf251f491ee63dc8838a433165490c526588c60fca931c43f23e949862d384c2a48f491c41e5259805e04341ef84cf24b222ea92fc3bb0ecd408681086aca4bb0cdc19c82df048e16ca882c0d72209496e83e8588a4b33e3c09352578f3a199c101925591220f22929c79b207241f682f8680912341f4416488f9122223a91ec11709791f7e343810b07e220d441e8839101a1f7c91e4f6d87ce3db2928c63308a944a63c88746a1bf157c05a81fd0f1e0e9c86f9128a21f1cb40cd839088cf119c887524f84260db41ea509b80ce426a926c8c1187a1bda902c3b11f753dc61ac83389d6f042c343812b1d5f3dc416c423d80aa08f26bec7210a59340628a8be88c8f18d432c46018c7e116a1fdc045007e012c02485d90baa0fe41fd85cf0c02191c2688e1a90bf15d40c8857e8feb064429a471384ce4812300cd7b0c02191e6588d41056a3442300c5970b6a16540128009000e3adc3fa8c450d0a04341ef821f1a0230dc30084ad095e13ec289841f08b630b461785e30c5214542c98c3311221f6c3568f050e621c4a300c21f10c2217c42d87f9114208bc35686ab0c02191c2c94d01856a329a3fac685021a16d46808d7d04ce3c843f887f70fea216c3ee8891095e))) (q (q (ReplayFast.packedGroup 6 0x3b43c3817f1ea64bf49fe93a92762438c1b1817d04aa4ae411380630cde4b4c6ec940518da37c46fe842700e9376609e836305124e3c184943e98c7375c6ec842718c552166fe8df1084a385aa41cc6d1bfa386c6b28ddb00a6471203ace1918da37f470d8df11c06014c2df8074a87f1e143c08767203250faa3fcd5728fd36ee363943e9b7336e41548d609ac7358c1548dbaa8f351e4537839d16c5355e6ab8dc1054a35aa6dbcdb7055e37aa761c2ab1d86370297bce191c064bdca40c4611be151fe6db8deb0552357a9f1c7850f024f8a95cd2b9272e0a1aa3ec79b20f94fa63cd93e891231e74448908ca8f714fc5f44b4b97ba0d045a5547987460e5c53254778f32061491d54758f0a1e041d8910f0ece1dac3648576a8e70ec41c8506b8ca2513a6bac79b20d5338e67182b51ae940ce7818167206551c61ce8b64a8df466425e4a6987460e5c534546d801a006c064506b8ca241aaa35d15d0c0a41f29ddc6050d0134ee3c28781277505963c385f102ca5002698cd3b099a34c297bcd651b3237c463685c925ed4f363c2878727994ca63178089243e4ca2a34c2330cb1519e3ce83c899a333343788cd0a8cb37c46fe8e1b18da014c803921c9a0338546f88e031a02382a994d3290cb1417e82f867ca8c7381479954619bb6517e70b86f11c3551763cd906aa8b749a42c25459840e1e7c2c58f371ed5515e3c087870d7e1c2aa2ac79d0cf6514e838908aa4bb0d3c9d1925ca7673fbc9d98fbaa8a339643788e54a78705dc9f893c2a89f1e7433f544d8da613f2a25d3f101915126a2181110631511e1f183e10889048609084f4a88b1c5c0c3854b0a35510ea0882e6a8830b9c18c543f8d6e3e82411d15f104643d27efcaa91fbe304225bc4b70afd50f60f981f701563b5aa1dc63709061152a03c6390546501c05081f8a873048c0be5433840a50caa1bc6a50a9e454aa1ac56520d142563c9839b219e42548ea5433816a155483b423f80aa08faa18c64d23a94f4e9e990f4a85f15b43b4509f8aca427aa0bc799282d4f3e9e78b9c980f157c2a4855b180d4e6e2a0939aa85b48d48cd540d8f0a1e042b6940ca6b308149ac542b840e162aa14c08f0511509e451873ea84b5044011542385120a0403f825281df03bc2c454219dae05fa7d2c7971f49507e2099154a83b09d40bf541b82421302a0cc5630ec9018e0ad80628e6722bc44387330de54c1e3cc93068d3b003400d80c285bf0b7c34e535f8f0a1e1c9af54178f1a2ef271bce371c86109471954158eba41ba41bc18f106e0e3aa09c5d30ca9504608c811ca80f0294a03540f8a7e2e52a06c6c90ed1502e2f88420a813009c0148cb280c7018c9fa4dab80a601446d54b5d8da61b545ae52a3a54646b2a03c639054550162e69396a80741bc24b54018be2106297ec1ef25f94fe62ca93f880d300540088007048a3b64034407588c201d277cc6911df14ffe3cc879d17b93e7e7cf85f108894ff62f8848708314fee2e59396a7f3165c33b53f78abe152c5fa53f58f0a1e049f253f38c6e11629f8c09b013207e2685c6d30812342c28053ef8c720a7a9f6c55515dd4fae05281f8a7d319442a6867927cf417c87653e59f86094a9dfced7277e008a9f1c76506161daa9cfc6d3273d4f86104813d06c63f040eb808500fe062c0c68023044a08ac18853df836e03229eec5af09814f6e1f383e109dd3be677c84f4a7b310ac61853d787563e1a37cc69f0df14f562a98b28a7a71f048ea53d18c720a724f0d13d13c14f3e2a58b949d6718147594ef580863bd29e6c6b70d393e969ac86d31f494f2e3c38167279646741f18fa1044e08ac19d53cb8cde19cc3c383e71df23e84113833aa78f10249e3858aa79317a431053c7a2ae432a9e2c08f27614f0e0a080c8a7830d7c67c53bf826605da9dec227044a09fa9b9c35126e54eee2b883bb0ed54ee62d085a70ced4ede1da8f86a737433c38d939aa76b0cdc19a8163049d4ece0cb829ea7630d8c9be53af827a05f29d6c6051d694eae1b286c523814ea635f870ca467088c91953a78c5e195a9d2c18f075e0b6c1c74ca58d9232929d1c22704560cd29d0c63924e94a2e9ca928aa4bf1e143c0925ea73f476438c83a1273b22f43a1539b90de222a9ccc5e90c3d4e5e2f4861ca72b18bc32c52958ce24a529c9c2e3071d4e463c686a50ded4e3e007801d01914e361b286b523810dae10d836aa71710e4144538982aa4bfa9c3c18f24094e16047938386c64b12121c24300d14e061828766a69318149a4537f867a4df60a2817c82cb14342848165083944f61f383e30a113be611583e70d3616ca1aac355227a090477c537b8c361c427d9c35d1f654de61a8900ea6ef0d9c386537582b60d6c794537385be403a3b9c3530e191bf6114822725bd1be637e87730df14dc60f791b2896712cc781536f800e094a9b6c0b519d14d9e3c89366a6530d8c994536b87361c649b4c6a50e8503ae07581f8a6cf154c2c1536581420a7a9b1d0cf26c3446c884535f8a6a07cc28844318c1610c23a3c78d0d4a1d1a9aec56b213d4d6e1be829ca6b31e5c2c5513585b63c2a894d135225140ae1af902aa6af055427f50e19a9243827fdcffb0b114d561208280a6a70edc32d535183da14c29a7c557074e4bea9a6c56d09f14d2e842865aa693) (ReplayFast.packedGroup 6 0x85c193c3b71f710b7e2ea939480ab015481b42359dae3fc210fcd5304c2362a0b2c21102f1046618d83270631024e3c287811e4208d4049876723f61daa049cc43046a0eec02283e11e4204640318f5f02ca108c39880ed0f0a1e043c387651d8a460ca3680c9207a131426d809305be0f7c37687090e1a10d41748d65043e117463a8c69189630e463085c70d5e0f6c02a803302161eda22ecd991b3a3df42e38e2687bf018c08c823507c20eec3c087851e421d948c1946d1d8a136c16f80450192024c81e8f5f02ca108c39880ed273210cc6b284b308ba31d46258c71187231ac2dc83de88bb36ac22e85c31b3d12ce6a5933718e111766ce8f7d0b8e16f475e42df8f0a1e1c2f982511e4e0b7c7d0423582ca1e04790811900c63d7c21180ed0f0a12cc3b987670d7e4e6424882351e8e02f422e8dba846b11142f894470f021e143b386b7084651b47d0823498870c04186817c8ee70ec408c8f21096605940318f5f0ee617a421180ed092203ec8708235846a36ea3b9c3bb02ca111424881032306502c7a982ff239512ce0318f5f0f0a1e042598f770ed512ce2f9816500c60eec62184b30d6e1afc17a83012732511c6b844b38be6059403187850f021e1c3b284b30ee6187a621d18304a112ce2f98495288e406c7cf80fb020609447939033279612cc2bb4c3f9a9a31346238c3f04be310a626cc4d04ca095c6284c4d989a31ea6a6cd4d04d209741318d509ae31e1c11385f31f424ed41264d4d9b4a35341308d709b4b099c12c8da49eef018c2f98f77041607340de80fb03f24c4c992832f06213dde113938f230650fc793c5f3049d3c8608c9394989b096c6264c959eee171c2e48df887bf0f7c10f8033021a134497b88a1114e1ebc3fc80551e42096c64a4d9d84b23c9a08cc11920321e043c286c70eca497c2cc81650f0e36741fa8045258248a498784950aee14d47db911f02ca10cc6cec6c70232497c80c85970b2a05940318d9d0086174417e82f1088a12448c180c90cee502c9938d491e164c926cec1190b2e40641d8928d0b6b35946de82a91c310b266f88e1b09b2347208cc6c70b3a166c03187850f023f649d080dd020616d41dd80bf0ed204640de82c9260a07e2620cd4b18e24cdc6204d4b9b3a41146a54d9d84ce09646ce45b582ca17542e5859b230616d47cf47f7a35e469c6388265188116d60b285d50b9611148c1806302ca1b1c2ea93a10206166c2da87f70a0a4fc4064804102f11fde06e8f0309ea235479792de8b6b1e1c2e5806302ca3f642ea93a12452040c2cb86751e9a03742cc85b508463e6428284c103f24fc429180c9004a368c6b28f210fee31b441d8df11136380c22f8e14a743059424893f8a453002c914533784ce096c62552f78d0a1ab2953cc73248731041548c549efb09649dc4dbb9a764bda0b2c16500c6189435f87810f0e4dda69dcc6d1b32329612c8d64958737f46f8842718d9177e183817882cb50340b28f7d00c619842ef8efb23a6438c2ca901924be32941ca9183092e4a9c33a824f25a5177e0b280630bbe0eec69d9019092e3d7c33a93a128fd177e0b28103248603eca068f7d00c619849c7946d23062b0c33786730cea50fc24b839507624a9c94692df04a236ec65287850f021d942b1915528de31b470b85df04d2376a561d18302ca50347be80630cc24e84561849728ea19c4a3c824f25a64a9a561d3a102ca018c3c0849327f23d7c561933728fd4a9e9e692a6a82b128c70553378ec241ba561c1652742460c08180fb281a3df405680630f0a1e043c387670eca0e541d885370e122b0c8c88f1125a54c9e03187870b2a165c80c93f9266e0ec417e82f1251a0cdc993540d82ca490c9e1cdfd18da10a470b5243890e125c9548d3b2305059692184970cc2018c7be864322de05941ca83bb272a175433a85952306093c2438c93254e4b4e6368e1704c23662921c06322de05943b19242a54f2b3457390b3148945be2f485cb0c4105960b284970cea45bc243862f25a6040c07d80631fb219649e187850d8e166495353c382321e143c086c70ed216642bb910f0f0e447c9e187852892510c7db83190a6a050404d80c882331e143c086c70ed216742cd8599222e02fc05e81cd037a0c640fc81191db20b9a0b2c781282a1e143c087690ae2158ca0682190c5e03ec24986592272018c7ec85950b6a16642cd93f9265e05948c18c93283609449e1c35102b64f0aa0dc0ed25be3cbc6368d651b320964a324da398da35941338e1698f331e46b782591b452b0e5748acd148a51dc5614ac795aa29341cc8ac6a80b24a4499891d11ea401448d53cd95ba194457345dfa87e0ba417e93cd0bbe3e82721cda31c86098463c52a7828a3e540be8351063251cca2152718d7e1c2220ccae115ca1544522416588324aa40b292710a464a9a9f1c60b0c122ffa793c0511e4d3b361548ecca77301442e153298f021e1c9d445c38b863c9e0158f271e414ae61159424a4e34aa40b2801309811a6e34d941a9bb31e143c0927080eb17046bc4063a65203b4108808906c64ae424a849102fe4bf41b18f5302fe0564a05817d028204f47c893b108460954a36938f0192027c0318dd9287e10f4186807480c7055c1b187852772018c7db827f0a6a15dc9f152b986c6022410887812652)) (q (ReplayFast.packedGroup 6 0x1ca42d944038092100a423c0a708b50f7642383dca93b073485c549b89be3f32a4cc09f0045525e0048404a92b17742005493822e008aa48c6dd1f310b5e34482d6879f1e941e744bd8a46130425e86e1223d523e03e8f28a25b45748968500a91b155c1d38fdca9171e9c7e9527b807a016c93d54898d621aec94a54878dbe1e22192c6cf0f0e0c9411b82d0a8fb1e749b9460181521802a3bc3bb0ed951d6006801b018951ce7648252a8d716a42cd865c99e333a467884251a0543d63b185908d271a5c34987888f8317bc128437b8f820dea346c78d0e3243d43e087428d171a343458788a85b080c3cc942d079151960fe83a9016606c2a31c7170a861cfaa2dc2031ef1450e0fe9142a8af04dc0a39016a893080c1cb83c690171e7c405543f8f3a202aa12c6db0db216ca7e5c79d10663f2c7a1541b8f520d84820508984064222a0bce3d1c8a1334719540d82b6085436f901106b605ec17d91c0a8170d9c1b18624a8070d6c8555089a11203d2a00c7a925e93d063078f40a79b1e6c8c253cb88a212327a0c6150e3d2026303879501a63d0c4048f40a77710e48c853b98f2a461443d887d115e226437993b58ef21a029d0c50500ca107a03dc6dd0a1d01e603d800100f14e662e288730d0e40829c0c3af22f14dce33480d3223145ce6368e17085637c2766cd851d992b868b98ae0a6bb17d43c451a7a34e189299fc5ef04fd4cde7ca81d4a65b1774201412f8e3604ba993d09b05a219d4a0053198f4e16420c6c13b0262405c0fc818d21d14c3e6498920a60b3a64011901700b60b42972c22705a54b761018a4a848701fc121468f89f21a3c27852cb84060f1a95cc669058e2024934c795277546be33387950c0a1a0444b889d10ce46ba92dd08901e547ae0ad8176a35f215c68551a784fe17bc30e50a18b421872710c6050df5347e85080f69a0b34146f98e2109b2347a6f7c4d51bdd3b366ee8ecd1ab9464e3758788a3230174048517395fe181457e4e0d9be638342678d1ea2df07f41d480b32659432e02483fe88ab18ec22a50a98c62195a845c5730ed9420e3ca946a90431e64405c20728c504be1cb828d0f3a19a409782c503c6079c8b9412f90163d6c410882706f6077c84541298b92133c08691ea800704bc0018128a0e3172c2cf86310e02187a822c79b0402496a819c4490cce1e3c32685470e2e19e444e882510ae147480cc1e708f92c2e26a84cf19f906a60d281a91a312c0e5818b0b0a9629321efc55107bd37fe70e8dff084a37ca805c6090cf93fc697086f29e1b00bc7864fb3840e420a469c53911a501d632180749f3f1e5ca0b4f478e4651ca6e2c7a51f65369e10a900a9b3b19ac8654b538dc64dca34cc72126b917ce374933e80cf17e403344b387ca1a62049d4471f3d018e6ce84b300c64ca431285f31b3a12cc049806304222d4c6d38eab01fa47d489981451e8d369e25985f304222d4c049807d2652367410b80631eee369ca428ab696a71e143c08787201e056c8c8817b05f61d9a55ccab916a637145cd4b53867e0d145a94f7d867e2d426e2c34316792daea3e915c956f2adc5a6cb4d06860d1459d45f39b3a12cc10b809300c61e043308643189a45bca2b85f320de421424982df272a03f43b1875d1e423714a42859b0b3a0c4c08a946123763c245c58bdd150a065c5b590b28be712cc0318d9d22de515c0498c4d042e1e1c16f807d1eee52146ed85f3215636c455b4b4d969a0cfc5c545f38be64c648544f77890e4aa27a3c5990d8e0c6c18b83b128853c863b1875d06353b3612d8d929b0b3614132825f1a9d36166c282571b5d32e61328cb89b4f12cc6ed4d739b4e096c6b94dd994d63792626c03d1f691ffe13587ff105512ce2598c4d012604048cf4dc580ba4aa26ddc16d03f112ce9ca85d70d8e166c2cc80930966037c6dd8211010605cc0b6835100fa07e418c9443032e4ae26ddc0630966024c06f93950baa1b1c2ce859b0b3236748b7876305fe13e4108808302da4a240fc932f261e384c9658483290a119c5e244b3a72a175c363859b0b32024c3c293f901ba36ec108808302e605b41a8807d096607e26ddcd9d0f021d8ca014da59b4a3ab26d8cd651c2e096c6cc4da59b5a096c6c14d9d8116024a6c5c3a31701361e2ea91f49ae3016c7934d5383e614c2602c5490aaa30126a8c0a70a5606721f7c5c9006e0fba6a6cb17163a0e6452b4d4b97220e8c5454d25999a096c65d4c49989237a2682cd051a4a134c68d4d0589ae13546fc4c499abe096c6ca42af855e312255dc34115752d7e0ff85c28f6f1edc19f834516bd32b63cd926921d931ee2f9824c98e31e6ca2d4c6989b63f4255bcacd15d20d0455b45c38b86519a629c2db1fdd1abe3cd92dd0b11024e3578c53189a376404992fd1fe1314e04986af233d31465668f3915c92ae65798acf06822ae2626c7850f020bf49c042af9d9a35641578cb89893371468282a71b0d087e10f8db11b160964656421f843e312412d8c52843f099c10f4c4ba5fa3ca233bc5f1090e19da623c21118874bf40bc4b41949e0e8c56c4abd959a0e8c5224a4b8b86422a3dbcbbb06862d023b9cad5157a0d045844765840e080452147098c16182460646afa72a024c10892e48b8741c4a2744b3a3260c6222ed1991f6d0f7e29c8a4a842f) (ReplayFast.packedGroup 6 0x1c44c287d5133211142fe94c9250e14dc29c93db13251f56471801d001e0f947eb8571131a030c47f8449016a33d2259c5131336551c4c7866701aa0f8caa589990f46430c84e88590faa03d40fe88ff0ae23cb48e884b2a187008400b801d001e11244c4505d9336238c12a9547131e199c06a8017001e01ac04890c3133e55244cb954b1332421447f898d03fa112407a905d2139552eaa48997040a1e6c07a865f0fa621f444e90390d0214dc29c8607132626749edc6bd27b555261f283e70d321c8447f852d0a6e158c4c68999016a3b6a861c99b2a8e263c33383e307ca0f9c3c79549132e431c4bd87192a96430c3bd899d0d9e1b4c88f8994aa971e3caa555499336551c4c7878f0cce1c5caa490c32a9722644c6864d0cfd55264cd8021002e0074007899d0c0e40cc4c450c38f1e01acaa3898f0cce0f9c86194912a9226541ad89670dae1deaaa3c6752a8d55263c783e707ca199c221898d0e22193436791a9112622648ec877b12f61c5c8638996a1870f941f3877d0f021e9c3d095471332267c4c7820501aa03d432f887d207246c429b852d132d21a620488692185551e1f183e501d21232aa2c3e107ce39ce7518e73099a3ac2aa1c3e307ce55060ae850aaa7f0f841f38e0caa6f1e7ca9b553d832245328c4c5590a8227aa4c0c90913022754a9c819113a2166c2d489d7136219648c44981aa72063c4c0859b0b52275c4d886592a7a19441cb8deaa73b0f8c1f280d301aa4e72a9ecf87132554ee29d89b08edf03a43b75539841204f40eb54bf85b652faa9bd449105e21fc8c2539d937e1dbc4aa50638e2e418c3c686a510da4e72a9ac20d076a075aa99c35b210154c63268c70a6574cac18d517b841245eaa97c55d15214bee1cd94369607057494243df87be2c0a954d14b25520b4275fc7570e9a1e2237ccebf25f620ac29b88af0df213daa96c6c30e1d53fe0c294feaa571a4c260552985b60ceaa93c5f50dd2112a1abc3571fcd41de0c28555073a02ec83b55259e120752a91c39b23a9548629d85550a9a2a6aa8fc15d23bd41362ab82012099547631e829eaa3717d436e844aaa3318f41c182a2aa2f18bc3188788aa2b154c5794cd79f4216cc31a82ce865f0cbc66b551385b60ef2337c7a10e210a5e14b866f210d1ac635886bb0b655446099817a831b08240c6817aaa1f07c40bd550da2963bca980c30b2601542e2fa86dd08415426187870ea05340a435655058c6a5412812c5c52049541e1da8fa894034adc06449ff94020d044ff5505a4da0a7405082d0aa0700f413680caa24b172489254138eba504aa80c0dd05a10fee1ff83fb07f9146e0c3851aa2af03548399157279953fe38d851aa9fb1b5444454fb82b64c92817d02f00053b0e1ca8ec31f4d53e6080843f012153de10991eaa9eb120495754f38bb6032aa78c0a3090a115aa77c5a10b32187222ac52508a953b627490caa3db08540ad835923d9500e36f94029a3f080c1d180b31a3d38863698e20a9d70da48e350ff83fa02d487f54e9830a0e840d8512b8f520db228dc2010a7e3dcc895851aa3f7075c8fd81d28cab172c32a54e78b42166431150cf8d2a0b9a438c651216521562e9865888fb02ec91d41e388921c6c0c490cf0a3a21c40f1885508f94afe27c92bf09e9539627394e38bb21012a70c50708414b0e67c92c307a5524e10581d681ef00eca4940f181e2078c07b53b58f2a20ac41688af11324ed437d54df83e60e3a8ebc0d523ad537629d84490a3b1624895851c9dcb118477253938e4e4e4aa18c78f2861201e1a683cc85730ae4403867a8ce7037496f82cf03f219cc992505fa0be40e2a6dcf4f221153660748693265d4fae14d8fb181424faa11cc23901a619a47d890d701e9535e35f870ea9ab1b7c38854d38cd253463cd907d2799440e3cd9103279943660fe90d8931326344c4802284d7181c13542d7821e0b5a6b8c7871ae20ce2a67c63308b5533630886170b654f7611482ae9d7b047c9ee91208b8317042dd85c51d79532e2e58e930ca93ad62dd85c51d69303e3288653181d308e328865318453a4e2cf85970c3d39867498e60a993168c2cd861ea98f16942ce861ea98b16ac2ce8654a987165420f54c18b3e165c30e52e584524b9208ec15f023a52fe36f8336a97b0b7419954bba242074a6a0c08f02f9133e6a08e77099e3a9aa5cc351215543be35f90ee9b270cfc658c2391b2506a60d48cb1034e3302a4aca8b17e2155c5f552f7808e3da28f2c04b2929015611080548b8f171c8f292f6a443010491051298f2244a2749ce93099a3a2a9b8c10d09a21a142574f37a79a3cdca33513f8a863fd257ac545227d1b063609371159d1b063608af50f1607bca5153718f3a2bc2437c51b10cb21bc43246c18f1a1e4c5799371159d1ace36086b30b6552de186830102f541de1009076832b06640ca54998072526222cc0a308b152d60ae94b3841205e23f3c7e70e8552c613a8624a95f230c457939087a3066c86384bf07a152b60cd83d18e5a0e3a1b6c36d04260f4291ac5ed08953e7636e8f9c8deb48d437a54ab8b3a16bc36648ad915a1bcaa54c5cd0d99529e2ec83fca94b01242024195832a008a9bbc36702f943be3d09376878b43bc1e254a3876e0f4aa50c1f50a69527e3908534a18f066c86347258e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x26547c281b11fea0554145839512f6314c4b346279336238c10689490c4e14dc8b388e30816267c1f38649132e3b54322464991c61924289820d1292266c4718537207221dc7ad8f8505161604205899f131a15dc3df911712f51926205899f0ae619164c680b511fd189e4718205041a25244cd866906da190ca2e44b387ca0f9ca4f440b8816194c4c6440b8816266a254c13d03a5102e2548999081614dc10689490cd232b2205c4a91332102c47f87312a7a265c29e946b1c3d12ae1028c708953102c47f84a90ade2634398899b28d619344c9840b11fe0f841f283e7099e073488544a9931a1cc44cd946b0c9a0db4056840b11fe44344cb8547041a25241f28e9f0892263c249848f1336238c4c2878f23b619fc9ed440d8296239a205c73128d6102c254840d133512a64cc82010f2226342af820d12920f941f3898f0b1221dc43c88510fc2228c8849107132e431c4bd94e908d2430a206c40b133208043c8898d0abe067c398820d12920f841f183e507ce19a4313864d1ee6238c35788790922228c4c290c312f6431c2bd8e95084a39f2205c98d041a25241f283e708160e844bd90c7081a263c4cd86270926238a206c997131a157c106894908924d847cb440b931a266c10689490c4e238c2058493131d102e10689490c4e238c32686690f1e157c1f083e507ce42c44cb90c712f650c446388c510ae22646ce8679092a26142128e76841b0f841f183e507ce551c10684b3081607744c788ff133e266c3c784a9081a25ec38c898d28d6157c32690b127a6265c826828b133212547729087130a15849af8993132a0fac2048e62881b12a4205820d096607744cf899b2a8e263c47f8021002e007400783e507ce431c206899689530834259840b03ba267c1d488fe881b42c44c4440b841a077464d84b311fe551c4c7820d11d6263405c899708921524205856d132612544c683e107ca25d44c2440b87c20f8c1f2836d1cd23a2408084951932109c4c240b98ac62672058c8d907ae0f841f183e507ce0db42b685631326265c1f584491cbe39ac7328ce7081a102c3228649095212ac05c80b1206d23ae25988ff2a8e263c4cc8201131a15544cd86670ca231c2259c20d03ba23ac4cf899b0c9e551c4c7859b0b52195c1f283e713be431c25949df933e266c3c7866712f60e7c4c692931f0622544cb88a32a7a14dc46f48eb8b3616a432c9547041a07744c7898d11d6266a4bac3eb1ccd23ae32883e50d3212ce4cb898d089238221b6c3e107ca33dc4c6420d89664a1c1b6903b041a14dc8c0891512220d7c1098cf9079a243c1ca904a91c31e5406a86670c0e415a196c32d04a10db6259928711c20db2473c3e307ce142a1b6c20d0166067c00e800f018214dcaa3859b0b52195c473836d199e193c84e436d8b3616a432b80b3033e0f941f389c713ea0ea447589e7218e0db48b589ec91d707f40c381b10fc221e48d890e713d9239e0cf801d001e030480a859b0b52195c00e83e507ce0abc15090c727ae067c2bd48e1a07612ca41bc659055d201e4ba919d13bd1ea68ce896c841b083447687ab0f523b3c46d47a99f0e1ea41db88f28f530074007819f01823e1c2cd85a90e62195c1d5836d8f56086c00e85a925860a8480a82ae841b0834477435585fa0aba106c20d11b6080429b879b0b1221e43f0835511e21ea440388e1106e0e541b6483787ce0f9486388eb030e14dc41b48078a6e201a46fc64f23a90d561aa88e10f3614dc10688db0402162443c87e1100f201c83d43558f3614dc10688db0402551c473858910fe199c7dc904511ba0d54a7e88dea08b181c8224fb987ce0f9486388eb0e2e40ec4794837a506201e05d88e4841b551c4738537003a003c1f283e7041a201c46f941b11e21e5c36a88ef0cce511c43b88870e2a4db43fa88e111d60eb438b88f31f72031441b54478f2e160a9b6c3e507ce1c5438d87f511d5201e10683b5100d4a1e259954722c2126a88dd11b13de1e6c4f9511b8f2a1e5c4f6509d8ca226f282ec3e107ce05242784fb9841a0ee47dc5033876a0f327a2c8fb233a242a772c3e507ce453429681f50f0a0b3a6f6c3611f1135f615082ce9937166c2d48658933b0f941f38d7c923f247c2ae855713a9247e484854f121d1f5684e911b1e8919fe1f083e31d2a109c73e44b3aa8e12643ea898d0966247caa3898f1336199c47183e107ca267464d903320ba227433f864d133e37b494385711dc94a1e4c688e3003a0f8400788ff01864db282ec0d50fa6215c079909d016a112494388fea0670f841f181fd11fe023c8194c9b81aa0f841f18c9b20ba03c4079806b03fa23fc819c445210a17f44cf9033250f265c886c5652a79417606a846308de42747a791a89937199c3e587d310a2227484e84610cfd267606a87950f1e26744cf861b210a511c47f806b03fa552407a910d132d12ceaa3898f11c6417425992871336267c3c783e107ca51ac4c6864d1922326c8d4846327b722743e980f0a50f266c259899f0f1e417447182552a8e263c33383e107c60f941f38071130a1f54222898d0bfa532432690330d021e9ca458997112a50d429b90c7114623fc4bd90c3874247523ead547093512ceaa383e507ce12cc4cb87210a5a158c24d44b3a0ba266c47182552a8e263c1f083e30966) (ReplayFast.packedGroup 6 0x7ec0b9836711fd00c611d822107c20f941f38d6f1c6638f471c8e450b9200dc34484cd0d563f1c45288a710761fe4018826d04aa238a2f2c5e50476376a3dac22107c200d40198d768bcb0c042d8c2211aca166c2d48de50566484c70c459387c20f941f38e331c7a38e47208e3b05ad0f5e1f083e507ce34bc2788d371a7234fc28a84c711cd0b5e22f9053247108ee11d8255044207ec2cd85a31aca099470b828f88861882136c5c9267508ee429822103f60f8c1f38d651c1637f42e487b52676385c3f8880d05ae0c7418f8d9904ea16c2110c5e50ff6088411d828f07ad08863fd85e510a607ec8f085931d6a405413683e307ce3a947478daf0bce08823fdc1fb23c2405413b85930e1e51846e782f711fd17960fd901504ee376a2c9c1fb202a09dc6ed901504aa07ec8f083e3047623bc1eb831f051e0b5c747880f0ff608fa1ebc1fb202a09b46cc428f90a616ec2f28221863e088211dc3e71c150886110901504aa00742d483d707c61a2416b880f10221fec2c9823f04760a3c160829f1b8523fe0d88fe313b123be17c8dce91c7108c0fd8017001e024447788e302023362477c1fb07c20f8c0808cf091d7550c4d948e787ca0f9c4e8899d229a54f429689db03da1df42c8891e91c7108c2cd85a306ce188a3dfc3e107ca1efc73c48d9a8d6189e88586271cce11a4674462788c2189a429c3e11be119162cd85a9244e467a313c46f19e90cd616d833506661e0ca6f44ef89ea1d8427841fb83f631b41f083e31586189c6b284ef1c360c3c182817c8a2f118c66444ef803a145c12a83e31bfa014c1f38e0b07c237c434f85c5099a48744d280ed09de3f8c0a4949d120202cc664462783f631b41f083e31586145c12a8df1005a37f42e48f248a2f005c2cd85a31246145c6b28ca504ce098c6cc8e171bb609441a98fe88a2f0f841f38517060a0c0c70d900709ea269228bc59b1246168c6ed82690c42385a0fdc3e107c6108c22281fb04aa31b428b90151ac9145e1f08df1005a095400b85a304c609646ed8d990a2e492c6e7451787ce382c34483e11be2168ca648f4b0dda386c2668fc683f70f8c1f084450c4e19140fd87330a2d1efe68384631d391cce2cd85a90f7e196470c45178c3617f44db89bb0d9e1e541ea851728d626f43408e19112e1ccc44945178d9e02e44da83e507ce382c70185171dd107ee32283e307c211142fe879b03f61b3c429907d0f3650ac8ae802104023dfc48248538c8a07ec36783e307c21114313861b13761e6c2c085fd137a214ca1590ed22be00842a7890513620da48724853937a0f541f083e507ce21ec43b88af0de61a7c35289b109de3f8c0a4857b218e47644be46cf8cd2199c33cc94d2a8e26ba1eac6cf0da644f44d941fb87c60f8422286270c3607ec32285fd07aa43b443e88990f3619fc32886788cff19a433389c92a8e25821eac5370aa614ec4fb899d13d107ee322879b0c4e07ec45a887f26ce50ac87680210a6e14ec86283e507ce1df43d2852d13d507ee32283e307c211142fe81fb0d9e1de4369913d07aa4fa44e643d5a762189a0fdc6450f360f8c1f084450bfa0f9c37d86f3067a1a7c33f936728564574876802103f614dc2a683d509de1e944ed47bf87c20f94357cdf108c2380a33fc3e10c9221f444c948107c60f8422285fd0cfa1912324c3e51c0519161f183e1088a189c30d85fd08460f941f389b913e6192432288ef092212544e3911b13da1abc4f3853b0892160c64b8e671d2e3a1c43d8053115e19fc37946af87c60f8422286270bfa186c32288ef092a27b488d89f30c9226e41f283e7218e260c35789110d3254f44fa856926ce275c43d86a526711abe1f183e1088a189c30d864511de12544f6911b20ee26e233fc5c5099a4872322c9b9003a0f8400783e501da19144f6848f138e37c47018463089233244f3910d0185192636786d313c1191607689f3137216041029359093621f4aa3865f12be034c1f083e51be2380c23180f28c4f166c2d48925127219643288e1888e71e0c3be870c884b1e849d4440d816a3322205c15b06b6407211fc5e7047d06c61f083e71c25035e3c18766816325e48ce89e2804302c44cc802111fe08041068949133626343348d7480430f8c0d88021131e0f94205899f01be018c24640218816267c106802101ae25ea010c20d12920f94205899f0d32265c05889990042005c00e800f13120db629d936281af00742d4829f222d02c60d8840d0c4e102c4cf80b9132e06c44c6820d12920f8c1f284931336263c33480d70892442442988511096224c1b688ff0a9202c43ea86430ee211cc33c83eb084a264c2b68e8886db189c205899f0b3616a42b8865906d9189e0d8898d0b3616a41f083e3092a04044cd8659130a1944748440d892a26120d8c40b133e06c44cc840d003a003c84280c28363102c4cf81b1133a265c20680ad041a266c4a488e30042005c00e800f22ce14ec4c441b1881a02b44cd88e3041a252429b81b122ce2662206c8e30816267c3138999081a19242b886448c930f841f28648881b102c4cf8627133202e44cb83e507ce10346628515198d1926233898c881b189c4cc8ccb0363102c4cf80b9132e08344cd894911c6034c29b85710ada23fc4c981fd030e03cc88e87cb0f9a10347ad886d0fc2)) (q (ReplayFast.packedGroup 6 0x271c4e188d30a721c6c37b85830daa21fc4448669129e08341a08f3889d7166c00e85a92a8e0a8c0fd8221020220da256c06301bd0fb61f283e70a6a217c29643cd899a2bd21bcc73313750d363d28cda811b02340fd42a98f46369a001c6890005037e1f183e501bd09b63cb926483cb083447c40c19b6a35741548dde8163081488140979b6a35741538cbe8007166c00e85a907c2003c1f3814500060884278856f04d9000e04b80030162081c3c88e051ef502c600180b106c6025c0108213079a0304010820d076a0eac0f2891112be260c146882283cb457443c887d114622643c8864f117e23e44a3855721850306010820d06c608048e383b5075623e4488908f11f9000e058836301822454104800320660082001c0c101624f144d6954313c627dc1b18097028a13144fa92b10c0a000c1a688f329a6455c4e5954712c9030605893c5135a550c4f189f7012e0794060837883cb025c4fb879701624f140a281e5069a23cc8c2887d1106226441883ed258e27d21f6c20d12ca3d0c4fa434d93ee0d8c00b85a30422022477589790682083412992b1050d07964d680c18c0a27d2058c0972a86051400e83e1001e0f9c0f289f713c625043cb86d3069a26b40fd822109e213d4035808b0a6e1a7c47982050b0e3b7443d87f1115e067c05980b10de6030465c434d83ca27dcaa189e3012e1e5c4a081450846182c1a6891504020de419e834506860834010897912ca056ca7b8593139619ac9e3437984023e921a6c9410c16550c4f186d30f2e0d348c086fb004249fc45b434d92820cf41a28343041a00844bc90131d9e1dfc85541e5812e550c0a28791069a08244a48379125a24f449886d30e2e14f41f684ad124624b4369820909ee079443b858283cb248c49686d310c613ac48c815b06a2164c493934703c20794a6e89248b27551c6b8881489d7218c1f183e509d513de1f183e51dd624642c1887b10ee219c275c8872712198406f8926895b248c3c88017001e0f8c1f2809111ba3bac8c2891910ee220c43488871062249c330945b091a00840fb917e87db166c00e85a907c2003c1f281fb0116031432e862712490de64a4879106f227a429e83ed135607ec035808b11e23b744dd43ed8f220fb4010900d10fa22644f986090cfe1a021f6c423077e0ed42c993e713e50de64a487912a860de430583ed067a0d141a1820d0042404c767877f215625dc4a1897112e63d0c33486d30e2e46d21f6c14507c20f9c8c08021074a1be2001c20707ce38fc694810d00064c1c7d287d70da212b21bcc20907da0de4103802106be40ca1f6c345041a404ca6482211b090de63c89543028a166c00e85a907c2003c1f283ed134e07ec1bc808b07aa031432e862687db1e440a286d306f30f841f3905d09ea14dc34f924c869b025c3c88145098a0f841f38623069a24040fd84f109ea01ac045853709d6236c3da80031dba1f6c41c83ed10a50d3647b891311fe550c4858791028a0f841f3860b126a083401087fb20260d7c44b889d112622bc43f881f239e1bec34f834309ee23ec29b8fe7069a230416a88fd03be1c641cf8378926b0d14a1f89108ff7083447c8f431221188e1d486228b2726ac2c989f30c123d0a311c097028a155c100801d0b520f841f283e709ea1a7c8a991290e2e190c47782a1053e431c10689e912620d149a74097828a166c1f085a307ce27bc4f887fb121e07ec27a83a9012e256c044808b126a188c4d4860b1c5a0bd472a495b812e243c00e800f11da03040598ce105ea334a3fdc9ef20ba27c44a489e5100e1e3429b89b70ff627b24a4c5692a79201e1f183e70da61b5440347fb8e2e19343fd88871112224c49c89c52a8e476c4ad493990ae20942249019212d24ae1d7914891b30f841f288d884db195c13649078b3616a41f083e50cba4e3c313434d87560d3416d83148def0f8c1f3896f233a27020d7c3a1030a048c0d740b18f2e0f8c1f386f725021b5405848ff87c60f9c36986d51e8923be11085b491cf27748ce897291c7509c43c44eb803a16a42758221012e344469382f51a560e94152820d053e3452453cf7f004121863338a4a8d130514344485d8412074c424c1f302f520561f183e5092e127c06fc0df091920461b78d40901f1e7434047fb8cce19a44e2954712b519e606a80d30cf11fe64df856f120d1fc6482857313791a263648fe28c934bf40bf45e5a4024b2a2d8c0b522cd164e10680212256258228acf87004112be12c8c6087af45c48dc4361816648ea16cc2ab1ab10b5e16c8d6484db03248cf423b844200742d48360812f0b54110859b003a16a404b826d05ae197411d836183a20ebc15082ae85af088400e85a90eba1d849c382a128fd09b61108d650b3616a4136865d05ad0b666de82a719910b5e110938f233d09b604b875d0ec237941598e18847716c404bc853044200742d483e107ca0f9c11d8d7f1b02360c22f810f0d1214547e484af10c2217440a884905b2025c1b882a11ab108ee11d83e71c2a131c705423b9c2a19241f38e0b006e172416b403184420f8411d826d00620d846b78e330b9200dc2c94361844207ec1f085a307ce0f5c183830109e227641b0836506a61c1435f8021125609c44ed83a518910f5e18383e107ce0f5ca9f84cb1bdd09b62f280318062) (ReplayFast.packedGroup 6 0xc366873307c60f9c38b94630312083445e847b0431077e0ef81e30a8608ea0efc1fb03be16b42cd80030d9a078c1bc86a5031206d4106847b0f1a1ccc1f183e70e8622f410cc5a3110d08361f083e307ce39820fdc5ad0b36000c36681e306f21a9410641df8e2e08ea0dac1e306f2077c0fd8733136e078c1bc8797036a153c10c944710f2228ca31823a8433086411dc733002e0f941f3897d218e26d210cc37903c6153ca23887911461e5c2d6859b00061b3438b8743041b08841598d8883f707ec21181e30b5a166c00186cd0e660de44de86a513724ac49d641fb8e6626bc24789a0836306c476541e38e66000c4d841df8d4a06d639989bc83631ccc00b83e507ce431c4be418987ca3a7205cc7830ed10236a5787468043061c2a483a308f9005e05c81b50ca606d405c81890006005c0d883790f1a0234484910d13a2151c2cd801d0b520f8400783e503be26041da865d004233dc84a80c5092626fa0efc9090b3616a40ef865d0475077e484910d13a2151c38c81df215e21b445e95230a29077e484910d13a211243fc954712aa423c4eb41b18312000c00b8909036a0de405c878d011a27542a98653036200841da89810aea0fb43be8ece8363548c824900c831306d405c85590b5a166c001808d0d9a55140d881b501720de435285ad0b36000c04686cd003a003c0c4910d01921efa0c4c1b501720de435285ad0b36000c04686cd0afe06243df41b1836a02e42ac85ad0b36000c04686cd2a8a06d42d6859b0006023436681b10af906d61bc80b90b5a166c001808d0d9a0f8c1f381df03c644344d889b50d4a07ec8ce81b5136507ee00189b10172077c0f18379221a26d44b686d501be23aa0f2c33d19f1078e00b890483bf079400b83790172243c00189090d4a247c3c6871903c60e7ca1b874303be0dea0f1c01706f202e448780031212078c106828d11f107964db81e52a7a02e42d6859b00060234366837106f200742d489b1136a13dc35281e3041a0a8c4a6828d1b8d07961f283e7000602342ba87f50efa0de405c89b1136e078c767802083c71c6410392fa81bf0dd4432913e817302344de808d002e245400189db0b5a166c36680df017206c646c8189839a06c206fc5372a7a462200bc003011a0de406f801703120e840f289b51362418c4754189811a067c00180170afa037c05cc5ad0b36000c366954513b5005e04680b90e3226f405c8715011a067c00e800f11b2005c06140df81be157c2ad89da81bf26f42ae89b081730f941f380df01721e0c29683d3002f0f941f3852d03f6040400b40df833e007400783e507ce1df429680c9002d02e605c808d06f2000c1f183e507ce078c8a685350a6e1e141e9821901be062439989bd136226bc3c686a50d1a1d0c14588a3210e25343358399111646741b643d3833e16b42cd8003011a1b341bc801d001e030c1e9840d11d223cc35287be87a714dc0c28003011a0de44de89b111ca1e341d086a503fa02cc3f341e387c60f9c0f9851103c614dc29487890cc207941ccc08d06f2000c4de89b113661e34352939e83cb067c046890683c707b42c880b9833e0234001801d07c2003c1f2857f07da453438a877d03da062405c946b019233da0c4c39507320f4c01040b986f2000c4db89bd13620804a1b408d83120f9c76a801d001e032404681890e42267400bc371002e003c1f382210c8a0e748d09174811b078c0c4899d0a6e0f9c76a80b906e20de448781e511ee13ac046849683cb1e5c2c1887b10fa22bc44c891111fe181c37d8f43068a07920f1c1e307ce062476a88db0172243c10283790f2e267429b8587110620c425945938f6601da259c7970b25078e0c480b906f2078c25989b711ca1e5c61d88831062164e81d9449004112ce0c480b92236062425981ed0b2600843d294a28b270e640c4899d0a6e12cc0c180b906c241dc47641e38312267429b84b303ea07cc0c180b906f2000c4ea89b111d24e743cb8201286602d40778399119e01ac010812322fd06261bc81e30b261c6c399867f0d9e1a240c4871b06f2000c1f183e7136223942a281fd0cf226e4311882503d63fd40a5850b13651b3e24a89b913421b3c311886b10ae342c47546898e66078c84289048cff1ccc2c9871b03c60de41f183e7135e551c247894d1372268433487950c0a168c77446238f2a0f8c1f386cf1112168e36986d50f5226ca2c9c733136913de29c953a86eb128c9ab41e3a2360de400183e307ce078c39989b1136e26e436789b511ca234c29c871b2072188c4d9436d8daa25b20f1d11b06e2000c27584f70cfe0dd41b6820d0b26078c4e889e5200a24321b6d11b06da199c0f189e520ee24321b6c9ed13ce0db44af437586e213ac27b867f0b460dd4333866b12bd0dd688d83790006078c4e889e513ce25642a690ed10ee21fc7ad868911123dfc0108ff706ea4412344c3e307ce1b4c36a88e68cff446c1bc800307c60f9c4d889b713721b3c4da88d30a721c6c4d9862321d9168e88d837900060f8c1f3820d0b4626c44db89b90d9e26d446982070a721c6c4d988c10c47467443b926f12d9168e106837109d613dc88d859303c627944f382071ae9078e2d1853b03c5168e1bc8003100e4e6c4ea45938eee199c4f689e7040e0624a6e44f7a2360de400189bf138a))) (q (q (ReplayFast.packedGroup 6 0x25063349454927b11c46fb49398aa63fda49ac6dd0e1913ae115822709d524c61049091027e2122496c20501e5249e035817c91db152c4764925a98a10222d8c5550b61248e258850a923f1ebc0bc491980ca4a9248bc6150c1e16ca48ac54b22dd244e05a8f489223066c39691c3097e0e3a487c0b3216d243645381d4921702a431f829e921308247ea81d2920f199c3288a4a920b039c011490186a2420247fc3bb032215aca9c48fd87463fda47dcfc304a123e61268c7b0bee1e2247bc209027a05e2479c20903e6074c478c0bd017e1eba477c7930ca60e9471848ed830e414499893328a3b061c100851c91d7081482348e98baa3cea473c04101364f7a472c5470cce24e2443c7170a7a221c43b90fa91bf137c7de48418ac216440f791628be3154ca98428f8bde09d4147423d8be24d720c6c8410479000e001818c91bb000c66b46b180061ac246dc003229d23660018ebc81ef000c07b48d780065332359c0030d65234e00194988e4b000c392419580060652467c003297523360019304914f000c890488b80063d02444c003284921a6001945690cb000c86648618006522242fc003284108d6001823490a7000ca1e483780064972034c00300d1209600192a29047000c9df481b80064f8240ac0032529203e0019288900f000c86a47fd80064a623fdc00323751fe600191bc8feb000c8df47f3800646b23f8c00321d11f9e00191648fab000c79747c780063e823e1c003226d1efe0018f228f6b000c7d1470780061c1a38fc0030e3d1ece0018ed88f5f000c76b416180060582011c003004516ce00185b28f5318148e746978d2e14842614743844a089c76683ed0f520bfc3a147a9844a089c76683ed05fe344a3a3c225044e36c23a1cd0f04b63482399c22b044e0d447f34715811647d237cc1f7027a05ea2a1c54312fd16ee2cc85ba8def1e3c89143e1873e0f82368c669101d1b3e01f94f88d3b1e54710468d840e3cda344c20328f9090e072824286a70d4ca5f467f8f3e50aa33cc5f529c119760ac948e8c8b080ca33415f82be52f2311c04b265917ee00182c10036405a2f3c2011ff503be10280ee8b77168477c45ad8f324d222d4c79326d5168e2ad8c048b371b649c64571a0b63d9200fc5af003e3edc70989a28a87006c4e789911f66274a296ccbd054a32d228ac0b70ca23ff227ec59d0b4a13f2288c5631fa50b1e7b58f5d058d13f624a862086af08ac1138356843b0964632401b8036089c11492df043913de12e8d4e89d73f9c48b43e78c0e1a0203dc15d00f5087600d83e7043a126a259c3bb2a7112b63c9945a88fb03548444449868a181c018440d840621821f3c0e90cea4b9206fc6d701bd087600d86fd04523a6410e869d044a0f9c157429188921f5210ec78120d208941148571298a103200dc22b044a167400d85ab043a089c11488d707da252c4ae86590ca212a4a3681cb03a211f40cf89631c3e35ac6e08d9f1ba6348c2a385590066042c4ab812d03c61f5c4a282910f5e014496a8c72895316ac2ce8659081111f61f683bb28d911ee2d5859d0cb20894114840da8ea0aba204c22527b90fb6112822928fe0f9e2ce85ab0cb10f96390876887c715547fb43e18f1e237a1eac22b044a0f4e0a2831683c7066c0f143b386ce52aa1ccc7992111083e107856f03a90dee146866920ce19ea1bcc40910a2218c23f877925fd0dd633a93f2847f109c016831f047e1f1c3fe436d8bde09d47e242a3806a17148f9426d86ba541a11dc09f217108862e485bb1ad1086612d8efe841b1b6c2fd420b807e02420fdc0c3217200e48e540558bce01520d4c1a92011078e11582290e5a0e4a0efc5350a5e1c842bf40318f3a495200ec5c507e1000e64d80030dda00c4110801d0b5223bc1508d651c32373c159837d1bc9076636b8374836b19a4a6d944e801f19a400741b181660a3465e418990361fca00bc7a726f5003e11b82c6800706d4399801706f2000c00e800f07ca0f9c4be89b70476431c27b9543136606c40c488e5040a230443d81df120a15dc06180b319f9062639995431366000c0da89b7047613dc0c481d903be21ec80688a683bf1ccc00b897d031e06241bc86d3000608ec4d8886706ea1f0c4b641d983b21ccc04580ed06f2550c4d986d30362000c0da89b7047613dc3cb83e707ca005c4be90c708460f841f189050aee09b47468e6f193e21ec02988cd115e17142dd86f283b306d439980170006166c2d483e307ca0f9c0ef897d136e08ec86384f70aee07640ae85110efe19640c4872307621daa0efc1df041606d40c48733002e0de4001801d0b5225f44db823b1342445c0c784ad09ee26bca23887b10ce0a7c06e8ee3136606c41ea840909f9077e0ef820903121ccc00b801d001e25f406283b3031e12a20efc733120a06d4399801706f2000c00e83e1001e0f941f3897d136226dc11d88e50186431c2a28797030e15dc0598ceb1616233a0ecc3e703623a8a0dad5430e660de41f381b5036226bc24789b9256226843028ea4836b06d40d8c733000606c44d841b583121ccc00b801d001e06d44be89a1092a077c48280c503b1077e399849511ca007400783e7033e030c0598cfa836b1ccc0da8409136506d61f183e71d15062639989bd0476077c0f183790d4a1e340da85ad0b36) (ReplayFast.packedGroup 6 0x14e45fa8beb0a8a2a4229cd5210a7136ce6c98a470a9a29226c9c55127d9349612b8db2996b02ac453819707792c7e6928cb494872c7c56e8d93168906060c08c669483293c5208341148534b60e58d2c9cbf019472ac15d0841391600380111e1e032a720c111233213d2696c2f31a5938fe4d483bc9c7b16542d086cc9c77468c42f466b95aa0e8c52642c78cd60b1a5b6c3bd05d21cb2536c7af004604440bd4a638c7a0a721edcb6d14da298c1cf8a7c80ab0f6c02a4e398c7a1e22719cacd10162b92718c6c5294d0a6e14e829b0b2e00240654adb828a432a55fcabf15b60d045884e2da2e62ada6efd101289536d66da8ddf055a375219bc2f105fa0cda6dcccbf1e3a377a6dbcec31b6e3e9a4e2cdb91bed109e4e28e911b72109c921416782ce1ba4a944e218d2e13d2704c5eb0dd53816a428ab71bb529b61cb83a514d92db61d183a9073a2db25bacb75171a0e7c5b14b75874a0e5c5ba4e01827a201a6aecccd056e388a159ce1905663592296cd5d054a36d216cd1750a5a0ac416c4defa30e357c66082b51bd50c7e68e8e171b32386c18f8dce9b8f2fac79c8b909b871b8c19b4dc18dc6403a6ddc1f72a1d36be05293089b4f0bf48f08d769b3f169c946496d89b225b2281c5030f1135fe6bf827e99c333841de4d9d814a0a824e5c9cb299512de25b857a922f545c90f472b8e561c9c48b49cb939640d26c7d2bb1e9517263ca86fa80eb17142e480751b1d361604f848c9aff17bca3948238282208a6bbc30902f9040e473810293ab172c4ea4d7588be3a6a6b7c6dd0849358e3c387810e19209637488249ab31c9c39588d69a9f02742da4d47860213e265ec727072503fe07c80ff00721fe405e8cbc9a7b3c4c9f54d378c6612321c1c63d07051cb6396931a9a6b45b431a9365129134c648c84209a5f406c129438387060a72696c39307790dfe1bf83929a53246420f4d279d92092a665c7511995040e08180fb03f10dfe3c1837f066d233600888cc9a2b452c24d4d0b8b423eda681cacd25f22b9267eceab233d33d6768844499d713541974ce7865e136473f4ce185d20e4a66dc6310e4e16ca466c007119933663c689149427287c51c83411425335e843878125e9334e02192da999f1a4c22e4ccb8eb61e22663c30909f1331611e841c8dcf175c32346e38dce1b8c2d943818582006c1498381197b1ebc0fc4cb98e4a32b60ca8532994b169c1734c9f84125492306d5050599178e2f1860c993702949364c998e9e1d643c44c97a4ea165c7af4c5383e207dc4d981769893018c9d3450780ca141a5b4ca79073a2da261dc20903a53016810812c97bf02ec05b89f8969302cc5374b0ba136324a57acd0327b233a2547d4511c5d29463758ebe92ef0e443958976942327c43c1866e93ef175c8e6432d8bee0cb24fad5091021278e4f186568d2b1a5419889f3aa2e16ca4f8c6bf0f421d9a4f7c043234925de1f6823312ed233600988cc93db07d40f881d693bb27b44ee8a6e93db0e941d18a8693d7071c0de81f893d327a41d283a3154527a65d583a914e5279e96483a3074a29424f2c68b0d2a0c624f1c8890e0d2786246849a93bf011406249dd87522e324edc17502da4fc24ecc34f2405275e01c92da93ab483c30e49d3a7e203124e8c8a703f122463338890939f1ebc78b49cd942228b41a08a1a93971d3c95d49c98156008a4e3d4010c491a0e34191f8938b358c70049c3970e0d045a446b38d6626124e0c0a701463c224dfc06307791ffe3ff83c8937b1c9429946838d063db24d4c1970326008a283c507225d06de020816902de4fc44d480c3036e40fa46cc19111b126ee3349268937307c486949b782b607e24dac36f0f4e085436f815b2806507438849b3826605042fd49b1842203740fc4729828a1b149bb831b23c21c3a227c44f0e52528424649af86a244024d6c293032e43dc16749ab8baa23724d4c47b27e201043f880c2934f1e8c86845df8bbe05fa291c5030a42148c3c489191eed263e2ae898e934b08544d1c15d02f526862fd82d2933f10ac133912480ef137c91e405380a609a4214802900ed26767f385f3097d266e01e94f2933313644398f8f00390cbe19789991a7a134c6964999898e132469a432f9a62351a08ec10501fa056c1ad901103f2203c08e832f0ff202940ce499786ca1c3a4cac0d50cce446244fc89f17bd20961a788249327065c0fc4991a1421b324c7c78d26d1263610492ad02f5262634992ee930b222438646ab92321072306c5b90d56223c306453da32e14f24c1c37d05b649e24c0c1cd018d25fe02d8275214925f648082e692f716842cc8620806f1a1401b49798b32187a18fc687063e49f4777922292ef4e4c2d94975834649623ecc4e723dd00ae01582630b8d04ae3ec812a92e717b421049718bde1882093c7d9024d25be01a902e92db3c1c01a924692cf0d14904496590fa197c4964963a81e29c24b0c039245602424afc011012114f64ae8a970a7a2a3a4aec53f0aae2fda29cc5390aa251ea29cca8f0a722a2a4adc5a70b3219624acc5d50cb1255e003922a92ab1e8c391823c929f19d4a6c494d8f0e1e04338866d128a1c324a5c6d726ad2526052894782ea36ea4a2c6c30d6a16ca4a1c2791d5500de2e48037099a40a2454c5c509a611ac39b87b91151)) (q (ReplayFast.packedGroup 6 0x355c06089c500f236ac3e2881d1ffa36cc7fb834a9ffb13143628c9524392bde448817d25ee031c0e5947e949b072c1f688f0912305f497b8c3f200a3ff2335cb07149a2b54335889115ed07167bd81c49f7f031c15741c5838a05f497b85b4838b05f497b8f91045225e43128423200a4004a658fbf0ffa54140e28fbb05f60142802c229187e05f485e8f29008202743d7500182fa4bdc61f8ffda33e3c561148041013a1ebc78a40519b32359470d8ddb18da01448e24fc7886e278261fc1f1209d27fe4ff8a0884c705f461f82631f8d31e62f68d28987f30fc0be8f9104c61fdc75582f7027a0c248e38c79201e1e0c1c78e55a2e6390ea3c8de498f3098c3fb817d0612471c7558c3f22e62d346ed4c3f82fa098c7e3826302fa30fc11387f71d560c3c17b8047088a406c46a813d02660514184900f1f6a032c0118067248a1e1c95b857f127a3c4ca308bee987f098c0be8c3f1d56011c222813d06123ed4065859518f2390c6ca8c6d018e09a46ae4c798cba3ca42488e5484c705f497b82631bb5095e12b8c789ff719d407482d29feb1e2411e86ea9d6f37dc6f18df9856e330a039cdf91a363adc6e6402d805a01ca7b2c5db1ebd18f63128f411ec9187e2e6861e8c7318e431e8efc9f8f3f1c3874fe9a63a2e627f1c1f505a53f261c2819c9f8f0c3c3fb4fb9a3523d3c94849158c9e1e3c48a4e5d905a38ae44c8c4489ef011c065426398da098c6b2425784ae13da6c4c5d909ce0ff26c0c6051c2d14267818ed10a12142c2fb9324988b193c33e44f789ee311232bcf410b96195c31085eb19312c3e9818b0e8a5714ac2794ce3821604347154a9d99c639724d5cb8b0c0e2e22400c9ab083d168e2d18a9c84d709ac303880111661722688cd811a2213446c449e38b96183c4f147bfa8221efa580cb0115a224e457d49ab9f1608f228cc1870a3107260f989aa837f07240df81f89397065429a41c59d26172c4e587590cad06ee0e281bb03f13ecea08915899d700d48184b699c320ab46de4a6994d22da237bc2030ded339e364831a865f339c19784d719d53aee3d394d495af3aec56b4fad8ba6545c3a486569f4f37c468e84d51c293e8e27a84f9257e147c9304ed99db24f8c578860515e53b062bd868e927b3b04661893d1be53e86157837d1bdd3b565188bed172235165f1879d08f91c2e3d0870a9a6734cc6a28ed49f2f1d7c16c4f83807e5392383c70719320fb2090c115024124eea30893a896f12dc27a4f7b9d26487a76bcf410ca93aee3058ed7177d2b5e76b8ad69a8b34cc6a284d51d753d967b286549ee710e44f04f658d7e1e844c24f5da95a18027a2c7a70935344e7db8e128547344c6fa8e251a420a8c6e84d97a0b63eb43b74d1384be36446cb8d13054636827a1d30b27913d062cf85970c413cee4a28d629e6f0c6ca8983169e5f33346908e251ba237d40d187390f693c963c2806319c13c8e6f28f1d856e332278bc90b055d25e62d08978958b131c754439b958a2b441cd8b009e27386c6f884d31c293c3e2e584431df13bfe2e58ef98c42167c90f425b84b637d2777c7c705a13b966af83ef1bc53b6656e8bcb0c0e2f2276bc6090c0a2b6276ace8309ae39ea5fcca9317322fe49a78c009d9f2a4c3038a9484b7365c12d8d609d7b26646ad4e9997de2bbc3038bec81bb016c8ee80dd1e21380e75e921e8bf313e427a8561098515c62fc85708563359466482b11bc932de2628cb68a2f380c28b8df0935707bc0e9490f8dfa26aa29fc3a3121d147629f851c91df151c47748dd8dfa2372700c1cb2601233e1f688ce935b0d8c7004999806a26624aec55512b923ce1f688f28547136415147a98f2a1ea227ec4fd08f5236e74c88da8f6b13649cc45bb8b4e16ea393c6fd0f690b8e39382e2889f19b422740e181c226b24d7c15b135d090e0ac8242887710ec91a4679887e361a032c0650cf11bf637e847a8bcb07f42f24ecb8f2a41821b0c3a306c112f608f84bc9d87082499b4ebd8c5e41c23f9d3a30fe53ad65cd8b9d0d4a2e42605ce9b18162a72159c2b31bc9259e4b38b3f06862ea24a4c0a112913a964d98dba9d3f13d427c85690985257e004895e96872f0c1a18b429d3b2ef45cb8559174939fe5ce855714e139c67cf87911785398e1f687f11875370e6e18227066533ae2658ceb1ce1237e29a88df137921969d188649caf302c555855915392aee57f8abb15a1394673181f894b329ec1a18a589487290c5be4d959b2a097c6f44c0b8ab6157c60542e385c60e321e2c7930789366e7288e5708c239222a7c54f173931be6378d9b04b2359a673ce7f19ce40041974e9b8b02463474d44f189e246643474e219c4213e274dd4950a9e154454b4e978aa6155453e48e38f22238c2c44e958aa615345d54e0181124ef47004e8f8dba19ba082c10501fa07e210ecd5f043a3652746c2111dd53a2e18b83b105cd115e05384569d1302f405f80229d0f065c771472986ce1ca273ec13d26ed1dae3c2876a9cdf1e641e14e6b828204cc0114e3f83261fea627c8a71c7d095e1318257189d39a611e8d289ccf2d9c1ce8a729ccb2bac5728557148933960ca852e99bf46ac5244387870e43ca66ec3970746299a65bc4bf1c2500de66e8ce519be00dc65b4e63832a211a494c7471251398616d937897eb) (ReplayFast.packedGroup 6 0x19dea8b86770f11205640a849895e30bb42dd4ac5a822433a05cc77f01712a9e5ae8b610dae305a526d28f149917ae0e181788a4317ac75f4503a93614842818aa6953f2e8c58e8b6726c62e7a4e4d21923ee337220ac49b082a122424089c89533291c5678b5f15e12a2e842849e8e3f1c7c3b441b594ae29cc54f8a8b153206d454d4aa78d263ef22accac51ce515062ac855b0a822a9a562cac509a636d2562cac51cf12bee66f8afa8b4714e42d18bf49c7709641338dad9d5a3e346d64e398c0e19f22a7cbf50a82156c552454d8a9a153a6a8c3ed05c60e2c3e38fe29817302ca4a411f823e3542425c84b08ed38b605a80f0908f18cc4234dc3893636cc3b74db5899239b26d9c633090a3942404cb2914622d445f78bed10122bba4fecaa1153e297c52b89fd10122922231c46308de3a821c6c2db1cc21e0c1c641c1818e051c0e089d299bb1c9429a4abb8ca62baa4e1c9c317b5290652c8a4092cf259c55d4a6199ba51c45384a5994b20d1419f8a609b27296c1a08a849b0b36145de83a914ed36161d283a315552e9674d952f17f92d565d28b550682302228ec71b0a39355e10a91ea99fb1c7c3b346ab923207e435580e300452d165a28b7d06822f2a629caed28f233025efc6e321552d261de82f30e590b4e62982d295ef4fc485c4aed97be39d20cec41f1a5200440ce4ae381a614fa526c48503f1290e5a48a1a882302646c2418d831a1042502ce392519278e2a988e292e7028c0fc492195a23ce457d48718ec6424a360ce8b06351abe5248ad115f6364c79c40c3a7e2030a25dc693097519ae34594a8899b396472484cd1ca518f6189920d063513f63578e1889ef2e1c1a28bda884f173c20142638eba196a0e7c0471f69071676f946081931c3c76f817c80a3098c0e281cf0baa0324387805104af1b141fe405184c601443d380c90e221c3c0e281cf0baa3aac24a866b08f6222431a8ef105b1073e0e2805104c61e9c064870f0e22174c0e7825722e6109c27b817c884f1fdc49088890c6a0b6478d948a84af014413181c501921c3c3d3865b210a1d7483780c6839f174c33581cf0cb6191c7cb40c9838a014406485cb09fa18f2064c05104c6071424a847b0cd605f4a4592f701923c6c16c41c584c60714213870f04ae474c67e425784c601443d384270e221b7436d8f9b0e1e3aec0e28f9102fa30fc10a948b02fe4a74694830f02b233e412b830d1bdd109e0e2826300a205f4a4584270b9e183e27483fc884f30fc7c88051042a26dc0bf81590f8207149628c7902fa4bdc131948b19f2467c12bc257039a1f546ab82cb084e2ac45218acd15ce29143348870838b014413187a7038a1c3c38886db02fa40742478e5f1dbe11120e7ceab29e61114003848f2a1507161318051092a11ec307817d2916407424794fb087a4bdc927825712e6073c97882af1de6189c3608a4715da28140e28ace938b271405d80b713f9271654580b3146120760c2859084c7207413180511e363f5c32d481d84c605f4184919f00a208540bf8159187e098c0be83090faa16d232bca030166291214dc3ab053514b6573864f15d50a9657590b115c5098e0be852d04c605047da82b084c7098c2968c3f1f22014410a89b703f205f47c483ed12e636e475582a51c5914b661f8f9100a208544db8f8907da195c131881d138a3f649399173156e14b46ea49c584c620741f68657187e3e440288215136e3e244b98db51d5638b240ecf9100a2085461f81f902fa0fb415289730cd7125432d9085018d0a96247866a84c705f41f692f71ef625ca0c2c7a30cb5014602881850e1e1afc4e24185854a20744e2937d030a014461f82630ec61d7c85e913913c50a9640e8185187e42f48028de51fb236f41528d64903b06144e2881d0ebe1d8c9be805104c605f493589e3a8c23c4c57f481d82fa04f49be89e3030a0144131817d15ee056c40e830f0ba60bec5268dc295ef4df44f1805104c620744e2937d13c60614131817d1f221d243ae82fb071e376c70a8de50ee629042a883a31ccd293631a8891818e0b62049c0931121278e1098327138b196c0c2c17d027a01440be81850e1e0c340c2805102fa1c3c18783ed12e751fc32b8dee830b05f40c2830912e611ec0be8185061216d432b919e92e740142da48919fea11120c2c05104c605f47c88891238e36dca3f80ad061e0bdc0a2946107162c2457f8ad9149e2b242a88185226122461f6805104c605f48028657238e37bc1878145103b51845848a0915fe2b64527855107463f723e2ce5f08891b96024885e8cd73aac02380cb088a165472f4657987e05f478a809d042238ea318c5070919071606a853e818305748aa86e504a1014606085cb00a207142488ef8838b07140608051187e05f4318847b01924bdc16c830d1ac6195c4f184371a6d18c62e58c3f02fa01049919395243e123421b8f408193172c31a91cd11121e843868fad25761ac2028c0c10b9607140be92f709364dd432e87c10cb23d04317863108463bf402840c182fa4bdc44882af0182071461f817d1f22010433584911e5208447a1815d149a31e46c280c88cd705f41a5c13d018d0306448817d25ee0abc0e2924f112205f497b85fd187e098c57b93750cba3ca4788815d149a3b844b9866b092e03b421186ed254e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e543758c988353196c555830706022aa412d8365069e1adc3ae87490ea61b242e9847b0352167c31a862f0c662c0424d88911f9e076c34c8809245a54ac209850a960341a444841a9835216cc7e1828295572aa412d836501c20bfc12a8423059227ca554c25b06ca0c1417e80e08a9b3a7474a8b910a9a3a72352c6a5285929de5d48bab143e2e8c66c8a72878b0e941e24a75984223bc60c4a07874a43c24f9cdf1224a35924f2c9e51be526ce4d98d611a363c046e649b3a24a26cc6b649e5a24a359a12dc36704b520264f286eb13e5096e32d825b0ea6281c6c78808940f196c12d875f1336174c53b864705b1202632d825b1ce61d4c3a483510d6e3b5212dcf7b15523134043808102da05d432d8aa51ede0d4453a8f131fae0cf4321921101c2370c53b9315077620245038da5163e11b412d4aa995520bfc0704aa99f2a196c55284b314ea0b247b783511fae0cf407086af05fa33d2552c76301c12a6627a856715e204842614a7782ea3ac253ad3532046196a4d9d1251d7a343a4aec95d1a5d264e4c98bde8b7705142dd83d28e8b2aa43a28c029343020448f495da6de1012426c281088609fa39fc78d0e7d14f67e8926b062112de4ae853d15222aac2a38aa482e312dc2bf40c382e201040b5813d01851d165548aaf0aaa308223bc4770e8a213446249938d2a37024c8ce591ca61344695439b95de0e6c580453b94ee14ec53a49658c361c3a2f1c6850bc525764ae8bfc91bf1e8ca1747fd8dfa3bba3e2c7931ef11ede0088cb48e4b1c9446f411d823a500a34ac22b0d291dce2e689908e3f36546ea45178f6e1dca20ad27721521eb48c943878cc6199444241cf8dc23f320d4c5cb0c2616ca09cc2411341038620a921112b6196c23d81390f460aa410a80e10baa3aac21f871f203e191c7ca8eeb1e8e3a5a070c65b02721e8c24783e524a2421406382151fae0aa481d84151ef648444ad847b0352050409981cf2936145c0b980810872518418980232a82376416d80e1032e1bac7a383870c8d145e32d83e5082a073c2479251210a031c81d8f7b0c860144222833d05da0d447688c410f8a26cc330851715311f1632d84879e520b620d4c2c91202259c698806b12c904e624d81a9087e10cc4ac82df027242b469b41a98936196c20a8f7b2422256c24385d7039e3ed46268fd9272a191c003800902fa111463d8f95059e398c1a884130dd606a2243c49b082a256c23d87c5028204cc482848702e605a4040816f0626370c0118db31e123dcc0cb8d712885121e0a2813d0cb640ec20a8f7b2422256c3218051088a0cf41a8848708263b447de86eb136631046838a068f8b126c32d841512b611ec164831b06320d443e2816d010e02040ba8dc30ffa20244c9851725b620da4c9c47b1b651ff627a812123f224144c980228f8b0d4424d865b082a3dec908895b088a3e542438f63082626cc3758ebf0966031c0d444158cb648444ad847b06c64f14047817d24d61f141b1808f02fa04f406393c524d604cc0a08c3f1f221ff42eb9469272a191c3198fc708291f1604787a31fae47b43a687c48ffb0d8c0478c3f12b611ec79a87fd1e7a3f1a79ac3632851051e8428147026e126c4828fc682730124935895905be04e43198b5c9e5318d49d990f29df32764a568d969de3159c2614837a45a031c88b82e6870f0e1c41b47c58f8a4b143fe91928e3f175481e871e9a633e5422291cb1a61370e23d84391b853b56222849b090e104c7fa43e58f46158c1f24973aa1a242a423c84712e6533a758c16d010e274a756c35923d530762fd87c7059d2efe60e880b177d3a8e0438c098102008a5bdcb7b15422ea460483e317dd09767a382e6847f097411f4d079d7e156266dccdb0721297e52f8aa1068229ca41bd3f90f11105623d841508891b8e0ad86e3106d1086222848f0841140e17380e104a5137e26f85028f8b085424787c502fd33ee1a28343141d32ce6598d0709a233ea5fed3f717f93a5e005804928812ede9e78a7094fb2edc74b8a7c9d43347470d84d71c2927864f0849e96c33b443b78b60976f15242af8bb69d2f151c53a4e8b842a472a5fbc54517ed389669f8eb109a23a8a5aec47b08662d7424d49e18866278265ec66925b91c9e39382cb03ea32f2706d40709190dd68a5837499bb065466e43759c1a0dd26d0c05d08723dda60dcdf51a4238948128dd095f710e424f4ad197a6181c5ea49658a2e3b521e5c3cb0f590f7e1ef8afa88374bf40bc813302822fd2072d32701ca03a420d42e58e4e0b944b24a499ada368412c8c74940f2acc57e8a49140e2b4433481fd0b852ff65fe8549183539fe69d8ad0936726cc1684d8f8e92363a4fec0fb231506a61648ebf1ede06a44fe4e799062191267accf5188125962fd82ca8b0725942c14e759c823a7a739c75d1fad39b652780b51411399e3bf8f988d2708543d190f48a071a4c28149b3936642b272fc56f09f139468a59501093138367798f3493b3416c300876e8b473834263ce0b098e37c22a7c9d900cd14e629c854f0b4536d674b8e7e9977068c65d49bd9f7a48f42d089bc81d73b2419580ea98cf30e46338c61133231d266fc1f503e2074a63dc4890889305e2fd82ce97eb1fd485e4b67a5c217225b0c067049631ec02f848c96bb1234482c0e31209) (ReplayFast.packedGroup 6 0x8444db83810ce5092e1258ecd290a0d5e44f87b283c70cec0418121023e0f541e9821102b60d5c4db81e302f50f4e1ea81dd02420f5419d810501060224045811f042203f477184a90f5e4bd43be81571e12085c03c8ec10e8a14d4299885309ba0a6c12e83d287ab0cec09083d502b604121eac07907aa3c6c32d875f1edd0f5619d808b0112020c090811f00f2084407e86cb0d8a358c3878e4107aa25ec0828f091dc61ebc27a843b09864f2c24b46cb8676048408f80790d730224045862501fa020c10881051dc614bca7a8d290c4e165476c80cb1af514be3128e048677047c62541e3826a1fd2090c1f3023e08448ef411f8eca05b40828765024208940b98079060a13d425b811f03c601e404180890116502c7da82eb06ce0c140b986271db20cea0f1c2fd02430d7c09081e304224a7c32d8dee83c708443b2929f01160224041807d02da05cc19e807928160c0427c84f50ac212844258c4f020904861a8876502da04140f183ed0eca048436586b902da08440fa84b701ba1ff49f582d882430fb4041816d02e601e4108831909ea2bc409082e70a5e1fd425b8ee283c70d443b2817300f2078c2bdc8710cb5078e3b2816d02e601e418084f909ea1d6c2bd81e307791d6e0b98079060213e4044816d0422018c1d8875b0ea22344a8093eb055d115e29384568f7308945fa4765828a311a3a3cc9315b9005600a841e88e30a0c1138bf487eb17143dc425984b20fd47198ac710162b5a236c46d19da34342358d0888db11c4740846d1d7111c6238846f1cf51d1624b84511d811cb63648319153213e2375d07509e11b3e6708f250eb6159c4c445338a6613c234cc7830efa3eb226dc7af0c9101e626d810100f108ae38782271d9a24ea03cc4db011647941158079028a0c5c8fa85991b0e0844480817b02ae3e8417346498fce05ea26dc4db008a19242ee80cb278a3bea324c22b00a2136c1158ee10511136e108822b0c9112e61d283a3155d09761be8ca526b508ae115825d011605b48fa859d0ff20412115c25d027e084425c80bf017a136c115891e89b7097425c80bd017e04fc03c8211239605e448f815711e608a42d781d109e6130c396859d1df6006c11285ab044e3b84248828318823d3449b891b0d32423c49f44b984ba04fc623425d828a0972152c0a51f91096612a825910160a921facd0307ea2c2456a8b071cde12d630293b487eb1d9497c83f485c70b8c2d943f595a62b6456b8fa4854b2b5c4d54259854a09645df42a58c16181c5ec425d86c6136c15284b500f23aac10883ed008a247c04e817902ae42b47ca89b706320fd42ea825c87eb3aaca3f425d8cb6256c323825c854b0bf41b18211096a05e41fa940b054a136c62094fb0b2a3bea152c3f528160d7c1b18211096a05e47ca91cb215a12e426d8f2525820e540ac82111df6165420f848d092e4a7c5b693c30549136e25a8c46897308441148c47008a027448f43f585fa0d7c1b384b507ea08448568f95136e472c25c84950b6a1bac20a44b987ee08440bc8229123e027497e44b58116479425a808b1b0e020c0b68211289637ba25ac2fd0112022c25a84db00fa05b410884b91f3255043bf8783198a4a6c8fa8d870b2e1b3c38acdaf055d12e61a88367011612d425c875b00c61d448fa85950b32464a25cc4b906be05b438a83bc854b2b7c5738a45054a2b7238ac4b7020912e62ce8714896b022c041816d00f20844279835109720fb43a384b50fea1fec3a28e8723f11d1e03c84f3011614bc3a2d1e5063112e6045940b06be01e427984a1011205b419e82fd097212c425a88ed0e8a0ec44838747126e23d4497891b29fe24ca483c0830fea1fec1088ee327e2029433c82ae8e8b0224425874491db022c24991d11e3247d2425c74711ea247449788ed127d1d1604187f500fa08446278ee2897301e4279816d0971086610c8e1681bb022406e42199b3235946e782191a3903768ee8fc501ba26c42cf8d9c8973022c10891f501fa16642ce9199101e130a0f1c1e3097114be1158f6d0973084425c8fff0ff501e62ec84ed00f21c540be44b7832e38fa20ad3a72432105212cc60917b501e603c84ed0bb23bec8fa8c4680f3139c276808b1f2a096427384ed0422022c0bc8f9507ee138403c852f06020fb448f809f25f901e627384950d9201e425b830106be196c60f8d851cb5161e0ff890684b30c04a49412b909621e203cc12b0b0213b40458f9505de108c27384e10bb2131436486c506020d8c18295390e8a03b46518d831c7601e2095c4ed01160fdc21184e709c21764364835f0f2e1bb42c090ad04223e544db91cb067a1a7c0958aa7239222d443f83012a722fe412c85530aaa2ab212cd00d0b0e080453c412b8b0208447ca817905de0564262830106c60c14a9c83ed123e04ac25b89c919ca027c6f7412b8dda03b46518d8300f209643038dac80f334fc6518d8319c604ac03c453b8b02258c2aa853a960337dc7138dd31332348a3d9cdf7224a35aa19dce231e5e37a2075c47b0f6603ac19d4acb98c230e48128c7495570e5c1d28aca86ab0d546db45bd8b323a7a234cc55055a319212dcc91191a11a461541a984b6023c0d44221844235842de8df487df35941f78df095531d745524891818e071c4e948098482452a375d21112b6)) (q (ReplayFast.packedGroup 6 0xf4c125802501da0e0446d81dd137d03b61e9840305363d9a031c04904223e447a980ed00c610dc63c406381f60844024817f00a24ef40be865d004a30fc41180410faa03b4090815b1ea63e440da81df0716335c50082970f0a018c90f81651a5a078a0efc1b5009201440be82110cba009407681211ea63e4413782f7061253ac0ef816502e106d607d804900a24ef40be82110cba0094411809f02fe0104076812102b63d4c7c884950c32184c0da838b1402018c2bf8cb9137a34020dac04900a203b430d86130c32124424a80fb277a05f4108865d004a30fc411809f02fe1f54090815b1ea63e4413782f706120c3c4bb8d4929d608fc321865b12b6312422e8e090e4a3afc29c8559036a077c53083a3153d08fe0ef84fd14c1077e7278c851c5238bc724823f1b51048621e8426820f277439187a30ecd03b60248051042205fc0ad8f531f2205f461f865d004a050407d87d5277a0a1c144885f05ee0c24187809f29d603b42b8920281db1c3c02882891fa211140768493020e05c45478b8b17962a145ee8587179d041e222812081f7312c024c02503be46540ef821101f60a9c0b580492896041a153c0fb03be00947e8821102f2009485e946d227201146a787ae81f700940ef90ad01f652942ce841a83bf077c045940b06c6077c08080fd02da04141c28173011601f4012821106ce0d44a428ed125520a9c1f684b727d6107c6268354854f0bf41808d3d05920f4c6b48ccd054e36fa1c2c35f02e6022c012838506ce11ac254c3ed096e107a235c30105d211a660d82c907a5107e6f78c9b05b10e16045822505fa12dc72141df83be502c1c24419a3a212f4aa0423d847a107a1c2c35f08d203ec0ef836308d6106424991731b460e1220cc36303be11a407d846b067a00948b98da3083111ae012821106063d947af91cb1f2a0d9c17585950b3211746948e1315860f4c60d446986be0d8c10892fd02f2048c96c929b03be45cc1c287430835106620c8c5083bf0d8c23483671d2625e4a638351092212542118025042211ac20d80fb23063d343e081df02d6239c0fc41dfa3963e5422e81df0aee14e42d18c6f13c9106e108841a88d708447b092f7188511a6248849506c60d441af833d004a08442348cf50d5e11ac17f816b028204cc1f6944b17e911ae69882c924220c04159446984220c0c0bc8d3125fa16547af401fa8160bfc18091cb123e45cc00f425ba68a096a20acc3d0b91100e31283d587a6259c6ee422f8b4a16743104189831208ba1e9cae10e122b421e5c0250422203c997438b9afe0a221c2ca4515be2b9c5668abd0b0e2b721abcbab16b60d0460842e396a22fbc1a08b9084b32e045a3834117a9089e5f08b8d06822d3a03ac0751af106ee2ec8402823f0fb466d40ff95d62b945228e650f220ea42f340f996422dbc5e9908f17ad01e6a088385219d009608f8101023e01f41088025027e020c46780f91346022403c817b02ae03fc18585bd019503fe01280f92a0e047c1088025027e03e44d1893100fa020c4678f1b02f6056c0ab81f300f21ae436285bb1d3d039607289d881f3047c0b68025044e03e40dd83ed01fd089e012811f02da03f403e8211027e020c4678079296e06fc27c411f8422009409f8765017e02f448f917702ae01e48e588f302fa16bc1808e9e804b047c0808024843b020c03e821114da089c044831d04223ecc76684eb0ff500960a28e8d023e0404012414388d231ca094c5c102523a0c2df8e80825316dc2dc8e8482432c2c14340939dda0b8a012d37d067a00941f6811f00f208441b1812900860c147b480cb06060bac48f836706be3dbc27a859923963e540088019013a1a5c26185f90716159c3d6917301260482094c11f0422050c1af8211239601e41b18129023e460c46a8423004a1314396821d1a76279a10ecd5f1bc608748924129823e084412c815d0252472a12cc14506c6009403c84c506ce502c1af872d0cb609647688c9303c7277444f8dea82e351e47dd89dc82cb2b0c8f49172828705ac094c143289503b624b89fd050e3be49fa4025828a0092039ce111ad637dc0948d22804b0094080811e804b05f40a280790af60092016c46b1ae900960a2811f004a03e40fb8164804b047c108802502da020ca254025828a047c012809d0136006403c821123960d7c1808f6f1c421b3c27a4025823e488408f8079098a084407691cb06c60bf40bc8f9502ae05641b3835f05d20c047b784f51c421b3c114891f004a3e8c0f183bd06e20d5c47d8c9500e60964211849515960fc40b8883d01261f2421b8dab00590966312825886af16341e54259988245cc1ab41e38762367c2778ef10dd5048631282591835047e108811f02420fb40f181f701b2036c32441e3823e0844a8f811f04220f5408f8121238e0f4c19d90bd0112020c7da8121023e1ca40f192ec87a7047c10883d307ab056c8ef43d3a17a022c0448083023e048403c821107a6266c06581450e5213d42ca817b2742471c29743d3824237ba19dc2a90cb5092e6908df5199a388c70789751bd1078e2e986c9082904860f182a90cb60cec07e8121042226dc08f81e3067633e4154808b0112020c03e8079098a0ef40a2817b134a055c24992af07020f4c125862512f61b142fc43d38616032c2cc85f88703) (ReplayFast.packedGroup 6 0x7767db8fbd023605ea0dfc2290f5e0a8414f85fb22f506d651680b3150900de01b8161035b10f40d44161806e3bfc01b836513a904be0058013012100de09780370cf206a424f412f806e19e40d4812f06c62582097c0370cf206a41a8865b242212643d1827106c60854626859122963c6c69a82d8812702d46784037806e48b4097816103520b7c474804516b900de0978037060a0bbc1808093069e05840d482830866174c24d865b24223be4364895c812700dc2e9830505de0c0432d86c90ea61d240b081a905be10143c480070126121a0b0c49f025f00dc08fce730cb500de01b80c7023e06a421982df11d2277c04c848d2696126a08fc12f006d018e53e8bb6806f0d8c031811f215a0d4401b81a90baa256c90888dd049900de1b18367023e05848b980371e3613e4235403782c20d7c01b849e80c7047c856836700c606a416f89590cb603843198aa50eb23f4c4f0406386be3e540b09173059206b417e82eb1876018a0d6d173188227ca0b0d0a30676127a0a4caed1991024e3c1832d05a218340fa838e806f196c842921108f600dc2eb82eb0c8e024c72a40378cb60f9408f934d210a1cc418c869b1c2645cc5408aed1b1600da08fc11f018e052489c81a9025f031c090d34b093d047e18182ff0561022e7f48653011501ce0398c6a820b227c70c41038ef24baa07ec547180e2a6a07dd4c30801036e5c083a31501036690c91cd023d02fe25c8bc3075229ea05ecc0f263d022e3288bc081130064170926c81071b545b3407d9846300c3278bfe80e737ec2148e0e803f13e44f581611ce90056024813d00fa01cc024801f017a02fc00a817d139e0224117407d80e6502c00a4073803e0124045807300fa0fb40e5817c80fb01cc0458049003e02fc10888f11bbd01ce0458049003e02f405f821106c601cc1f6813d123d01ce024801f002a02f405f82110396247c1b394c6804b1fc40bd401f803e00540248211004a08bc4bd8f410c4a04bc04180fd0ff204147848c9f136e05b461d836d00e645f41dd85cd128a1bfc38193c90ffa1e2414e8f8b0a4a214a012c015003e022c0288e0300924aac06c80db215a10243f8401f8112005402492ab01b2036c00f87f10b56487c204401f81124bf4108923f002b00540808049027a005407e801f0112020c03e80490422233c07d83bb124a1fe44868ee31e3600944cd919e804b084407680fd0092022403e8083119e0eec49287f9136e022c012870f0242022c0448083004a0bc406585950896521423440fb804a465200fc01502da05cc0458089010601f402480250422040407e8105119e45ec0df81910ff223642ce8feb003e0ecc1978928803f01240128f7f210a168c2a14015825e012405f801f0422040c05e813d0029007e0d68025020604bc8718049017a02fc108813d135a53cc00f8025020604bc8718049017a02fc07d87f7261e08d20d6c025020604bc8718049017a02fc108801f0359005648f91cb0b4a005200fc13d003e0fb448f41ad804a040c09790e3009202f405f80fb027a440411a88f312520744682412f809204f4623411d8f021e143b34103809204f42488049004a08440bc8c47017e23c42d2859d080a34c207fc95b2422294207dc049277a0a244038047026203fc07d81591d1103fe02481310276040c07dc7b908e103b60ab951081bb449c0d64067996e0c5a031c1711bc9012603180830112022c08080fd00ce463c4bd8f690092173437f8703051e4f243fe87891f5a0abc1c18dee8093018c044806701fa463c045822f020201246b1807312fe0db408e82ce80e7022404589c704221974041822f14da3da44bd80191e82500c0398f09096e029c052863d0f6e109444485cb055d01ce18b86c105ce19547d0406780c603f408080890092009410880731b4203740ae8ee301da03ec115870f28c2019c4078cf9042e3f7c2bc8e1481f708440ae80ff1dc5019e108817b02260224041865d04561c3ca308a6d101e12dc0528c1700ce3b345828ad9161a2b240978ab481db012410880dd02ba05ec03180fd1dc6022408080830cba0894626830901f629b206ec063011201cc080808b0106112c2ca92110196467a039c06301fa02240248025042201cc0ae8ee30832447caa0817b0efe1b8409192f526820f2c3a1940480e7018c0458083004a0ffc03180fd0202022c0248025042203b4039815b043a26dc7ff80a528de521406e94b705b10376387946117aa0abc16c8f1b0ab101ce0248063020203f4076821100e605a478480dd01ff52dc25440dd80c603f40398f09030605a40918049020203b40458089004a08ac387880f096e0374766852f19f2085c1ef85791bfe03fa039c04900c6040407e80ed01160224041865d004a08440bd81f302ae048486e81b5262e3e6c8d9952d0d7e1ad403983ed062229b43df82e723ba0e4410682990b6501ce108817b03e6022c044808305ea0ef41c0839323ba499c76694850a5a01ca0dac0250092018c044808b020203f4076821102f6055c090852f042e48548cf41218e1e0c5c18d8cb707aa077412e82d681db022c04480830cba00941088225133631340658a6d0b2a166400c845d024205ec480932501d904861088089010619741128a6d189a3c2418480fb814a36da076c70f004a08440bd8e1303e6))) (q (q (ReplayFast.packedGroup 6 0x20341ce92cc86ab16fc2e28e4c84ef389426b84cb1d5106fe0ff9230825b068c017810b0d0e0dcc757812c8027005413b8eab23c200f4009810988464644a42401382ea05b400a85bd060a478413b8eab025200f42d182fd0606089416489d306aa3adc00989491fca02040848022802700f413b809100ba004c00880cb0b2e3aac8f085bd05fa0c141aa835f290a06fc7228de513ba04742bc45c1991631f44cc8c7687eb00540d4401d87ea00722dec015006d169600a80c689a716e439d84d30b4916ee13c8f608b5f005466945ab8c7e3d7494645a58d5a409c45c45a3860634722cecc7d055a3162195c32b1a4d161e949864f0f1e3e022bfc90b27d6298c9e881150f110f9e3ca83e68af7186c40882fb132d15e64668090836f16845a98250820304040db456b8ae615ac34d404982ba4fc402443df87da0f7a20dc1f5083515c639986e2854f151415345358c3614d22b3c0151e2913563d184d4841700541054297860a0a5a08ac7870229151e07193ca8a8700243db453d8c6e4b5a0fdc791110d012602481fa8a731bf460e453586de27d226ac721283110d60f3943281df02b407743efa74a2d8a166c78d0daa1dea14fcfb1053d05263ca878f17c1051e0448646808f14d430d80470ebe00540a3814904aa0fba15ccc3f091905268f184352905051e3b1875f072a172c9ca86470bfa190c116826f1fa20c241668d0517da2ca45f786690f2a0ae433d828d112a2ddc4019117138a0afa023c0150a6a186c90f85ab0b964e543238f3d04aa17f432183cf01c214e4776853d028e09bc02384d50291051e1e783111dca051c53045398a6a186c00a80e10ea60f3c2e593950c8e48444ad85fd0c860be416c80c7106e445c89d8695029214d430d801501c2172c323921f09aa0be442644d58eba0954776853d09aa206c53044d59dca378c6f3830f09aa34620a4cb9117da2ca451881490406250229ace030a173bfc2218050883b143428585f5083914ce6ea8de904ca357a290c2091219140e28187970f322e1a281cbdb0f3e2e2a27ec4fd0f3a1e4c60044fd97321e3c5ce44ef898a344a276c03906c60242275ce6b06351306316851f0b4e53c426092b323310ece2e883b289bb1c0402844bd8bba498a25cc5cb27f618742909218896f0a047e19422896b3c2c34a85f282c7058c19944af88460592254c1cd0ed906ee27681ba8927091c5ef41a78216069c26a83f3806a04b47c783f2890f005424c443782fa10dc42e447186ce11aa04dc209002a11ec0eb81db1f2a026c0c58039181111ae0be8439002a2044104817b03e611ac7cd9533031e11c48ee929d1b2e3d12238c46b0e1e204414b817d0872005423d820902f6021c0ab815903ee4c5c46d8471091a08ac4698f1688e311ac3878811052e3b34104801508f605ec0be80870f5e11c40ac820b02ae05742118487255a1d8413192f321ba124658784cf0f65121e00a92f12916126a238c297041205ec0f981d710ba098c04e947e88d7110c73e42df992a0b7c4d94469810e0214310418f831e11a409e83af1cfa0d9c8f0831a831f11a409e818f0412005423d870502fa45f401c92db27023564395906488d3082409e83671f364e040be917d086f00544eb420b887e082a212c0430635106e0f98d3c8813171435644038d2a0c4a1ffc19509810f7e4d48fae87af09442d0944286f7193c3ca8669073e1c641eb86ef06f50f5e38c879523b2224c45e867b0de21d021eacf4f1d950d3e1a78a108797202452a43bd83ee07044e9803921590ece137897084cf00a413385c687271b7c3854091802a02421c8cea505a10e1628f860086f33b243e0434f87da1e84308861719f9035e3bf80d684230fb444589f082932ddc1cb8b90824334144d9411583ee18c2044c015006e0e14108834f0242005406385d50bae174c2e5859d0b321654196828100b6022478d858d0cb60c4c18d874d022a00ec011850326aa0cc40a48677290902262e585d7065a0e14044816f103902261c28cf904220d3c00a81210baa175c2e985cb0b32190c27c831b062e0e541bc93550cb61b0424c808920b50e161a78383802a127a19dc90506762192108c2110cb50a9601d817a842300541a78051025e257c2e98121018e175c2ce849f0f4608544d385911e363c8418987c3054a08421a7c5d30b961c3c00a834f0cb61e8c5528fd2870307f40599054865f1314197434f869e196a1bcc70f1e26518459b8ba9181a42d4550434f8b96174c2ea8121002a1c3c55280e10e1e0ec41db8f1328c23dbc5bd432f9f6e1562090c0150baa0cbc0d4812086771e1ca93848c865f196c2e985cb0e1e421424f83bb01c10cb61448050864f00d42e28f0485cb356c2578d9085bf060464a8c6712de3d62153c1871fe50a7621c909a8537313402840478bae011c9ca860c808f175c02382f1076227dc3934047853600f415380470bae0a72153c5d705d61b9c6a8429d93723f549c987fc8537175c32382e4852f266c028428f9df647d47614283846e452a138c4b50c8909361ae832684971a1c0858c04847f03547c983790f9508d62e1882f0fa6215c98880f2845f2594028422b8c662152114cefd0cd508761eb90fc842f514c368421185b23c6c157420d8f021daa0f1c17d042a1b920efc561096221042c8878326a1) (ReplayFast.packedGroup 6 0xbc58e90e70c4a360459b402f802a28345908b370f2a006c1df8271067a0d141a0821515662c4c0ad802f07b244047568a57028204cc48289b707d209140b18069082e0b5416d82fb05e6067458b821d07ca2ce21f4c1830282006c0918a57077e005450689a9032a353459885e50a922ca21eccb37002a28345908271068a2acc1a08b1302b6006c042807f07b242141348b291672033488843d9802a283403587951a3e295a017c9a5258a00bc2f98f0b05e604f413a8d4d05f62a3a1cec5fd00b10e163c791b686eb30e46918f59161d0dce32783558cb638621a4c64f18e10cde3268b28863b3f0c9f285b30f8e1902133ce2318e6348c7088d6b04ce389a13bc2771c4a350c2648d388633458c2588d5285bb539ca5440338682296a014c13d139d000e9278b5320220b7400a9403066e00a42f7897f0066478402d815b06b61b7c23d90ef00063a9479b8d63028205bc0c4c279182d00ce00a847b0d86251423486390a7100a618c86df1cc2056c808835b063a1bb4337870f05f20bec01483db1baa37a469585331abe0d240198188866f0cdc1ad8050866f0054808857b281a127a18cc35b20220bcc0be901105ea500c1ad831912fe1c3a18cd01105ea0d6c38786df25ce3984a068015066e3d044af82a120b60c6219bd01105e61b7c0ad833705ea0d6c23590ef1e6d0c6600a8443093908d6101866701aa08d43224305827a2172181cdeb198211bc6f142eba9722ae215bc70f28c22c345798ad916222ad437b8a088207420c3028102855b07f40ff82a3802a2872149c6b70d8e16ca148c3f7009909e67d88a6c84d308244e8425b842a2402125c2151dd5088e6da8b96819700fc21f9263232a257c83285970bb2116c947852a80b336c400080cb00b2452c105c01509350166065914b002a126412a92d300b2085467c80cb007a005423d80811d4a0e441ba82cb14da3ed404e80a505263ec431394f304963c240e48a610e3d032e12a8eab0195016621f820b0c4601640a28fe081970954969825b05ee0004111824b238e1c7c01e80cb0b321c3ca30826914d60824076897c84d30954000822325a600f47da80cb0496096c17b8269192e0b24a30870f238e166400a82e105b6443c09684f909ea130c0ae889084d3518438791c70e3e217453582db1aba36e468e825f1976296212dc25525a60004111824b007a032c2cb8fb5002a04241a5816902de0a7c6db424ba5a600f418482f1021108969038e0c821309549698015054637846eb8d171b960424812422384aa266c96941a38412233a0d0c31900020c520bbc07f02ed04ae05a8555025616120b3cb91175619345d34143947628dc3268a30825b259c57f8b5919622cda094c549052100d603f8085135100be8aa91350a9e059a014c2092509007e03f80850045007695d871080271bc41349248800300744a18001025200ba000c129003a174413c8035003e168c00080290af2004c2de83e9025a13642e287de825b108c31085ed1d2104a62d18579006a16fc00f8739025a04a426c84cb0f6904b64a1801c8253007c00e85bb1bf1007600f801d0b7a042e2d78b68805f16f473b401d8b7a00742d180130af2000400f8035005e0c140948e770286068c08584d919d60fcc0968c930856118c8fe8dc882871a1c014810b1a1a33bc26c842b09a633ac1f88143034220d439a88c909ad00760178579006a1a1c00f80130b461ce415b8af5003a33a20a1c42b003900be2d18579006a050c2df8fd1098a007c39c802f1991050e2de8e18806b0c1470d401f85fa3792000c5a30af2042c00985bd05fa0bac182800123ca050c1258c8b06aa31f426c801f006a30a42d589ef1902067c23083f2806b042c237896c803f004c00091e505fa092c63e83051916168c2bc810b12da050c17e824b0026315c315800123ca31f41828c8b0b4600d42bc86871152321c2de835505d611bc2308c291902010c00f8c8320f2322c63e84d907b21a1c111819f038e06f42e088730fae216c44291e70bc213ec2078d2918fd007e021801304960bf400091e518fa050c1828c8b0b4600d42bc86871152321c1818225003e41e2125c013060a0bf42d185790002050c1258ca923ca1a1c2df87390b3a00d426c87b5055a00bc204819f184e2294021883b268641e462d424b80260c146548143000247942bc80130b461a1c2df87390496228435684d9191d092e0a1800123ca15e400985a3101a4b342d7824b0e720e743da4143800247942bc80130b7a168c17e8305195e3224648837318be050c3da88730e761f5c3ed8cab10b620e478385af04b618041c2851326e232821b9c3050b7a004c65785a30002479464884d90af21a1c17e8c8906e64b34409880d0fba228443983a90811050e0cf81a313de30da000c5bd0026329c00982fd190a108c2bc80130b7a168c17e83050606130428f86870e7200740a1800104970adc61540018e7216fc34384231fa231a4262876d184a076c15686ad005e092c54b88a1184e30cc00084650f6230bc21e84331de630d44468c2c803b00d426c801c8287004c2de82fd0b5e050a28fc013060a32a2260c0130b460c146548c9d1e1a0ab461885af18b900be01781a30495007e0e3809f0a3e18b426094f10b4e007a2bcc2eb1b9d135e40692cc89971ce434386ad1142)) (q (ReplayFast.packedGroup 6 0x20042258711075e38f418a40cba90a0412030c58d208215942b790850412005423d8317062207441d7857f0a8650ec229868b0e5e08a425b4029802a11ec003801102b2070c4e74025802a11ec0308025000e00440144025805a082400a849900c2009407d85910efa00fc23d82a500e605ec4c6815711a6427ca378d0080e7005423d813b02d209a2012c209002a11ec0fb805701c60092030c209005a05cc03081f500ae13b40ea4061805a05b40b9833d0412005424c948b22c200fc84289470316064403084811c6a211c8e885970b4e530427886cd09de01cc03b83d312c211b203bc01508f6021403f826880e72f145c88bef17da09c45184061805a05b40b982090b221e0400a84992916458401f9085091a0184042803900e613e403b865b19ed01de3128ed91a662e445f68a3106462fc2039c02d02e605b41048015093216443c0848d00c200e4a5b81da807f00b41048015226600fc03b8f2d01f612643c0816d00c201cc03f80e701961232039c209005a44cc2b78077007e005407d847b09da2432030c01508f6122402e8268805b08240308073005a01dca5a8f95051e16546944077827e432a016c073041200b409e94b51f2a31e2016d173002a018424c807309024584842865b005a17f403b8cf712ae47a40ae81c1296901de5e68b7d144a0c8c5e4402d802a018424c80730902522c842865b113e01dc7118df71c3e00b476c407786c64eba039c209002a018424c85910f02474409e817d296642b476181571f9e12342089323008a01cc1808fa280e7018409e8ec3041216443c08015093242b424694b32646011402190850cb6055c7ca91d10efa522c039853121ba12fc22e807529de52cc0ac817d033e0d8c0db8ac318820482039c5910f0212642469323008a421479f85a7245e0cbc56189d9125603e2030c56f0aca01cc0ae80610a1e55040e794b480e704f40be8367027a52cc0be833d1f2a01cc104856f0aca01dc06f8537210a00041b181310372438c85194a707f632cc68882b51d4d06e67098e3d245e0b746949313282631042678abb0e8d04c600a8bd7144e2f441018717113e0f12039c13d041215bc2b280771f2a01cc0988f9500e62b0a098cf95041231e48b940df8aca15bc8428209276e04f40be94b529663e5419e807702b6037c098807387fa41641fd85951a5201ca098d0850ade15949db813d296a05f419e94b302b6037c104807706ce3e540be81311c262ea40dc8d2918f2059c5d392191d6506e6649827300020d8c73f41319c7a1dcc6948c9281bf2e045c18b8d170a2cec0ec80df0dae218c5b188ab031e4e445c5407780ee42b4a37406182ba005423d8209296617ac098813b0372018448286ab083a1684a4d439f827a26921b4c15d1e3e3d4a07dc01508f608242b78f2d027e268c498877d0f0205f40bd803902b2055c26d88d3213e1a3c21f849901f6104219bca710ade2e5a191ce5d095908d61d58dec80d321843c4402f805e0d9c1b48b21005e005450683230f422cd411a948b210a031c29b8a571652271432883b50bfa19f444e8f49207601a458e4235966a2ccc19b823516390cde5998015141a2cd4017832322560ee41ca8a57066e3d5211ac015141a4f344418831005e54dc963823486472ce41918b33166a00bca4585370f4e0da45908015141a193c1cf8a57018e02cc1d48f49076a22742fe8c44876b1c3c3888d8904c62bd4a8d8cf2873f193c3c7802f291614dc1b48b21002a28340c78b1716520e7c38c83e1016e231c46284770fa62264078842b18890c8e59c802f002a283459a90c914ae063c58b8015141a08141918b38854b05741048269054a3d4a1b4cb35005e0054506836916661e9c10a848f16522cb406a8667076a2ce48a2929314ae2274a1a88e516610ed63338015141a03543289085134e295c5988129a2861dc40944369966a00bc00a8a0d003616041b48b391652126c32883b524e217f4221861b0c2a222c82f84dd0a6e218494543b586d22ce401787830f0e0ed41dbc4430c3613721dac02f0db61e0c3d08003076a023c4cb853506de1aec4ae8284876b2acc47c805886d32cd400a8a0d040a00bc8648a57031e2c5c191c39f0e32429c594423594ae063c58b421d9d8a1112017c02f166e087458e8235068a0d045598b13011e47b44d78b3314ae0e8c1914235843a005458e8b35005e28343468b33165208d42478b2c866f1554594432387c62ca210ed3c1043a2cca122c9c101ed087659a821d20762ce49ea8b371566181c00a8a0d066e417a10ec015141a0814109802f166e023c1b48f53165e4f3443d887910fa219c40b88a3113240ec59c8c452526432432785ff0c061ddc3318a57027a26bc88083b51faa075c589814b0a6e252c47183e124661bc4191402f805e121a0cec15d042a1204242841903f100be5908b3712a2254c00a8a0d005e2ccc3cb8205230a21ec43e88450cbe226459a8605033a0874559807120162dac9dc80f1086216fc45d883520760e1c3508b38843b2cdc5908b3306d2471c3028015141a1e5c8c2887d113231141db8b38833b2cd43028015141a1e5c8c28883106221f444c887b115e2c74a2c93b90cfa16b41ca869f0c861ce45898b3901ae3984a248b1680d30e941d18068805f00bc59a40699672421452b402f9642) (ReplayFast.packedGroup 6 0x8dc7fd81cd091a149430041cd951a101c86041cb8406035423e8f9307321dd43e58a9510a2445403d41c983da21220e3d1e100a1070e6b98e468383097c6aa417b91be1da4552849e81ef005423d815d1ea63e640bd805d12be03da0dec4c508ba384a0dcc53d0c4d068e22285d9043906463c186dd0479015e02b848c831705bc13c41478016031a09bc215136d04b621e832c81d7173495d8620818b3f0c12740b98fa24f32021c2c100361f1a020c16b02d20142005c0c500161adc1dd80b9002a082409e8043062203ac0968041086e20da096c13d04120eec8898fcf13da24ac7e093f1288600e43f9805b067103ae1dd813d00860824062800b002a1d747e78fc10072274a021c015006e002c177938706a204f410480c5077602e402180eb0eaa3f3c4f693f128fe4a3495e859f1f8a52ca075c00b05de4e1c06283bb017203ac1069113140a51fa075c0c5002a0d44021820901720eec00582ef270e06f43a5929d077a43848f8947e818b0eec05c8209027a30ec816841e8173010c14b800a8087002c021875f0eba206a02fcfc11f9e27b403b40438776206c09e804300161d8410481c919be017a021c0151302010c1b180b923c205f205cc015130208241b1804100161d543a58043257617340de922d08f602e4348883705ce16cc96d829500720e2a05cc00b0ec20c42021c363008600e485f4043802a260410480410016255c3a5875508f64b6c062809f0172176c35b831d00860a1a05cc0150512010e0478faa801704f40058573008602e47e883bb034215ac398819f1c36382c6f883271a3902e61dd831a801751dc1dd80430016005405c80eb002a2a2a075c0e10c361c2a039c3bb1035017e03b85ea80870d8c0054041a3d6056c01c88908017010400583bb0609010600a8037077601cc005c3bb002a421402f80eb001600e402280410086068418d871d006e51dc4f881bd038e15ac096837912f23a4c41b8d1524e904b600a8f7f1c2614dc845833d210a1cc4133947f252e371c24d865116c2016457e40eb877604b40d080eb0002017c00a813725b651fa09bc14712b620da096c0eb002a062a075c13d00be0eec00a8f7f03420c6c7ec94772116497c66981bd038e15ac7e8911701d62b1416794430f42349c4bc8e1328c204b2075c3bb06363f64a3b801503ee224202fc3bb002a11ec0c881f503e207dc0d180eb037202641dd81cd0fe202e402f886481d7068c0c8809903e207d41dd801508f607040e6813705da21a405c890501d507060d1819103ee07c40fa83bb002a06e644881d6834706440f881f507763dfc8428039008a010402181a10232075c2b585370ae634ec18d833d1c2624820c8c3bb0346064402084248323005423d819102b609a20d1c0150346062e01b818a83470eec00a81a1065227ac01b9476832300544ab418f80a2186c196418b839612a20b3c53f03ce0d820a1c47b1cd504fe2e6939524221a6477e922481f71b7407d413b83be1dfc3be831882631e9c49a4105802a49ea07dcf99223e08543d38523291503e602c802501bf0054065c443093d01d604380810fe2273a033cd630c5e1ac49d3403fa8de12ec2458498805b001c00889a08053080c92d4025827a0094104802d005252dc0334029805a00942388209120200a4842865b084605640ab815d007e03ec0be8d411c7a4374043825129c6124430f8ecc807f05740ac81f3004a11c4842820906c60c040b6809b23f615bc71e8f4b084100b61048901004a421432d802d06c600fc03a809b00ce15bc0ac81c91d8a16542e7825100b2032a03ac03f002a00b41b180250412240401490850cb60ebc03a81f303ee05640b680df07ee083c21e92db1e22310406540df82b207dc06f93131e2216542cf94970541037e0b6865b1a76032e5878e1880eb00fc012843f296500fe0168363004a08244808029210a196c0cf80750592032c0338e5f007d032e32d842302b205b446a837512de37dc0c08b0e80cf082400a94b30102021c4e981a2807f00540168363004a0d7c164833d0412240401490850cb6108c0cf847b072a0ba458081670286080c1e0882f0fa600fca59806b0102021c13480cd01e900fe164842302b205b446a82de805b00942388209120200a407d817d02f626946a080ed06360c5c040808703ee0ebc17383d70b3225e4a308ecd080a019c57f40298052369c01282091202000418582f101f605f42358d411fa2021c801810928c20b2457f4029804a421410480151f0e2404000817d02f635041828437200647840fb8297015a0b2c02c82b6804b4d2c0148001002a0824016802506c600fc8cf4073800237ba030c76f044900fe01c81bd20c900a610486f9090e08240168025005201cc0bd81f30aca0e7c01f8009007200f461d80e500c21804a8c81150b1a4fbc3c44061a10a196c157403f804a00a40168091041201cc0bd8157002a11ec011815b0aca15bc1cf946f007e42142c6904100c20394065885d086e037c0c791790f0a10448f4844b1c7a384ca30802f175230446068a3917de303c1d28cbc81bf0b9c40085a10b321a442cd861d1c26521407c40cb83a20ebc12e854328762b12030c0250b1a00a40168091041201cc0bd8157002a11ec011815b0aca15bc1cf803f210a0394030827b01be196c06540df8a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x186c1c940db8ada42147c480da830b13d47b681a0828f072c912413b9932196a096c5610275040e0818015087a173c200800d030a051c0e687a707fa184435985a703aa073c003849903ae11cc386812d290e06447ed876f04a5075e21e85cf04ae051a0eac43d0b9e100400680151029073e0c2843d23ca173c8fa827e8207061408141cd887a0e0a0e5d33f0c49051e0c2843d028d061621e940a828f47942e791f5234d04b624f849923821e9c82d86df27c9011e233804681970054065865b1fa21b2421e800129ae19e40a380e0819716f433c812c806f005408f8263022a00dc38780cb045d047e24a8037030a047c38784950cb61e8c0e541ad8016196a0c2c185092a245c22181ad00a2186c3bf8495039704547e9414780a20cb41848d40822b2aa432d40ab93fe33ec055410f828a109a081d1e300a103065558ac081572824510833f142902560a3865a80d3005423d85950b3e124a02ac5f3048e12d2024d0f10eee42ca014c0690dda00a45238ecf152602ac0248a8d0da6172445a88b7116621fc418889900aa29c400a89fb279a2a44081848f1d962a2202ac0ab0c8a0302014c0ab041a29c40148a9115261a3406040298156083453880690f3200544fd8203079220ac4578049151a2a4c34e8a7f23da29740248a8d015601a43cc801513f6080c1e4882b102e451c82188af15261a7453f882d113220bc42b88670da648dc37d90c112961a1c2dc810f091e2a2408a80d520fe46a40148629012a009c02a40ab815629c481d81d7152d02ae19e806906820d1452e8a4701562a440f28a7f152600544fd8049151a01a48d78a890796181410183bf01a64ae410b8237072a0cd453040ab802a27ec1df8a9328b24f341ca8a6110ee0cd41c68f5b04820a2c7c28a54809302ac53881d500d2012454880ab104229c2024c0ab14e2012403440c1802a27ea055c0ab020601a2055c0ab0182084c1af8f5282cb086c126406980d20cf40b281cf101629c2034ca9500d2493c538406982ca00542c0849f152a05941df80691022023c30d8965061a3e447cd82fb071e072a034c1651526160454a8a47039e29c40348a8d03be076c52e86d7067e22044158827102e3d6c8218f310399076e54a8165039e29c40ad81da83bf2a5454981650b02073c5388069151a291c00a820f03be2972107ca931512199c0b289fb040a055436b833f110200c408a882b04c23dd20efc15b152a059453881db86a6072a0e7d24f152907361418a5482cb2a540728a90822b27ec549879d08fa2a22072ca9301ca29c40ed903b152d03960728a4702ca073c54481150399073e0b28a8d15261e7400a89fb0406039452384790cce12640c78a5d067e519c018847d10560984986418f86b6102c2218eba822b0cfc0e7406586de005424c808f002e204430d8965203a3b7c032844481cb2a4c00a89fb06d629c4101948b0a6e039454b864f03be0e943bb8a4a81cb045400a836b14e2059410a89a7031e039424c418f86de063a08ac36b14e20dbc00a81150932063e0478535031d08360eb8dc5152d07961a28341148e47b452e41df8c9e281a0edc7ab03b62a54081848f1512199c7e9853727ae3e1c53383950e32161a0edc36b148e1e3c32781e503be231444c81da83cb0e546f641df8c9e1e3c8b0853723aa08d453341dba352402c544848f14fd075e549864f0e620d52081ca7f0206075c0f28a90820729fc549801513f60d7c67c8a91040a040a0ebca9320762a5c3cb801513f6461443e88990c0a31120eac3bf02ca2a540248341152229743748e6103972984a2c40ab94e2072c538801513f605740248a9101560cf41a28341148e29742f986e925d2507c730823714aa2a2453080d3058d0306040808f03aa10e406041d5811e291c22180588397059454a40ab8f3200544fd8203079220bc43f8049230a2a42024c2150092057448181d5134a4b1401d81cb06820d1452e8a471e1617cc7818247104a45540a2808f0d364b3c4e080e303323ec405541cb83aa4b140358a93002a27ec0e581d715110756549801513f60cf40ea81d7891e09c453f41d5802a27ec549833d0c8a20b444c8a891d960d8c5234165802a27ec54986dd00f6101c034821502ca295408a866901a62a2424c81d508fd01a61b38a9103b6220c418801513f601ec20381d71512240c36e879d077e4b2c53081df0f421c8c034893483bf080c3e28a9683b719fc54841d784061e7406a866725223ee47a892b510b217f4418864525960cf439e8e8f152d059603d84070dba00544fd8a93042a05945448499252207561b48859067a39e20b2d48b0f4e0854a48807b0cea137c58141158f4e123c53f801513f62a4c52a8689148e0dbca458903129a045403d949109be269208ac48f14fe00544fd8a9314aa1a2452389b514ba1e744818a8d0dae055408a81d52595045610a836f01da1e9c24783bf072a29840b2806b00fe021401a8fcb004624140fc85fd0e223e6c920811482cb0854a45817d02fe53b40ac816483ab20ac417882d10ce1f4c44c8501106610a436841cd891e29fc549801513f6073452a8689148e0dbc6ed41cd802a27ec54986451056205c3d38a8d0cea03a40e68789290e29740aa8324839b07340e7d40d14b907360748675002a27ec322882b102e219ca458a8d2086) (ReplayFast.packedGroup 6 0x94180846b1bb602ac28b8ab9038e3b742a980f1157e197c4168f6b16850236104892b120200949f8809913b6027c0ae83170d060f5c279827701d60e6a026c01508f6082401680430a422404856817d123e0d8c04e8f11013605f400a847b0086082401685210602229c9508001033e3a840268ee1043101362118c67009a0482021c209005a2404012819f0846021c7ca817d03820d8c1af804312563b0c04d84b32542011418088d51a0a13e41cd8c67009b29240c082e5204a3d62021c08702fa08240bc8363038242b4004802d120202348be804d07f206140d4811b04a206dc021859f1af906a685692bd055d06169bb80c1802a0452046c08702fa0d7ca5a820906c607040168901004a074402288d5011a002c2ba81851bca34ec0604185a21e25cc1e8408d8412240404394b502fa0d8c016804511aa00540d4808d03a214dc1af833d03824ddc012819f0ad215cc0c2869f039e3ce410181d3285a29d45fd41d397e6304c4778c14839f14dc0e78bbb15aa0cdc5d78bbd17663e7c36986530e2e1cfc10f88c30bfa4cd20e7c205038e07940e78bb51736074c5e141e5840a2e4c5d68bb103a71c5c32989e2839f466c61e88c0811b021c0be835f067a08240e093771f2a240400a81cf143a283c51086d503ca0a440e98a1f072a0eec51186530119073e29b808702fa082419e81c126ee3e5401280151e7228f43cc81e522fa0a440e98a19039e28d41dd8829147e228c2d441e583a201140d482b2805b005423d802c83af274c29041cf9e660f0c1cb8a1880f301e431241c78f3e39c20e2c025018d01e6221807881cb009407241c3827a11c20bbc15902ed046e0f9832a803b1b6c00e410d823604320e0c001039d069600081c6834700549dd417183da106a034c35900d1058605981fd1fd9048664a812081ff03fc32d4149872a05c2061c015018504a616d833281d7070c07582650381049e6688cbe821b141468593a081d734946c640bb95ce14b45018a4515ba052487f8ab08093012405d903b162102ee0868a4f002a28240fe8af3161a02ec02480eb1612075c9eb8ac8821b03ac0128b0881fb199c06a812880932bcc56c80fd16220e940938a0915b203ac58480fd161a2c443268049081a0432093c0eb1612125402440fd81d62c248428a4f15b20e8c56c80eb161242140248b0d01fa282473691d7021b123c57c40fd81d61254584404995b22c343ce80eb161204348428a4f03fe05841e3882f15e6012429b80fc809305840758b09021a4214527804915d2049c57f855b07d6392c85194a70ed905860758b09021a42145a0404981d62c240b08aff00920e5456c8b0d01d62c248428a4f211a20bc579855b01fb244c07e4161821a049e07582a9161104360758b090093009402440eb961a043458880eb149e0ea47958af2821b03ac527810d0aaa2bca086c0eb149e23f481d8ad881d703ac56c800b16220e94a8a8ff681d70d7c7d48af3072a0eb41dc8ac916221c6407580fd802a2822075c205214d01265868b1115b2293c1d381ff15e6157c326804880a7150407e8aa2809700a40758bf717e1004e1d482010aae193c1a48777209900360818013001a2b6a009c00d23ca03240d191f5226616542ec9461062e0c6c00a8a33072a0b540358dbb267a2e6c1018013105e209c3e9881f1f2603d44198be503ce2cac33a88cd05a2416c4c1828b06ee2de2009d2cb1ed61e4c5fd82a91805003621f843302c2068c7e8804b098a003476f94e509c2376c7058e151c2e31b468e94091bfa33240868053034a049a006c43f02fa518421f81a31fa21314219800d09c613a46ed8e0b1c2a385c6368e1b1c3237f42db80130d0a223c35441a3819205f40e281e482c310cc21f80c902c23f440d1946103c90586219843f084613140b08edf09c6518402882551c16385c70d85e31bf9079614487f715e5058621f817c8193058421f81030191010e0218f2683c72e946054161820638c4387400d8baa077c08f8401001a002433c81e303be047c00a816083bf032c1c141db8902125c22b84550b1e163448c8cc483af19341c241cf846200f402841cd898e3852097c0011bb5003e06982030f3a4b2c10b88270bfa3d6c007828481d715742a58be880f300540e6801506ce257c03c86c301d61afc9e48971025e36ec76b81c705a25474157412f92f60054097807908f63d0435f80eb12be05bc18787c3039e3b5c15741cf87121cbc29481ce80f300541b38f4112be04bc23d898508e6358c2e585d1290e075c0b787c306ce01e438a831280f307d403c82ae83af00541b38d6308e6521c23d8f41130a17442e5812f062e0c6c867837d055d07564e08e6a839f522c24f41cd8f4e127a0e5c011000e21d4990401786ca005a0d0c5cd0c3906464588a9c80af017402b417b8cd2034c76990d7058903de0ae80f70a1d036e43387bc80ab022402a80690322036c91282810ec61d5c3ae81a10805036e3ab874d0eba358ca4340558eba01541c9826f2805015600a80550eba1d5c3b1874d02f501560c880690bae18748f2800b0ec60f3c00a83ed0eae1d740e58ebf1326015431a8633018e0734a939503007a01fc4ce8fe719ba0bdc2bb8e13138a330467880da839b0a1c198909b1dda324c62941cb8bae06863178570832300543b1875d01c2)) (q (ReplayFast.packedGroup 6 0xc41a680a8806303e404680e5005e031c4e2803101de2e42054c80b172102360548bc5092a03e4017808d02ca352c5c88bed01522f1451889c523ae0422046c171011a2e420b8c0f900522fb405e80e501522f140b88b5e81f3009407c41718cce04262478be281f303e45c880e5006103e6136802e81df0d7465f40e597da03945c88015146200bc86294eb21ce1e941ca8beb17e2412c13680f881cb03bc5f683bf01ca00a419e80a9178a00bc047809f027a082408440e58f3a080c19e80a9178a00bc96380b30a7e0e8c41781e70fca06ac0918d4081532fb403d80a917221e7400a8a3101ca2fbc30280250052059c19185371fae2fc2084cead05c503965f68015146202a45c8879d00f6522c072853702cd02a603d808da1ce00ba03dc423070500c64058bea805f2bbc04680a9006200549278a311722080c03d8beb005e1e7c11b81090ffe17f40b8818082130cfc0018b5080f7493c5c880151462063c5a8833f091e35145f6403180d602a40468aef002a493c5188b9104060424247818f17da2f8c5a88667067e519c018882b04c20e7440b8ed1208601ec5f34109811a493c5c880a917d604240c0cbf1002a28c4a4681c3005100be5f5801514620e74a018b5117da20fc68a802e821302340548367021105c6046815786ce535a054caef178a02a403880ef802a28c2054c383178a02345778015249e03945188b9103fa2fb424c86090d121e74017914b046e1ffca068f7c811b02a4046902b1721023600a8a3101de009401481fd17de2fb43ca8e9915de023422492570cd22f8c017848f22962f1411b80710ffd03be5f68beb002a28c40778b91011a1a32077d02b0153005407780a90f4a2fc209fc13d296903be5c8808d17de1e6400a8a3104060f24417887f01de2fc43d1935917d503be5f68b91011a00545188e9924ae2f8c5f7879904060f24416889915de1cc43d6879901de38e42c6848f0e6e189470e40a9a49e4f0474c8a3117da2fac102915d1c5621f2050c0a101521232095c0150389037e2258f911a51011e00a8095027e037c30982630256186c90b801508f6108c90a82930c66011a095c13f002a11ec30985cd0cb61d7c14986c90c6a3b147e882d881bf17f40ab40798886019e06f8015038a019c13e807880cf037c0b885e923c2019c00a847b042a04ac24c8275229619b4157829f27a205a479d81a1265505c606f91e100ce005423d8025042a031c0c08e511e2e0abc6f7817101da12640958085120a1234771843a83030db4a0694b082f3005406f9085018e47848cf806781be047c787801508f609f403389d50cb6172c90887072a3604fc79e827b0932015c24681f101c64c6478d84ea80cf172c2f48067272d045608a84b88257110c03c411b8dba0d9c1b480f6816f048c493409f827a11aa046caef068a2fba010c02116ad00ae29b808c804300ac00a8a1300422d549e6887d0cbe03c405b82e280570cf400a8a130056013c52f813d124d013e3ce820301664b1c1d18d1f0a7e20bc03581e70fca50e40d5402180560054509802514be0b8c963882d113220a4401882f109e1f4c1d180b323ae1e74328802120d643ac8368e2d0cfa198c067899f0e260f7423a402b802a284c5d48795009e00940158a5f005e07f406986690a2a0b8a027c01514262d541028ba90f2a027c52f80b302f2046c21182e30ca2155482f8edb0c06160c095804f1dce486c1f84179802a284c01785b105c5027e005809e82370054509802b16aa08145d4825922ba181443e8899023619f2015c09f0056009452f8215002a284c24789a705c62e7c5d1865101f900ae015811b8ca20b8a015cba904b2181400a8a13004a297c05981fd013e1cc459f86d5067a19f444b889d112a22bc3e9880301e203cc03580d5258a2e7c5d087a9013200ac8a882ba813f0d5c08d8179013e2d520bcc64f175200545098205219212ac8418a730a6e00b412c411b86ae193c5d4801514261ddc04f8b55279a21e443e88a3113219f4378854d0e7d027e1ab8ba9002a284c0128a5f013e27a412c860505c6311408d889c813f0d5c52f80151426259c19e80b3013e350408f8b5702f2157c17141798c9e048c4f481b30fc61f844028829057a0afc963828b045a29dc5a4947e813f00545098a5f13d20d5c5aa809f05c5055e131815707ea196c09f822b0ebe38746fa8e0708be0bbc000815704c60c1c70e8df51bd237446908221034d055e0818e16826f07e48cc83fe82431c3c0244053980e014a08dc55f1225042635f822e81f33a6c72b81e281df0d14303844907921de437a40eb9f2230fc09b409f8f2210d48b4409b804a2e5c5dc865100160d52016c13d0059026643587d309fe07a40f080f2811b03340778cde809b0164021d461009100b600a847b041200b402188a712020094495953501361484259804d011e023475581a50616000470082f120063414084839a811b0134047801508f608240168043114e12cc290953512562404012808d0d3e02640fb815702da057446983170d060f5c279827701f20e6a04cc01508f6010c104802d03ad023600a847b00860824016852113a60264026808f002a11ec104802d0086229c25985212a6a1ebc226808c8133026c026808f00d6005423d8043041200b429080ad072a229c25995351202) (ReplayFast.packedGroup 6 0xf68f08001007a041402494f3009901260398077000237948e3823300be021404a94d7009229ac5348d8128f10126000801508f600f403980771bca01fc119805f0392471c0248085012a48141ef939305c2007c14c85b312aa127a04ac001238e07241ed80d91e3a3862042c01500be031a024c001007a005404289dd029251e4a6b82f907be002477a8048810b12f4a42407780020414178830b00e612f48f08ddb05920c7a039c309061e4784082805902e601cca30812080e704f40b991c700fe379413d870f28c205bc00a816902860bdc7d880bf1fde29aa034c5cd234d013e5e68bcb144a2f1c3528bc4809300040d48cbe8067005404a403188f605a401d818a8057021410a807f14d9006e1a880f6801f1c644c74009802a0024015819f001e2e2c58c8b8914361e5433480d3036614545be400f8056067c007801302b6012400a80ad00120cf49ff8073068a006c0348031162a2b8c50b4031a7fe07fc1d183c7105a226416d8311062e0ec40d0828900d6347c5158a0b117e28ba015c00f0026056c0248015015a02dc004833d005600c49ff8033150627e453282db02520c4411b83b12416193c54340338062009400593a516e22dd4027403187de29ba007c01302b60054056800906e201dc018802b001e2e2c5c48a6f06f6002c5c6400f80120054009815b015a01241b88077006200ac146833d009e003c125802500d62a0c4fc820302f5003e19e803314522f64007820300d605ea027c015040e3dac417817d12021f4c03582091da627e2015cb19164e294c1a28025156200ac5914031802a0cf40188b251632013c5054031802a00c45c48a2b27fe2b8a018c0150062436450d40318cd20a3419e81ff258e085c86c88270bfa00c47ad8281046e0b0a05bc0090f06004c7308a6302b60054056833d201e02dc34c82f528fd02de00487830026398400a815b015a0124531833d0b6a1e0c85581190f0a04ea056c04900260cf40568de500ee398416d81290f0604147ea838e815b0cf4009804905e20ccc0828d57093d01dea3c800b16e9012619e80130012012417b830f06660ecc00a834b027a0cf403b8b8b1486049a03bc33d27fe5184039ca2d164e2b8c5424049867a012403981f102de0a240a380770ace467a03bc13d002a3efa039c0490012005409e8013067a2bdc03982892982051c14f82ae80e704f400a8af700d209540a081330e66007c03f81d51f6201dc056947900e609d408792251fce0bcc0c040ad964e2a145b981b1145901de39982db071a26a41bf407380fe518418681a71bc901260048015027a0cf4312801b0fee01644af805b0285006e0248a03159a195c55e8ab10f3242ea004c009067a0144004801512be004c00d82490286096c1c1403389ee2b9200dc013067a42ac3c383908013004c1208015058200cc19e8013003609040af815b25ce08543c3807300123ec409c4073a5ce1e1c120815b02523f9c0af801f04960b4c17b82a129820a12015c02b002609042c080150067452c24e402b8b02140c009833d1632516400a8a0b02b60e54019813d220201dc40d806b005500ce58c83a314a500c650183451459004e01880130066002c6c940338026005401989cd27fe059a019c03100262adc29b803300e6364a019cb45006215542ad89c305520082018c2270062004c01289c3168a0e9449c403180262d2c00a89cd00622a1486f8b448063004c00a812502ca2d12009cb89002a2734018822700be29bc0098b87171600cc327812b22b5017e00a8025093d00c600a89cd156e0cf45c480b7013604f41dd805f006214dc05689271db502de5c48015016e3f5c24f40fd8ac60ec448840b781fa02dc4e140fd83562c6400a89cd156e0cf43d182a90ac600845a28165170a0854537801508f6194406380fd16fe19d4074894f01fe0574962807f010a03b40c440ff81fe2e0c2518cfe816f00545c589cd067a00cc29b8a6f207221e443e87e10cbe058405b8eda83572e2433481ab013606d40058b85002a27341028b8b16761b540fd8226836b00544e682050cd223fc11385f1168906ae00a89cd036619a45c5879501a614545a24125868204941d183a514b6002c1134125868225a44b58799002a27341018b4d078e42dc41781e7019e034443f87e50fa603c40358ee70b26049433f89c2824b0cf4012937d14b6008409281aa8067290c0598032836707f41018a6e83531c3ca3081b48127024c52041a7810a00c44ee83df28f103261b380c8831f0d9c0c741a58032002446d418f834a063c22091ff02f9069638784e70bb252943878f8302f9063e0c7870f0376139c2ec8feb02f9063e2e7860f02fa478c3ec870e828f16f40a341858846076c64941819b363b92029c6110e1d012e029804a82f3034c47540679c6e019c63141778906121a0b8c16f007605cc00a847b138212145364165939a02d46c98a6e82c700ec0b9816302ca058c0b981790e1d0596048805b0c4a01320b1c03b0122016c00a919102e606ec17d81630d7e40ec297404d8e1e013201bc037093d045e7e3849e82130cbc2ac81171a0903e61b386bf29ae4ca4239807909b903be1b78d6e81cb05747ce40a98ee21ddc340408d818e0b244e28cc8806304f4104817712120214467402f805e03945f680f9005202345f5801317e2))) (q (q (ReplayFast.packedGroup 6 0xa0c5c7400d8006009401482ad0546123c5cc88e1171d002e00182a300d601c49628b7d067a0d9c2478b9b17322e3c76586070105000e1058383001a002c5cd80030092186c064404980162e6c1b38383001a0142001c38300162e6c0728b93172e0a8c5cc879b040a162c43d8867080e43040018b3c80172e5c151838317321e6c102858b10fa226432f887b10ce003421189871316002c203841317261b4c03d944d225a07a40a5814f02a603d447b8027005202bc2c987bb1c72181c1f393b90cc619942df86850fd9002e0248b1b0cea0e0c0068b9700ea002c121808102fa04f4014853b0aa2151c039802e810301d41b1800b97320a8c5cb83830846081456780870c0e00bc2a6800b011901d63768b9905462e5c1c18423040a01d40178081159e181c9dc808d1d6a002e19e800a81032e5c151838317321e6c102858b10fa197c43c87e1001a0d8c151817d024604f40b0802880eb012458d876f088e19d423c8b9705460e0c5cc879b040a162c43b886d10f6205c433800d00ea2e4c04380810a8e2762043c383001a2e641518b97040a2b3c303937f0119020658d842304aa090c0398d411d8e0cf459e90c1031a410a03ac15d027e55044918029094214645ca404997320a8c0588b96805b05342c9400d972e2e64006806b054600b40e4809f009201d401480c70052035c5cb402d810e02045cc806b172e0a8c0b6802d02da05d45cb8b9900d60a8c014808f019a251c8a081930a7629847aa408f8146023c0438b99172e01244a480a7128e03fc10540a7805201ac1518199032e2e5429d8b6511d605e438d80d51636146c5c78ffb0ede1284284829c81472e645cb82a3088e032c06d8049014e028c4a340db805205b40ba8b9717321e6c03580cd128e45040c98b950a3a2d92066c029172e0a8c06681f511d6035e29b8551044614ec77b802e819705b4043808100d600b609980cd11d614dc016409f801a36ec0478acf173201ac1518b97040a082c21c809f03de0824065876f091a2c6c6b882391679032e01482a308a214ec063c0b31db5027e21c820b001a36ec0e4808f159e01e45cc806b05462e5c10289b7167a08e458d86750ede06942a384471f8a2e542fb82a3040a376c8ae8ab910ee027c337886d005242645ce400d80d60a8c5cb820502de2e643cd800d0706023c0248acf1382436c8ae8b8f21f22c6c090876e801b04f40148111026a0334017855111d5002e151935910fa2264567898713162e6430383e72772198c33286a70d461fb441d800b001a00a42d2855101663b6c44d8cc2815b1e5423c80c7159e0d8c065889d015a2df4047820b00a64b145c940cb8546035443f87d310ae16247c98b9700d64b145c9907300a62df2063c7950cce0a8c3038ecb11c22654929889d00d62df45cb885700a6085494880471726101c0ae8e8b1ea6447c2ef82ff01ad014e151848f171e03540128029042a269c5ca818717320ab4029836706c60d445cd8acf167a3b2c0aa88990fd5014e2478b8f1732009401482ad0546014c0358443011e535c56788e11735014e10a89a7172a128c151848f171e03540128029030e0ab4075901d167a052c06d894a80872e6427e87950f362e6c5cb801100a61afca458b7d0ea20d9c9948042818b210c217408da9a245743bc8414811301140be407b8da644b40f4808880231afc06080c500f60aa4029800b0d7e004417f808c8023031403d86bf0f4224d403c84af000f001c008821500ed0316081815681830d9c38740538d7e014c2de80ca80a7030435f834f006e011c0988065042a535c6b180530b36025403c80df0c660ae2060c6bf0f42031c0608f41018a1afc065c0d721dd031e35f94d724e216f406b40c58b7a172c0a1400f8742003a060c047042102e609e80c680ab16f402a4089817224b2023c11f006d010e1db870e806f00dc32d86c9008e0e0c06081df006e13e410580cb0112196431993950416031402183830b7a045c9c5848c8197039c0718072818b0e0c06580370cb61b2432d80470706046401b8cc701c1011e0218037070616f44b286bd0cb5010e32d80430d9200da021c5bd0a1616f414d80370b7a0e0c387865b008616f43fb8059010205146dd8ce7036e1d643a788711f86243c0624037870600dc0658139039a3c4c7d384e50d320c3c023803b010204ec08740478b7a0144023832c827306b401981391991056e33a93f482930a0401e82868193032422240bd867a05f2056c66724d1013e00585a4808b01142d281d1027a351c2de85a503a2011409e8fa70016013a022c2fd0089013e05e8e18808b011405685bd0b6901260248ea2802b00540274031802a00c2015c049005500de00a8036822f005408b401f8092007a046c0150119045600a8114826f012409b40bb802a02ea0a3c0152679050e024898482770124122403f802a00fa03ac04900e904e600a89c4826701241344035809200d2095c049135104a600a834a824f0124735412580920cea090c01515f5046600a8aa4821f012465641058092272a070c01501c103fe024890481ef005411d40ab802a02aa06cc01512bd031e02489ce817f01244a240b780922532056c01525b5025602488d6810b01240ca407f802a464203bc04910bd01ce02487e680470124011405f802a289a024c01508f5) (ReplayFast.packedGroup 6 0x3afc3918129001600bc0108cd48017189c530800a800f121c0068003028a08540a0807700120014012800715b64b142be800f27fa426c0a482150006050403b8adb004a01640d291730175003e22880eb004a324c2a3876f02b6052402c80ba801b000c0a28215028201dc0048005004a001c96294ef022a47a40ee800d0afa151c2288785020900363128007258a47a410a814100ee03ac7c8800d0cea0474184838a801b53bc70484110142332c6db4005987e4b1410a80250f4e00143878d6323821b642438547091a15f4229809501f1002610a8003028201dc0128145258a00243d380050d7e15f424380b70a8d0026187800300d208540bf82890081000e10a81730076000c78480ed01fe121a001c173020200ec01280031fa6121ca76800d0012003c0b181450122016c03c857d0a4e015c98b867103724854026400f801a00240018fd329da05cc24381f500f200f40808025005627040cc80a520b605142be862700aa1d3425b400d82e6051a004c0031fa607d40b9803d020200ec01281450012016c0428031025615f45308de50ec60aba004c0031fa605cc2438079007a05a40808215004a0514140811303ea01e401e803b00fe03640b1857d0336149c030848d024a4c5c55c80968007044c0fa817300f20404012877f0f021e8c3d587a7090e000c88f848d138205c400f805b2156051456d800d00120bac033400d9bb602ac04980128007051401d805d010a08540b48173090e068c01a84810b1a1eac3d1877f0f1607d40c1810102460094865804b001a33dc014800314c20ab490083c6801b486493b80df026e1432004c00300120052005c4cd21962642002c0df0bda17d438840038546000c0058b93000a2b3c012821500520ab40068b7d00e2005c5b2801b001e1e9c008940d173a2cf438c81550dae009c2b0802f047e2e3c5cc84fd0c124dcc7748b1b0cc203a4667801d080e0314280401d86ce03a40c7876f0a8e113c2928a4d0f1200740ac86d9017e049c0de400f80162e4c0068003042a003c3d182a9134e00bc5ca803f2829003e00d8003001e15845ca8b9d004a0a8c01489151731006e0018005159e00345be948b1736182c00d400f805e002c5c9800d16fa2e6c3698005159e182c00b8b65000600940148b9d1d6a1e34456800e802f005c013cb95004e2e6200bc00b0006005c15480fc804f00345be82a30006009401480270022018a013c00d16fa001456786090037189470b400d801a2e7400182a3091e2e3c06a802500522e643339144801b002c5c980030552014c01740058006005c8428029054602cc0058b93055200bc0298b7d055a00345cd898713162e64302801b0f521a7c00280f30f961f4c436889d0cfa02a432182a709aa2e52002cb9900162e4c0018017055200bc0298b7d001a2e6c151898b130e421401482ad0166006c3d486050da6079c0f480050f9e1f343e988670fc2227427f867d09a213247fc40058546033c06881e7001a2e6c0018017055200bc5cc800b1726014c5be898b130e421401482ad0166006c3d486a70d461a7c34e86050da60954078806f004e2274934867d0152198c33283870c861fbc40c84d5000a0d1c5ca84a70a8a21bc0ec402781661f9404c84d10992058200dc6050da622d445987d30132226407880f3094e1294934867d00da01bc06787bb0cc6199432587ec802f000c2c08017013600a200bc65b033e0a8c2d2808b1ead00360068b7d000601942478002801b2e6400883731739002e001800b281a005c0068b7d00161ba41518b9b1ee24b9c11b8b1b01a64ae45cc4017801a002c3748003042a006a006c00b00060a8c2479155171e101c0068b9b23da2e6456783d525210036005940d0005002e001858101362e64001800d0f46005c017800b0a222e5200bc2a90005002e0148187001a0ab415180431636034c0058b3d0006151400b8b9b0f2a01cc2478b7d0c0a26ec95c8897113a22bc0f5832125c5005e00186dd0022005a006c029000600343d38027009200b200bc01716f9012636e80032756002a016c57d1fa5009e36e800b0006005c07d400d80862c6c27e800b167a000c5cd86d5001a2e540968eb5270a2df43028ff11375003659e86d509fa2e740218b1b0cd2002c12a80030e2e3ba416688cb0c0a197c013800d16f9009e15180d5130e262c15681871f2603cc3f48027015e0544016404380860a8c0248029055a01445c780d5016603ca028c04901d20142031c91517390146001800b042a3b8c02880352705014600182151dc6060c014800b054629841b189a5258a048c03583808087000c0128051005e2e643e9889d0f9a1f8400580030052010c5ca8215134e2e742ae806301d22e3c0328667173649a49c28b7c80c7000c10a89a7173a05741568ee32282066c0cc801f16ca06bc745404380a200bc0148545055a2e643e9889d0f9621b43e788af108a002c59e80030086018c0778b9b0daa01cc247819d16fa1dbc30284070de602a41e6842c80e72e640568b8e80c7000c10a851300522e742be94450b22128473340518f9a1f8400182a3025a2e540248029030e0aa45ce806328c901260128002801b123c5c7400b967a000c10a800b02362e6a005cacf00161b541a1800d159e2df4001802500520ab41518b9900864dcc470826b1636)) (q (ReplayFast.packedGroup 4 0x16d2005c019017248a2003c007000100160008009000a0222004c003056600cc0004003800600160948000800704bc05e8003008e00f2001c00100060c2c70c8da70182517c00240039bca042c000c00100160004001919f0d2600da001c009000237bc2de8037008e000c18d400980020ac48cf926705ad000600083090019000600091e100110006006800f007a12f4000830b08460bc46f894611c36373c96883091a39003e00680011aed00366648f231bca386415586e71b79002e32d919e801300040be4007808a00042de82b2800b013c03e4003800a001c00180c315b616f43134003800a05ac01280f70012001c0018adb001a16f410a800f001624f2007d48b030a05dc380400b830a5304005400d842a1df431d8fd300174a3c526845903f100260038005004a0d7c56d82ff018600242de8302801351e418382ff0b7a041a003c0050b7a001ca05836300020bfc0618ed90321001e1b3800595b6051400192c5042a05fc7c880eb000a522c7eb91611bb600840098007192634a40868e3d0ab1001ea778773021100160018145042a050403b8009000a14dc0758f9102fe2b6c9628123004a1634243800d000e40ec4d3923d0016324c0099417005e2f545c08a8100be2f440df81ff016a061c06e400ba7fa39a424085071996) (ReplayFast.packedGroup 0 0x8033000a00e400481cb000e002c011809d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28965 : (runProg 6 (evenMask 217) (s28965,get4 s28965 0) p28965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h86 h88 h90 h102 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s28965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4773,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),(R (R Z5815 u102 102) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2656,(R (R Z7537 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z176 76),Z3763,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1018 u88 88),Z5150,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u104 Z2004 104),Z6831,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7766,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z4152,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1327 90),Z5297,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7027 u44 44) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3106⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4488,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1481,Z5710,Z1481,Z1481⟩,⟨Z2454,(R (R Z7278 u44 44) u108 108),Z2454,Z2454⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4857,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨(R Z2696 u120 120),(R (R Z7563 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z5176,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,⟨Z2966,Z7815,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z4214,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,Z5466,Z1349,Z1349⟩,⟨Z2327,(R (R Z7092 u24 24) u88 88),Z2327,Z2327⟩,(R u127 Z3153 127)⟩,⟨⟨Z683,(R Z4556 u102 102),Z683,Z683⟩,⟨Z1510,Z5732,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,Z5060,Z948,Z948⟩,⟨Z1860,(R (R Z6750 u24 24) u88 88),Z1860,Z1860⟩,⟨Z2750,(R (R Z7678 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨Z2134,(R (R Z6948 u24 24) u88 88),Z2134,Z2134⟩,Z3005⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4252,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1401,Z5604,Z1401,Z1401⟩,⟨Z2353,(R (R Z7165 u44 44) u108 108),Z2353,Z2353⟩,Z3199⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5751 u120 120),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2547 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,Z5125,Z980,Z980⟩,⟨Z1930,(R (R Z6793 u24 24) u88 88),Z1930,Z1930⟩,⟨Z2806,(R (R Z7736 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z4004,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5270,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2170,(R (R Z6987 u44 44) u108 108),Z2170,Z2170⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z551 79),Z4364,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1433 90),(R Z5650 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2375,(R (R Z7205 u24 24) u88 88),Z2375,Z2375⟩,Z3222⟩,⟨⟨(R u15 Z727 15),(R Z4684 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z7511 u24 24) u88 88),Z2594,Z2594⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4782,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1770,Z5848,Z1770,Z1770⟩,⟨Z2666,(R (R Z7544 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u76 Z184 76),Z3773,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1022 u88 88),(R Z5157 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u104 Z2010 104),Z6837,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z7772,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨(R u90 Z1331 90),Z5308,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7031,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u15 Z634 15),(R Z4518 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R Z5714 u120 120),Z1493,Z1493⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7286 u44 44) u108 108),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4864,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,Z6720,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R Z7583 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1083 22),Z5188,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2089,(R (R Z6877 u44 44) u108 108),Z2089,Z2089⟩,⟨Z2986,(R (R Z7836 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4226,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1370,(R Z5474 u102 102),Z1370,Z1370⟩,⟨Z2331,Z7115,Z2331,Z2331⟩,(R u127 Z3164 127)⟩,⟨⟨Z691,Z4576,Z691,Z691⟩,⟨(R u22 Z1520 22),Z5736,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2535 113),(R (R Z7348 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z5066,Z960,Z960⟩,⟨Z1873,Z6762,Z1873,Z1873⟩,⟨Z2765,(R (R Z7692 u44 44) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3879,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z5256,Z1168,Z1168⟩,⟨Z2142,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2142,Z2142⟩,(R u90 Z3010 90)⟩,⟨⟨(R u90 Z504 90),Z4328,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5613,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2357,Z7171,Z2357,Z2357⟩,Z3208⟩,⟨⟨Z713,Z4644,Z713,Z713⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z5758 u102 102) u120 120),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2551 49),Z7486,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3359⟩⟩,⟨⟨⟨Z139,Z3721,Z139,Z139⟩,⟨Z990,(R Z5135 u120 120),Z990,Z990⟩,⟨Z1934,(R (R Z6797 u24 24) u88 88),Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7744,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4024,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),Z5275,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2180,(R (R Z6996 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3063 127)⟩,⟨⟨(R u76 Z593 76),Z4429,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1437 76),(R Z5660 u120 120),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2381,(R (R Z7212 u24 24) u88 88),Z2381,Z2381⟩,Z3226⟩,⟨⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5797 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4828,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨Z2682,(R (R Z7555 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,⟨(R u22 Z1031 22),(R Z5161 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u104 Z2063 104),Z6846,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1335 90),Z5312,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2241 u111 111),(R (R Z7048 u44 44) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u79 Z648 79),Z4526,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u95 95),(R Z5718 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7307 u24 24) u88 88),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z904 90),(R Z4869 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z6726 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),Z7644,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨(R u22 Z1093 22),Z5212,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2110,(R (R Z6887 u24 24) u88 88),Z2110,Z2110⟩,⟨Z2992,(R (R Z7845 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z486 76),Z4236,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1382,Z5489,Z1382,Z1382⟩,⟨(R Z2344 u111 111),Z7133,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3177⟩,⟨⟨Z695,(R Z4596 u102 102),Z695,Z695⟩,⟨(R u90 Z1533 90),Z5742,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2539 113),Z7395,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨Z1912,Z6776,Z1912,Z1912⟩,⟨(R u22 Z2769 22),(R (R Z7707 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5261,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2146,(R (R Z6958 u24 24) u88 88),Z2146,Z2146⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z529 15),Z4341,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5618 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2361,Z7185,Z2361,Z2361⟩,Z3213⟩,⟨⟨Z717,Z4656,Z717,Z717⟩,⟨(R Z1655 u95 95),Z5769,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2571 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3395⟩⟩,⟨⟨⟨Z160,Z3738,Z160,Z160⟩,⟨Z1004,(R Z5139 u102 102),Z1004,Z1004⟩,⟨Z1944,(R (R Z6803 u24 24) u88 88),Z1944,Z1944⟩,⟨(R u127 Z2849 127),Z7758,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4044,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1319 90),(R (R Z5282 u102 102) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2184 u108 108),(R (R Z7004 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3086⟩,⟨⟨(R u76 Z603 76),Z4448,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,Z5668,Z1447,Z1447⟩,⟨Z2390,Z7235,Z2390,Z2390⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z744 79),Z4720,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1736,(R Z5801 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4845,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1812,Z5864,Z1812,Z1812⟩,⟨Z2689,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,Z5165,Z1069,Z1069⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z6859,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u113 Z2956 113),Z7804,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4204,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1339 90),Z5454,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2317 u47 47),(R (R Z7084 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z659 79),Z4540,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5722 u102 102) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4887,Z922,Z922⟩,⟨(R u104 Z1851 104),(R (R Z6734 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5238 u102 102),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2116,(R (R Z6912 u44 44) u108 108),Z2116,Z2116⟩,⟨(R u90 Z3001 90),Z7849,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4244 u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1392 u95 95),Z5493,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z7158 u44 44) u108 108),Z2349,Z2349⟩,Z3195⟩,⟨⟨Z704,(R (R Z4612 u102 102) u120 120),Z704,Z704⟩,⟨Z1542,(R Z5747 u120 120),Z1542,Z1542⟩,⟨(R u49 Z2543 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z973,Z5116,Z973,Z973⟩,⟨(R Z1920 u102 102),Z6783,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7726 u44 44) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3930,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z5266,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,(R (R Z6977 u44 44) u108 108),Z2156,Z2156⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4352,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),Z5636,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2365,(R (R Z7197 u44 44) u108 108),Z2365,Z2365⟩,Z3218⟩,⟨⟨Z721,Z4668,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5783 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3413⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3759,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1011,(R Z5145 u120 120),Z1011,Z1011⟩,⟨Z1977,(R (R Z6824 u44 44) u108 108),Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R (R Z7762 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z380,Z4132,Z380,Z380⟩,⟨(R u90 Z1323 90),Z5290,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2188 u108 108),Z7014,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4468,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1470 u31 31),(R Z5678 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2397,Z7255,Z2397,Z2397⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4758,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1754,(R (R Z5811 u102 102) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2636 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4774,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1762,(R Z5816 u102 102),Z1762,Z1762⟩,⟨Z2658,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z178 76),Z3764,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1019 u88 88),(R Z5154 u120 120),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u104 Z2006 104),Z6833,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7767,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4154 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1328 90),Z5303,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2229,(R (R Z7028 u44 44) u108 108),Z2229,Z2229⟩,Z3108⟩,⟨⟨Z618,(R Z4504 u120 120),Z618,Z618⟩,⟨Z1482,Z5711,Z1482,Z1482⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R Z7283 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4858,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R Z5872 u120 120),Z1818,Z1818⟩,⟨Z2697,(R (R Z7564 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z5177,Z1075,Z1075⟩,⟨Z2084,(R (R Z6874 u44 44) u108 108),Z2084,Z2084⟩,⟨Z2968,(R (R Z7833 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨Z459,Z4216,Z459,Z459⟩,⟨(R Z1364 u31 31),Z5469,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2328,(R (R Z7093 u24 24) u88 88),Z2328,Z2328⟩,(R u127 Z3154 127)⟩,⟨⟨Z688,Z4562,Z688,Z688⟩,⟨(R u22 Z1514 22),Z5733,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2532 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z949,Z5062,Z949,Z949⟩,⟨(R u104 Z1863 104),Z6752,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,(R (R Z7679 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z295 u102 102),Z3876,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5248,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2135,(R (R Z6949 u24 24) u88 88),Z2135,Z2135⟩,(R u90 Z3006 90)⟩,⟨⟨(R u76 Z500 76),Z4320,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1403,Z5607,Z1403,Z1403⟩,⟨Z2354,(R (R Z7166 u44 44) u108 108),Z2354,Z2354⟩,Z3200⟩,⟨⟨Z710,Z4632,Z710,Z710⟩,⟨(R (R Z1628 u24 24) u31 31),Z5752,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2548 49),(R (R Z7456 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,Z5127,Z984,Z984⟩,⟨Z1931,(R (R Z6794 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u63 Z2808 63),Z7739,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4008,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z5272,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2171,Z6989,Z2171,Z2171⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z555 79),Z4366,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5653,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2377,(R (R Z7206 u24 24) u88 88),Z2377,Z2377⟩,Z3223⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4803,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1771,Z5849,Z1771,Z1771⟩,⟨Z2667,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z185 76),Z3774,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1023,(R Z5158 u102 102),Z1023,Z1023⟩,⟨(R u104 Z2013 104),Z6838,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2940 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4168,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),Z5309,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7032,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3119⟩,⟨⟨(R u79 Z645 79),(R Z4519 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u95 95),Z5715,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),Z7290,(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,Z6721,Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R (R Z7618 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R u22 Z1084 22),Z5189,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2090,Z6879,Z2090,Z2090⟩,⟨(R Z2989 u26 26),Z7839,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4228,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1375,(R Z5479 u102 102),Z1375,Z1375⟩,⟨Z2339,(R (R Z7123 u44 44) u108 108),Z2339,Z2339⟩,(R u127 Z3165 127)⟩,⟨⟨Z692,Z4584,Z692,Z692⟩,⟨(R u90 Z1527 90),Z5737,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2536 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,Z5068,Z964,Z964⟩,⟨Z1896,(R (R Z6765 u24 24) u88 88),Z1896,Z1896⟩,⟨(R u22 Z2766 22),Z7693,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3880,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5257,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2143,(R (R Z6955 u24 24) u88 88),Z2143,Z2143⟩,(R u90 Z3011 90)⟩,⟨⟨Z512,(R Z4334 u102 102),Z512,Z512⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5614 u120 120),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2358,(R (R Z7174 u24 24) u88 88),Z2358,Z2358⟩,Z3209⟩,⟨⟨Z714,Z4648,Z714,Z714⟩,⟨Z1645,(R Z5759 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2568 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨(R Z995 u24 24),Z5136,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1941,(R (R Z6800 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u63 Z2826 63),Z7746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z4032,Z349,Z349⟩,⟨(R u90 Z1316 90),Z5276,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2181,Z6997,Z2181,Z2181⟩,Z3068⟩,⟨⟨(R u76 Z594 76),Z4431,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1438,Z5661,Z1438,Z1438⟩,⟨Z2384,(R (R Z7213 u24 24) u88 88),Z2384,Z2384⟩,Z3227⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4708,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1723,(R Z5798 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2622 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4831,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1796,Z5853,Z1796,Z1796⟩,⟨Z2683,(R (R Z7556 u24 24) u88 88),Z2683,Z2683⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z1063,(R (R Z5162 u102 102) u120 120),Z1063,Z1063⟩,⟨(R u104 Z2065 104),(R (R Z6851 u44 44) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4184,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1336 90),Z5436,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2295,(R (R Z7054 u24 24) u88 88),Z2295,Z2295⟩,(R Z3123 u108 108)⟩,⟨⟨(R u79 Z656 79),Z4528,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1499 u95 95),(R Z5719 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2524 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z905 90),(R Z4874 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z1845 104),Z6727,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2732 113),(R (R Z7647 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3862,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),Z5215,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2112,(R (R Z6896 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2994,(R (R Z7846 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4238,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1388 u95 95),Z5490,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2345 u111 111),Z7134,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3182⟩,⟨⟨Z696,(R Z4600 u102 102),Z696,Z696⟩,⟨Z1536,Z5743,Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z7396,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z5092,Z969,Z969⟩,⟨Z1913,Z6777,Z1913,Z1913⟩,⟨(R u22 Z2773 22),(R (R Z7718 u44 44) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1181 u95 95),Z5262,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2153,(R (R Z6966 u44 44) u108 108),Z2153,Z2153⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z530 15),Z4343,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1424 90),(R Z5623 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2362,Z7186,Z2362,Z2362⟩,Z3214⟩,⟨⟨Z718,Z4658,Z718,Z718⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5771 u120 120),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2572 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3397⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1005,Z5141,Z1005,Z1005⟩,⟨(R Z1945 u40 40),(R (R Z6804 u24 24) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z7759 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4048,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1320 90),(R Z5283 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2185 u108 108),Z7007,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u76 Z605 76),Z4452,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1452,Z5670,Z1452,Z1452⟩,⟨Z2393,Z7237,Z2393,Z2393⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z747 79),(R Z4724 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1737,(R Z5803 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2633 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z794 79),Z4849,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1813,Z5865,Z1813,Z1813⟩,⟨Z2693,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),Z5173,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6861,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u113 Z2958 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1340 90),(R Z5455 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2318 u47 47),(R (R Z7085 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z660 79),(R Z4544 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5723 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z939,Z4888,Z939,Z939⟩,⟨Z1854,Z6737,Z1854,Z1854⟩,⟨(R u113 Z2743 113),Z7665,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3868,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5240,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2130,(R (R Z6918 u24 24) u88 88),Z2130,Z2130⟩,⟨Z3002,Z7850,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z496 76),Z4246,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1393 u95 95),Z5598,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,Z7159,Z2350,Z2350⟩,Z3196⟩,⟨⟨Z705,(R Z4616 u102 102),Z705,Z705⟩,⟨(R u90 Z1545 90),Z5748,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2544 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z974,Z5117,Z974,Z974⟩,⟨(R Z1922 u102 102),Z6785,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7728,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5267,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2167,Z6980,Z2167,Z2167⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),Z5637,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2366,(R (R Z7202 u24 24) u88 88),Z2366,Z2366⟩,Z3219⟩,⟨⟨Z722,Z4672,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5784,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3417⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3760,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1012,Z5146,Z1012,Z1012⟩,⟨Z1989,Z6826,Z1989,Z1989⟩,⟨(R Z2881 u24 24),Z7763,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 Z383 104),Z4140,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1324 90),Z5294,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2189,(R (R Z7022 u44 44) u108 108),Z2189,Z2189⟩,(R Z3096 u44 44)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4472,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1471 u31 31),Z5691,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2398 u102 102),Z7256,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z758,(R Z4759 u102 102),Z758,Z758⟩,⟨Z1758,(R Z5812 u102 102),Z1758,Z1758⟩,⟨Z2645,(R (R Z7533 u24 24) u88 88),Z2645,Z2645⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4775 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),Z5843,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2664,(R (R Z7542 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u76 Z181 76),Z3765,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1020,Z5155,Z1020,Z1020⟩,⟨(R u104 Z2007 104),(R (R Z6834 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z7768,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4156 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1329 90),Z5305,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2230,(R (R Z7029 u44 44) u108 108),Z2230,Z2230⟩,Z3112⟩,⟨⟨(R u15 Z621 15),Z4516,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z5712,Z1490,Z1490⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R Z7284 u44 44) u108 108),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4859 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,Z6713,Z1821,Z1821⟩,⟨(R Z2698 u120 120),(R (R Z7565 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1081 22),Z5183,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2086,(R (R Z6875 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2977,(R (R Z7834 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z466,(R Z4220 u102 102),Z466,Z466⟩,⟨(R Z1366 u31 31),(R Z5470 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2329,(R (R Z7094 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3162 127)⟩,⟨⟨Z689,Z4564,Z689,Z689⟩,⟨(R u22 Z1515 22),Z5734,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2533 113),Z7340,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,Z5063,Z951,Z951⟩,⟨(R Z1868 u108 108),(R (R Z6759 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2756,(R (R Z7681 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3877,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5251,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2136,(R (R Z6951 u24 24) u88 88),Z2136,Z2136⟩,(R u90 Z3007 90)⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4322,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1412,(R Z5608 u102 102),Z1412,Z1412⟩,⟨Z2355,Z7167,Z2355,Z2355⟩,Z3201⟩,⟨⟨Z711,Z4636,Z711,Z711⟩,⟨(R Z1629 u31 31),(R Z5754 u102 102),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2549 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5128,Z985,Z985⟩,⟨Z1932,(R (R Z6795 u24 24) u88 88),Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z7742,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4016 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z5273,Z1280,Z1280⟩,⟨Z2172,Z6991,Z2172,Z2172⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z556 79),Z4368,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1435 90),(R Z5654 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2378,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z2378,Z2378⟩,Z3224⟩,⟨⟨(R u15 Z731 15),Z4696,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5794 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z787 79),Z4806,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1772,(R Z5850 u120 120),Z1772,Z1772⟩,⟨Z2671,(R (R Z7553 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,⟨(R u22 Z1025 22),(R Z5159 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2029 u111 111),Z6840,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2943 113),Z7783,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),(R Z5310 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7034,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u79 Z646 79),(R Z4520 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u95 95),Z5716,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u104 Z2494 104),Z7291,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4866,Z864,Z864⟩,⟨(R (R Z1839 u40 40) u44 44),Z6722,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),(R (R Z7624 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u22 Z1085 22),(R Z5191 u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2107,Z6881,Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R (R Z7843 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4232,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1376,Z5481,Z1376,Z1376⟩,⟨(R Z2342 u111 111),Z7131,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨Z693,Z4588,Z693,Z693⟩,⟨Z1529,Z5738,Z1529,Z1529⟩,⟨(R u113 Z2537 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨Z965,Z5069,Z965,Z965⟩,⟨Z1897,Z6767,Z1897,Z1897⟩,⟨Z2767,Z7695,Z2767,Z2767⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R (R Z1177 u88 88) u95 95),Z5258,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2144,(R (R Z6956 u24 24) u88 88),Z2144,Z2144⟩,Z3012⟩,⟨⟨(R u15 Z524 15),(R Z4336 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),Z5615,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2359,Z7176,Z2359,Z2359⟩,Z3211⟩,⟨⟨Z715,Z4652,Z715,Z715⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5760 u102 102),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2569 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3393⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,⟨Z999,Z5137,Z999,Z999⟩,⟨Z1942,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R (R Z7754 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,⟨(R u90 Z1317 90),(R Z5277 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2182,Z6998,Z2182,Z2182⟩,Z3071⟩,⟨⟨(R u76 Z599 76),(R Z4436 u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1439 76),Z5662,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2386,(R (R Z7214 u24 24) u88 88),Z2386,Z2386⟩,Z3228⟩,⟨⟨(R u79 Z742 79),(R Z4712 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1734,(R (R Z5799 u102 102) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2623 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4836,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1798,Z5859,Z1798,Z1798⟩,⟨Z2687,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,(R Z5163 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2074 104),Z6853,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2953 113),Z7792,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4188,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),Z5444,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2300,(R (R Z7077 u44 44) u108 108),Z2300,Z2300⟩,Z3124⟩,⟨⟨(R u79 Z657 79),Z4532,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z5720 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u86 86),Z4885,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1847,Z6728,Z1847,Z1847⟩,⟨(R u113 Z2733 113),Z7650,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u22 Z1095 22),Z5220,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2113,(R (R Z6903 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u90 Z2995 90),(R (R Z7847 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z489 76),Z4240,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1389 u95 95),(R Z5491 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2347 u111 111),Z7136,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3190⟩,⟨⟨Z697,(R Z4604 u102 102),Z697,Z697⟩,⟨(R u90 Z1538 90),Z5745,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2541,(R (R Z7399 u24 24) u88 88),Z2541,Z2541⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R Z5093 u102 102),Z970,Z970⟩,⟨(R Z1918 u102 102),(R (R Z6779 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7724 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5264,Z1235,Z1235⟩,⟨Z2154,Z6972,Z2154,Z2154⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z531 15),Z4344,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,Z5634,Z1425,Z1425⟩,⟨Z2363,Z7187,Z2363,Z2363⟩,Z3215⟩,⟨⟨Z719,Z4660,Z719,Z719⟩,⟨(R (R Z1657 u88 88) u95 95),Z5772,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2573 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3399⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z1006,Z5143,Z1006,Z1006⟩,⟨(R Z1947 u40 40),(R (R Z6805 u24 24) u88 88),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z7760 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4122,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),(R Z5284 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2186 u108 108),(R (R Z7011 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3093⟩,⟨⟨(R u76 Z608 76),Z4456,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1456,Z5671,Z1456,Z1456⟩,⟨(R Z2395 u102 102),Z7245,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z748 79),(R Z4728 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1752,(R Z5807 u102 102),Z1752,Z1752⟩,⟨(R u113 Z2634 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z4850 u102 102),Z811,Z811⟩,⟨Z1814,(R Z5869 u120 120),Z1814,Z1814⟩,⟨(R Z2694 u120 120),(R (R Z7561 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),Z5174,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z6869 u44 44) u108 108),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z2961,(R (R Z7811 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z4210,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R Z2319 u47 47),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3151 127)⟩,⟨⟨Z669,Z4548,Z669,Z669⟩,⟨(R u22 Z1508 22),(R Z5724 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2529 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,Z4899,Z940,Z940⟩,⟨(R u104 Z1856 104),Z6744,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3873,Z275,Z275⟩,⟨(R (R u22 Z1100 22) u24 24),Z5243,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2131,(R (R Z6932 u24 24) u88 88),Z2131,Z2131⟩,⟨Z3003,Z7852,Z3003,Z3003⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4248,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1394,(R Z5599 u102 102),Z1394,Z1394⟩,⟨Z2351,Z7162,Z2351,Z2351⟩,Z3197⟩,⟨⟨Z706,(R Z4620 u102 102),Z706,Z706⟩,⟨(R Z1550 u86 86),Z5749,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R Z5118 u102 102),Z978,Z978⟩,⟨Z1923,(R (R Z6788 u44 44) u108 108),Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),Z7730,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3984,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),(R Z5268 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2168,Z6982,Z2168,Z2168⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4358 u120 120),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1431 90),(R Z5640 u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2367,(R (R Z7203 u24 24) u88 88),Z2367,Z2367⟩,Z3220⟩,⟨⟨Z723,Z4676,Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5786 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2577 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3761,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1016,Z5147,Z1016,Z1016⟩,⟨(R (R Z2001 u40 40) u47 47),Z6829,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7764,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z4144,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1325 90),(R Z5295 u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7023,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R Z3097 u44 44)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4480 u102 102),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1478,(R Z5708 u102 102),Z1478,Z1478⟩,⟨(R Z2399 u102 102),(R (R Z7260 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z760 15),Z4761,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1759 u102 102),(R Z5813 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2647,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2647,Z2647⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4777,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨Z2665,(R (R Z7543 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z182 76),Z3771,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1021 u88 88),Z5156,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2009 104),Z6835,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R (R Z7771 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4160,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1330 90),(R Z5307 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2235,(R (R Z7030 u44 44) u108 108),Z2235,Z2235⟩,Z3115⟩,⟨⟨(R u15 Z622 15),(R Z4517 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5713,Z1491,Z1491⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7285 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4861,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z6716,Z1822,Z1822⟩,⟨(R Z2699 u120 120),(R (R Z7566 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3849,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1082 22),Z5186,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2087,(R (R Z6876 u44 44) u108 108),Z2087,Z2087⟩,⟨Z2979,(R (R Z7835 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z481 u12 12),Z4224,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1369,Z5471,Z1369,Z1369⟩,⟨Z2330,(R (R Z7102 u44 44) u108 108),Z2330,Z2330⟩,(R u127 Z3163 127)⟩,⟨⟨Z690,Z4568,Z690,Z690⟩,⟨Z1516,(R Z5735 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z7342,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z952,(R Z5064 u102 102),Z952,Z952⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,⟨(R u22 Z2762 22),Z7686,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3878,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5254,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2141,(R (R Z6953 u24 24) u88 88),Z2141,Z2141⟩,(R u90 Z3009 90)⟩,⟨⟨(R u90 Z502 90),Z4324,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5610,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2356,Z7169,Z2356,Z2356⟩,Z3203⟩,⟨⟨Z712,(R Z4640 u120 120),Z712,Z712⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5755 u102 102),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2550 49),Z7485,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R Z5129 u102 102),Z986,Z986⟩,⟨Z1933,(R (R Z6796 u24 24) u88 88),Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R (R Z7743 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4020,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5274 u120 120),Z1287,Z1287⟩,⟨Z2179,Z6993,Z2179,Z2179⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z557 79),Z4428,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5656,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2380,(R (R Z7211 u24 24) u88 88),Z2380,Z2380⟩,Z3225⟩,⟨⟨(R u15 Z732 15),(R Z4700 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5796 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z788 79),Z4827,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1773,(R Z5851 u120 120),Z1773,Z1773⟩,⟨Z2681,(R (R Z7554 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z187 76),Z3797,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u22 Z1027 22),(R Z5160 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2061 104),(R (R Z6843 u44 44) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2946 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),(R Z5311 u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7039 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u79 Z647 79),Z4524,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u95 95),(R Z5717 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u104 Z2495 104),Z7292,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u26 26),Z4867,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6723,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨(R u22 Z1086 22),Z5192,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,Z6883,Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R (R Z7844 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4234,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨(R Z2343 u111 111),(R (R Z7132 u44 44) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3175⟩,⟨⟨Z694,(R Z4592 u102 102),Z694,Z694⟩,⟨(R u90 Z1532 90),Z5739,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2538 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z966,Z5071,Z966,Z966⟩,⟨Z1911,(R (R Z6774 u44 44) u108 108),Z1911,Z1911⟩,⟨(R u22 Z2768 22),(R (R Z7700 u44 44) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5259 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2145,(R (R Z6957 u24 24) u88 88),Z2145,Z2145⟩,Z3018⟩,⟨⟨(R u15 Z525 15),Z4340,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1422 90),Z5616,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2360,(R (R Z7183 u44 44) u108 108),Z2360,Z2360⟩,Z3212⟩,⟨⟨Z716,Z4654,Z716,Z716⟩,⟨(R (R Z1654 u88 88) u95 95),Z5766,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3394⟩⟩,⟨⟨⟨Z154,Z3735,Z154,Z154⟩,⟨Z1000,Z5138,Z1000,Z1000⟩,⟨Z1943,(R (R Z6802 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u127 Z2847 127),Z7755,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4040 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1318 90),(R Z5278 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2183 u108 108),Z6999,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3080⟩,⟨⟨(R u76 Z602 76),Z4440,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1440 76),Z5665,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2387,(R (R Z7233 u44 44) u108 108),Z2387,Z2387⟩,Z3229⟩,⟨⟨(R u79 Z743 79),Z4716,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1735,(R Z5800 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2624 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4839,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1810,(R Z5860 u120 120),Z1810,Z1810⟩,⟨Z2688,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1065,(R Z5164 u102 102),Z1065,Z1065⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z6858 u44 44) u108 108),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u113 Z2955 113),(R (R Z7803 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1338 90),Z5447,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2312,(R (R Z7083 u24 24) u88 88),Z2312,Z2312⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z658 79),Z4536,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1502 22),(R Z5721 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2526 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z4886 u120 120),Z917,Z917⟩,⟨(R u104 Z1850 104),Z6729,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3864,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1096 22),Z5237,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2115,Z6906,Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R (R Z7848 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4242 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1390 u95 95),Z5492,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,(R (R Z7147 u44 44) u108 108),Z2348,Z2348⟩,Z3194⟩,⟨⟨Z702,(R Z4608 u102 102),Z702,Z702⟩,⟨(R u90 Z1539 90),Z5746,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2542 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z972,Z5095,Z972,Z972⟩,⟨(R Z1919 u102 102),Z6782,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7725 u44 44) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3915,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5265 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,Z6974,Z2155,Z2155⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4350,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),(R Z5635 u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,(R (R Z7188 u24 24) u88 88),Z2364,Z2364⟩,Z3217⟩,⟨⟨Z720,(R Z4664 u120 120),Z720,Z720⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨(R u113 Z2574 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3412⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3758,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1010,Z5144,Z1010,Z1010⟩,⟨(R Z1950 u40 40),Z6807,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2855 u120 120),(R (R Z7761 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4124,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1322 90),Z5288,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2187,Z7012,Z2187,Z2187⟩,(R Z3094 u44 44)⟩,⟨⟨(R u76 Z612 76),(R Z4460 u120 120),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1468 u31 31),(R Z5673 u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2396 u102 102),(R (R Z7252 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1753,(R Z5810 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2635 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4852,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R Z5870 u120 120),Z1815,Z1815⟩,⟨(R Z2695 u120 120),(R (R Z7562 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z5175 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z6870,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z2965,Z7813,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4212,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5464 u102 102),Z1343,Z1343⟩,⟨Z2326,(R (R Z7091 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3152 127)⟩,⟨⟨Z671,Z4552,Z671,Z671⟩,⟨(R u22 Z1509 22),Z5725,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2530 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z4900,Z941,Z941⟩,⟨(R u104 Z1857 104),Z6748,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z7675,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R (R u22 Z1102 22) u24 24),Z5246,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2133,(R (R Z6947 u24 24) u88 88),Z2133,Z2133⟩,(R u90 Z3004 90)⟩,⟨⟨(R u76 Z498 76),Z4250,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1399,Z5601,Z1399,Z1399⟩,⟨Z2352,(R (R Z7163 u44 44) u108 108),Z2352,Z2352⟩,Z3198⟩,⟨⟨Z707,Z4624,Z707,Z707⟩,⟨Z1606,(R Z5750 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,Z5120,Z979,Z979⟩,⟨Z1929,Z6791,Z1929,Z1929⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7733,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),Z5269,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2169,Z6986,Z2169,Z2169⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z550 79),(R Z4360 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5648,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2368,(R (R Z7204 u24 24) u88 88),Z2368,Z2368⟩,Z3221⟩,⟨⟨(R u15 Z726 15),Z4680,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5787 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2593,(R (R Z7510 u24 24) u88 88),Z2593,Z2593⟩,Z3420⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3762,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1017 u88 88),(R Z5148 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6830,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7765,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z390,Z4148,Z390,Z390⟩,⟨(R u90 Z1326 90),Z5296,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2212 u44 44) u47 47),Z7025,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3099⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4486,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1480,Z5709,Z1480,Z1480⟩,⟨(R Z2400 u102 102),(R (R Z7267 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z761 15),Z4771,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1760 u102 102),(R (R Z5814 u102 102) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2652,(R (R Z7535 u24 24) u88 88),Z2652,Z2652⟩,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28965 ok28965)
