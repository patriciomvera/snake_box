import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s26453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 1044932977064869938) (lf 90117)) (node (lf 57727112224777) (lf 981870488190664732) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415693) (lf 9150593984532266614870) (lf 14027415693) (lf 14027415693)) (node (lf 7449960523) (lf 6936741458422261956616) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033517067) (lf 107212853608476) (lf 990899676335767620) (lf 5033517067)) (node (lf 7583686701) (lf 7896161319033439420456) (lf 7583686701) (lf 7583686701)) (node (lf 48933972369429) (lf 1004406080929234964) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 8560172032700990390284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156114) (lf 107215269134388) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94300641436780481776877608) (lf 7896161321232462676012) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 121510733439179) (lf 1004410480452206634) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 9003001981259928535060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 123152819290164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 1099000917779185732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 765703202024013862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3178857) (lf 909835981346619448) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 8043555127638289121320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280788394124) (lf 105012487716872) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7584211023) (lf 7305793433487435923464) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988683) (lf 963862690173468712) (lf 8560280150977884684358) (lf 11610988683)) (node (lf 837769598262853778) (lf 9150593959243499175976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 860278799299035172) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 738671708655091732) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 1116999922186387510) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1116987273641852972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 105015306551346) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 8560054952304818077732) (lf 2023615) (lf 2023615))) (node (node (lf 1351843) (lf 8264898035527627112476) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 9298023806540972556346) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 122609103208522) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195187) (lf 891806189405798442) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 9002893916859104002108) (lf 11074084997)) (node (lf 1417261) (lf 927833887449972776) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 860277698176778252) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 7674512144379207122956) (lf 7986896979) (lf 7986896979))) (node (node (lf 1695887) (lf 1008900885470511148) (lf 1099005860212703320) (lf 1695887)) (node (lf 33538930286613) (lf 9297942734051098345516) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653250196) (lf 105014367027236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615731) (lf 801722103438393364) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 107215269527616) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 9150449847353957941294) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218653) (lf 122610311200824) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 1098968476816965668) (lf 17249050873) (lf 17249050873))) (node (node (lf 1026915284316102818) (lf 7084333436405832597532) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352519) (lf 981890279399964736) (lf 5973352519) (lf 5973352519)) (node (lf 15369543845) (lf 1099000918718709842) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8560226092389193351210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 9003056046445689634876) (lf 11208417415)) (node (lf 11611234445) (lf 8043618178033072422952) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222074355730) (lf 945860934504169484) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 7674611223571009454092) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 954858789453594670) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 8043600165833586163756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 891817740720455718) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025499227619388) (lf 7748515297854340235284) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572230805) (lf 116561319690324) (lf 121506572230805) (lf 121506572230805)) (node (lf 864795044787617948) (lf 1116998268757737524) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332555800657) (lf 1099000917242314812) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 891802892078989348) (lf 3260685) (lf 3260685))) (node (node (lf 8486285992611741450374) (lf 8043645193033766928412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098593296392) (lf 8043744303011894837332) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 8117414167024857743410) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3277149) (lf 9003056040948131495986) (lf 286739)) (node (lf 92919941079177) (lf 9150593952646429409308) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832722061) (lf 9150593986731289870426) (lf 14832722061) (lf 14832722061)) (node (lf 1958123) (lf 765686709349597192) (lf 1958123) (lf 1958123))) (node (node (lf 13624254603) (lf 878296496611885096) (lf 9003002007648207601732) (lf 13624254603)) (node (lf 4362444841) (lf 9150539916047970631720) (lf 4362444841) (lf 4362444841)) (node (lf 64327135158341) (lf 1004411578487455764) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 945832893468000268) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 119859854393396) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 9150539918246993887276) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 122606955724842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 7674593222366639472676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 138551552344176) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 1135043453861691444) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 945864786217418822) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1044926379994841126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3441009) (lf 114355115524152) (lf 1089541)) (node (lf 96218878664843) (lf 9297933724652820332584) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 891817738707189768) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 7674737322161552801800) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155205) (lf 92369916395560) (lf 1044946171204403274) (lf 1155205)) (node (lf 8929061901273685835922) (lf 9298275998224501112872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319301) (lf 105014366765092) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643491687329514818043960) (lf 7748380189865518874644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10067542152) (lf 954870335869190202) (lf 10067542152) (lf 10067542152)) (node (lf 35738222026781) (lf 864786790262145070) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305051) (lf 1044957721042681906) (lf 15101305051) (lf 15101305051)) (node (lf 9445859000902036996286) (lf 7305712384087305895972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 8265069192104676802624) (lf 6912925767) (lf 6912925767)) (node (lf 7852564549) (lf 1004418179583852624) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 7305757423382114566186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 8560181066288524214332) (lf 13221601413)) (node (lf 33538124898341) (lf 1008898681950601256) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712335) (lf 860280996711710732) (lf 1712335) (lf 1712335)) (node (lf 16443662547) (lf 6936714439023520940044) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 1116987276527599660) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 927836086473228332) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 1044940127917113380) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 81369766494228) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 1008901981559586862) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 134155384815672) (lf 16980353181) (lf 16980353181)) (node (lf 17249018049) (lf 846766895805202468) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 954848888547082268) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 9298167925027583557696) (lf 5973270537) (lf 5973270537)) (node (lf 7449927751) (lf 127558314950744) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 9003001993354556440618) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 8117459212916736180292) (lf 1122313)) (node (lf 12684992653) (lf 7822284270745919422504) (lf 12684992653) (lf 12684992653)) (node (lf 133605361361107) (lf 1004423672578670604) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 7305712370893166362636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 981880387217866798) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 7822257251347178405932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 936853736994242598) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599029) (lf 891794095985967124) (lf 16980599029) (lf 16980599029))) (node (node (lf 121508719730829) (lf 1008923975214694486) (lf 121508719730829) (lf 121508719730829)) (node (lf 1135012671898615964) (lf 113257214492724) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 106390194929471084095471648) (lf 1004413780731969604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227925) (lf 909817290588504100) (lf 3227925) (lf 3227925))) (node (node (lf 2751782949) (lf 8265069172313467502620) (lf 2751782949) (lf 2751782949)) (node (lf 12175328519692063694914) (lf 981901274516242516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161833) (lf 6125057697579801018376) (lf 7584161833) (lf 7584161833)) (node (lf 3440975) (lf 7674728338052042227762) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 990895278289027128) (lf 1204357)) (node (lf 92919873962120) (lf 6420241649148895789096) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027366541) (lf 1117015860944175200) (lf 14027366541) (lf 14027366541)) (node (lf 15772246187) (lf 801715506368626696) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 819747502097350696) (lf 9002920943954426413126) (lf 13624500363)) (node (lf 1369129474180087848) (lf 963862686750916648) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327672078421) (lf 1004418175557320724) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 1098955282677694476) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408773) (lf 136347495456820) (lf 14295408773) (lf 14295408773)) (node (lf 103916399648939) (lf 963864885774172204) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 122607492333618) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 9002758795676143108132) (lf 2105567) (lf 2105567))) (node (node (lf 999903581216882830) (lf 756690502795198492) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 680003) (lf 8043735279319965663286) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 990900782491205702) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 882796792335859750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 127550328864824) (lf 1409392645)) (node (lf 102816082649227) (lf 7822203205952626606120) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 1004418174752014344) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 909801897425715208) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119757) (lf 1135014319756378152) (lf 1044949469739286608) (lf 11611119757)) (node (lf 64325255864371) (lf 7084333445201925619756) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 882810541331480612) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283625) (lf 7748398204264028389396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1212552) (lf 1116999922454822970) (lf 1212552) (lf 1212552)) (node (lf 68723570860085) (lf 1135002771930906670) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 122608700391480) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 8560090981101837107236) (lf 8658067553) (lf 8658067553))) (node (node (lf 88253503491431971867082756) (lf 7084324429206577840156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 8265096213702441074752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 1044949475577888848) (lf 16443580645) (lf 16443580645)) (node (lf 3211577) (lf 7305793452179133595690) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3441021) (lf 936852082492309564) (lf 1105927)) (node (lf 3020201997) (lf 7084369471799921393704) (lf 3020201997) (lf 3020201997)) (node (lf 50033618231379) (lf 122604942196748) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 7748371178268217606156) (lf 16846315699) (lf 16846315699))) (node (node (lf 14026924169) (lf 819750800632234030) (lf 14026924169) (lf 14026924169)) (node (lf 64324987297813) (lf 1008900880973856812) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 860280998456541222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 1117005970372755534) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 1116992771199516724) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 1004413780195098684) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 7305793448880598712356) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 85769423585308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383241) (lf 8043735292514105196622) (lf 5436383241) (lf 5436383241)) (node (lf 16577798375) (lf 1044957723861254236) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 936846584397103154) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520455) (lf 878301993364799516) (lf 8117477227315245695044) (lf 11342520455)) (node (lf 96218744414351) (lf 9150449844055423057960) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 1099000914021089292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 1098955282677432332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 95668451278894) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 8043645201829859950636) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 122606687289382) (lf 8120901717) (lf 8120901717)) (node (lf 17249050869) (lf 936830092259754004) (lf 17249050869) (lf 17249050869))) (node (node (lf 990895282651873420) (lf 1117010368419266646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 1135023662652096564) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 107764958036036) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 9002947946860493013028) (lf 3391773) (lf 3391773))) (node (node (lf 2751782921) (lf 954848890426392604) (lf 2751782921) (lf 2751782921)) (node (lf 14698537163) (lf 9150593983432754987092) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899561) (lf 7231862342004387381256) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227987) (lf 7674737345251296985138) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 945863679390810168) (lf 1204359)) (node (lf 127554691580040) (lf 7084324435803647606824) (lf 127554691580040) (lf 127554691580040)) (node (lf 1810629) (lf 1004379691844468744) (lf 1810629) (lf 1810629)) (node (lf 16980418733) (lf 7305757404690416893960) (lf 16980418733) (lf 16980418733))) (node (node (lf 1206988890263601156) (lf 878307491728326696) (lf 8560235114981610897478) (lf 1206988890263601156)) (node (lf 92487031319405306755432466) (lf 981877085260431400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 1044940126843371540) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 6936714443421567451156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 954870335600754742) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 9298140892434703007788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 891817741525762098) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 7305676355290286866468) (lf 2056415) (lf 2056415))) (node (node (lf 303139) (lf 7600815248872875294748) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8265123229802647207990) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1098987173548294214) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 945847187119161382) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 7674728343549600366652) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 9297942731852075089960) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125265038) (lf 1044957718224109576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323209296) (lf 1044909887320686600) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 927848737165393964) (lf 1098993765584666706) (lf 5301985295)) (node (lf 29140480991253) (lf 8043564137036567134252) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 909832139095752740) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708437736) (lf 7231925398996240449556) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977645) (lf 9297996778346138517550) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218709) (lf 122609505796152) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034753) (lf 936838887815708708) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274414894044026257412) (lf 8043555121041219354652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436399685) (lf 8265105220901695832128) (lf 5436399685) (lf 5436399685)) (node (lf 1876165) (lf 122609640079442) (lf 1876165) (lf 1876165)) (node (lf 3440955) (lf 7674737340853250474026) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 9002956967253887303740) (lf 11208302727)) (node (lf 95119232770189) (lf 819747498674798632) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033618214931) (lf 891817738975625228) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 765688906225369100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13959807116) (lf 864786796906020910) (lf 13959807116) (lf 13959807116)) (node (lf 31339772796967) (lf 7084369473998944649260) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 122606687027238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 8117414150532183326740) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 981901273039798307) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115557073053) (lf 1116994970222805044) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827035) (lf 990896933999181884) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 8560172045895129923620) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 8043618171436002656284) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159889) (lf 8265123242996786741326) (lf 7047159889) (lf 7047159889)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 1044932977064607794) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1384585) (lf 954870333855924252) (lf 9002947964452679057476) (lf 1384585)) (node (lf 1071961176664260750) (lf 8043708250025619996712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 860280997248581652) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 846753701665669132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 9298023798844391161900) (lf 66524816023605) (lf 66524816023605)) (node (lf 67626206978131) (lf 1098983323579875366) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980549853) (lf 990873288056700948) (lf 16980549853) (lf 16980549853))) (node (node (lf 221207) (lf 119859854573658) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 1008926169741606964) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 1004423676336767044) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 1044925280483475492) (lf 3490079) (lf 3490079))) (node (node (lf 3825541157) (lf 8265105201110486532124) (lf 3825541157) (lf 3825541157)) (node (lf 15772246155) (lf 8265123247394833252438) (lf 15772246155) (lf 15772246155)) (node (lf 1117020816129425576) (lf 8560027915313891016712) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408215) (lf 936846584934170674) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 1098976173398622258) (lf 155653)) (node (lf 3825541129) (lf 9150566931048665137180) (lf 3825541129) (lf 3825541129)) (node (lf 1663173) (lf 9298167937122211463254) (lf 1663173) (lf 1663173)) (node (lf 8255266891) (lf 7231889363602151653384) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 1116999920441557020) (lf 1044942872669519940) (lf 9597722763)) (node (lf 4362461225) (lf 8043735271623384268840) (lf 4362461225) (lf 4362461225)) (node (lf 51132995625029) (lf 882810540257738772) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 891789697939456012) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645083369476) (lf 113262784528436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289750364200) (lf 8043735273822407524396) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003542139091) (lf 1004411579963850794) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 9003056024455457079316) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 12953567420) (lf 1117015860944044084) (lf 12953567420) (lf 12953567420)) (node (lf 1892581) (lf 1004413780866187334) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 846767993437749286) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3211625) (lf 108857557303352) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8264916056523206393896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 122604673761288) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 7674728314962298044424) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155211) (lf 963877533915988008) (lf 945866978328461386) (lf 1155211)) (node (lf 1089973376620322978) (lf 9298167911833444024360) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785989) (lf 1004393987374891044) (lf 121510330785989) (lf 121510330785989)) (node (lf 66527500640313) (lf 8560027921910960783380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1135001672419770412) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 122607492595762) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 801730897383931940) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 756690506821730332) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 3309875) (lf 93464394399786) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 7453376421863937851452) (lf 13221568645)) (node (lf 3020251173) (lf 954855485616848936) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 1004392886252634124) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 7748299120674179547148) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 11745222795) (lf 11745222795)) (node (lf 64325524332597) (lf 819749693805723692) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 122606553071652) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 8560090972305744085012) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 927837188266770478) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353237) (lf 127556167467064) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 7231970443788607258660) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412490009117514285188) (lf 783712104586002460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094343) (lf 9298140903429819285568) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 120959097602136) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 945849386142416938) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 107215269134371) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 103915460010125) (lf 8264979106917989695528) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953392339) (lf 1004418175020449804) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 8560054939110678544396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 954870335063883822) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161190) (lf 8264961094718503436332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401685) (lf 1004411579695415334) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 882786896731209748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 1117009268907638868) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730668) (lf 1135012667535654964) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106390194929471084095537232) (lf 891820491177246788) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293453) (lf 8560181053094384680996) (lf 3293453) (lf 3293453))) (node (node (lf 8486322021408760414342) (lf 864776897878818844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098593280008) (lf 8265105231896812109908) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1908841) (lf 630578720528236552) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 8560136024794692288562) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 882808885621522488) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 1116978477548830748) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663117) (lf 9298167939321234718810) (lf 1663117) (lf 1663117)) (node (lf 2056427) (lf 8560054936911655288840) (lf 2056427) (lf 2056427))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 7748542346939895201862) (lf 11476787339)) (node (lf 7583670313) (lf 9298113868637915480104) (lf 7583670313) (lf 7583670313)) (node (lf 46734814781461) (lf 1004413777510744084) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 9002956940865608237068) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 123158389325876) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665770) (lf 9298113870836938735660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1004423674591936554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 747687704002871332) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 1135043458626453624) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1004418178912763974) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 846767995316830246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3457393) (lf 115454627168312) (lf 872488965)) (node (lf 102815948431499) (lf 783718697629237288) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 1004411577682149384) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 891787498916200456) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 107213658914856) (lf 1098989367538155594) (lf 11611119757)) (node (lf 33538930286643) (lf 783720896652492844) (lf 33538930286643) (lf 33538930286643)) (node (lf 117112149942421) (lf 122606552809508) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 747678907909849108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10067542152) (lf 963877535123947578) (lf 10067542152) (lf 10067542152)) (node (lf 68723839311931) (lf 954858784151732270) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853205) (lf 1099000916571226162) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 7674647265562168016932) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 774704901304713244) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839052807) (lf 927847083871420480) (lf 5839052807) (lf 5839052807)) (node (lf 7852564517) (lf 114355115524159) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 7674692304856976687146) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 7748542341442337062972) (lf 11074183301)) (node (lf 24741897609229) (lf 92366493351976) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1004396184787566604) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 7231862344203410636812) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 1116999921515298860) (lf 13892968591) (lf 13892968591)) (node (lf 33538661720085) (lf 954857684640104492) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 1044957720103157796) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 990873288056438804) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 981897981551394894) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 1116988373153480750) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9298167940976811344028) (lf 882810542942093372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17248821441) (lf 8117414159328276348964) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724216359) (lf 963856087936040988) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012361) (lf 1116998268758130752) (lf 7047012361) (lf 7047012361)) (node (lf 7986798663) (lf 134153237332056) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 846774590507515954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188972292462395396) (lf 783715955829489692) (lf 8560181070686570725444) (lf 1188972292462395396)) (node (lf 846771849111306380) (lf 7896071247040891846696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410819158163) (lf 1044940126306500620) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 891789696731381772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 981891932828155950) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 7600923344060025405484) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 945860936248999974) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 9002902902068126203924) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 963886874261880884) (lf 532543) (lf 532543)) (node (lf 106390194929471083827036192) (lf 936856487451033668) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3277077) (lf 7748569349845961801764) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174565) (lf 7896161312436369653788) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032745) (lf 6272631650169745866760) (lf 8121032745) (lf 8121032745)) (node (lf 3457359) (lf 7748515314347014651954) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1044938474622779448) (lf 1335429)) (node (lf 127554691580068) (lf 774711498374479912) (lf 127554691580068) (lf 127554691580068)) (node (lf 1810641) (lf 1135030259722092640) (lf 1810641) (lf 1810641)) (node (lf 2072811) (lf 74772696727560) (lf 2072811) (lf 2072811))) (node (node (lf 7453250302387237781643) (lf 878301994170105896) (lf 936857580050448454) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9150548923247225389096) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 105013293285396) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 6125057704176870785044) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 138551552344116) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 9150548925446248644652) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 1004406082942500914) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 765702100364902436) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 6715371533333206204444) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1004423676470984774) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 9002893904764476096550) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 134148203937848) (lf 2483134469)) (node (lf 129205167055019) (lf 8264925063722461151272) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 105012487979016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 936823495189987336) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1098992666073038928) (lf 1171471)) (node (lf 33538661834789) (lf 7600842279266732589100) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206549) (lf 1004410480049553444) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284712) (lf 765693306419363860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 6863008546213539004462) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853149) (lf 108864469516344) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 9002812838871671652388) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274414894044227608610) (lf 7600833263271384809500) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035941177349128326) (lf 954868681635692608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638241477) (lf 1044957723055947856) (lf 15638241477) (lf 15638241477)) (node (lf 3277113) (lf 7674728333653995716650) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 8117504244514963456060) (lf 2617319431)) (node (lf 4094009357) (lf 7822239234749645635624) (lf 4094009357) (lf 4094009357)) (node (lf 47834460741651) (lf 860290892316508172) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 738667310608580620) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026907785) (lf 878301994572759086) (lf 14026907785) (lf 14026907785)) (node (lf 93091568025198314593337364) (lf 94565516607532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 860285396503117862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 7674692292762348781588) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 1135020368882270286) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 1135007169977434164) (lf 103916399599773) (lf 103916399599773)) (node (lf 778327) (lf 1004418178241675324) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 7674728330355460833316) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 1116978477548339228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159877) (lf 8265096221399022469198) (lf 7047159877) (lf 7047159877)) (node (lf 15638257863) (lf 1099000919389798492) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 945853783786061874) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122437) (lf 878304192388087836) (lf 9002920942854914785348) (lf 1122437)) (node (lf 131403384971431) (lf 9298023796645367906344) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 860277698713649172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 7231970430594467725324) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 107214061568046) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 8265006130714777223212) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 990896932522786854) (lf 8120967257) (lf 8120967257)) (node (lf 141304224719037) (lf 9002947938064399990804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651824268) (lf 1135024766928781398) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581247) (lf 981902372551442484) (lf 1581247) (lf 1581247)) (node (lf 140752589668560) (lf 122608700555332) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490077) (lf 945846087607533604) (lf 3490077) (lf 3490077))) (node (node (lf 7046766631) (lf 9150539909450900865052) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 9298167936022699835476) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093924) (lf 7305649318299359805448) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277139) (lf 7748524321546269409330) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 107758045659192) (lf 1335431)) (node (lf 127554691563656) (lf 7600833269868454576168) (lf 127554691563656) (lf 127554691563656)) (node (lf 14832672909) (lf 1004384089891045384) (lf 14832672909) (lf 14832672909)) (node (lf 2072749) (lf 7674692286165279014920) (lf 2072749) (lf 2072749))) (node (node (lf 1206988891270258698) (lf 927833893154439208) (lf 990900775847395398) (lf 1206988891270258698)) (node (lf 92487031319406406267060242) (lf 9150566937645734903848) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045637) (lf 1044957719029415956) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7231862348601457147924) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 963877534855512118) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 1008900882047959084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 7674611236765148987428) (lf 2056383) (lf 2056383))) (node (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1099000917913403462) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 9002956955159259398182) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7748515319844572790844) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 819747494782468136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092016033906830) (lf 1099000913752653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1098953083654438920) (lf 1990771) (lf 1990771))) (node (node (lf 1171595) (lf 954870334929666092) (lf 9003002015344788996178) (lf 1171595)) (node (lf 64324987412517) (lf 8264925065921484406828) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 1004413778584485924) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477928) (lf 7305712375291212873748) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537361555) (lf 981891934036115520) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 7822284274044454305838) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890928797) (lf 122609640030264) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969249) (lf 90165859516452) (lf 8657969249) (lf 8657969249))) (node (node (lf 95119098552453) (lf 774704905331245084) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270597) (lf 963875880890449984) (lf 5973270597) (lf 5973270597)) (node (lf 1876133) (lf 1004423677276291154) (lf 1876133) (lf 1876133)) (node (lf 3506491) (lf 891806190613872682) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 1044938474623008828) (lf 13355786375)) (node (lf 11611234469) (lf 9150404808059149271080) (lf 11611234469) (lf 11611234469)) (node (lf 63228026183699) (lf 1004411577950584844) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867061) (lf 6936741460621285212172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13959807112) (lf 878307492130979886) (lf 13959807112) (lf 13959807112)) (node (lf 93696104730989123407855638) (lf 7600878308063751618604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 860290894061338662) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 8560136008302017871892) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 981901280086278228) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472877) (lf 1135009369000722484) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827031) (lf 1004423675799896124) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 9002893903664964468772) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 837755300114546716) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973352457) (lf 9150566958536455831630) (lf 5973352457) (lf 5973352457)) (node (lf 16577781959) (lf 6272523563778688778248) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 1098976173398360114) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 963877533110681628) (lf 945863679793578052) (lf 1138699)) (node (lf 1071961176664227982) (lf 8265069178910537269288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076883) (lf 1004396185324437524) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135041812513980628) (lf 8560136003903971360780) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 8043708252224643252268) (lf 66524279119913) (lf 66524279119913)) (node (lf 67626072694859) (lf 1099000915765919782) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549821) (lf 1044916484390453268) (lf 16980549821) (lf 16980549821))) (node (node (lf 188431) (lf 1117012567442522202) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 119854284357684) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1044942878508122180) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 1098968476817227812) (lf 3522847) (lf 3522847))) (node (node (lf 2751766537) (lf 9150548916650155622428) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478159274122) (lf 9150566962934502342742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093864) (lf 747672308692598792) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424599) (lf 9002947954557074407474) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 8560280139982768406578) (lf 155655)) (node (lf 7046897705) (lf 9298140883638609985564) (lf 7046897705) (lf 7046897705)) (node (lf 13624713357) (lf 9298276023513268551766) (lf 13624713357) (lf 13624713357)) (node (lf 7181262891) (lf 7305676339897124077576) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 1135014318951071772) (lf 1098986069003272260) (lf 10403029131)) (node (lf 7583686697) (lf 8265096200508301541416) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045651) (lf 1004410478975811604) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 116561319460916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308769138242388008) (lf 8265096202707324796972) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956933029675210) (lf 1004418177033715754) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 6567788577942053109796) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 140750441922748) (lf 1135030259721961524) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 936857586962661446) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 91265371144230) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3506539) (lf 1044943972181000248) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 774711502401011752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 882810539452432392) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960527) (lf 882780299661443080) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246853) (lf 981891932425502760) (lf 9002956974950468698186) (lf 10537246853)) (node (lf 1089971177395601554) (lf 1116985074618597416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206611) (lf 860280998322323492) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950943320) (lf 9002749779680795328532) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 819750793317351470) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 1004423675128807474) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 6936777502612443775012) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 9150341751067296202780) (lf 1400995) (lf 1400995)) (node (lf 5839118407) (lf 8265096210403906191418) (lf 5839118407) (lf 5839118407)) (node (lf 7047258181) (lf 1044946177043005514) (lf 7047258181) (lf 7047258181)) (node (lf 3326259) (lf 1098971775351849002) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 891816086218522684) (lf 10000375941)) (node (lf 4094009387) (lf 963862685005807656) (lf 4094009387) (lf 4094009387)) (node (lf 7584096337) (lf 860278797688422412) (lf 7584096337) (lf 7584096337)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 94568939651116) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 837764092583641132) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 990896932388569124) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1135014321366990912) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 8043735274921919152174) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832803997) (lf 127558314950712) (lf 14832803997) (lf 14832803997)) (node (lf 17249050817) (lf 7305757420083579682852) (lf 17249050817) (lf 17249050817))) (node (node (lf 1026913085091496068) (lf 837755296490618908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436399625) (lf 1008911877164236864) (lf 5436399625) (lf 5436399625)) (node (lf 7047274567) (lf 122610311200856) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 9002956957358282653738) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 123158389325859) (lf 7748524331441874059332) (lf 13356032135)) (node (lf 12684992677) (lf 837761897184313384) (lf 12684992677) (lf 12684992677)) (node (lf 133605092925651) (lf 105012756414476) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676543674628493180980) (lf 6936777489418304241676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570453523) (lf 963865988708352046) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220161174) (lf 819749697698054188) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 909832139229970470) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227422780) (lf 9002893894868871446548) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506572181645) (lf 1135023667417153620) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 963883575726948404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106389051217826615441096736) (lf 1004411581708681284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326221) (lf 9002902910864219226148) (lf 3326221) (lf 3326221))) (node (node (lf 8486322024707295297670) (lf 9298023790048298139676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9298122900026426048596) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 8559919828922833928200) (lf 7584161895) (lf 7584161895)) (node (lf 3342667) (lf 9002857882564526833714) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 936852081955274808) (lf 1106053)) (node (lf 128104447402121) (lf 1134992876326748188) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832771269) (lf 1135026961187209306) (lf 14832771269) (lf 14832771269)) (node (lf 1925323) (lf 7231925392399170682888) (lf 1925323) (lf 1925323))) (node (node (lf 11476885643) (lf 878297596123529256) (lf 909835982286176326) (lf 11476885643)) (node (lf 7583834157) (lf 8043744278822639026216) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158293) (lf 1004417076045676564) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 990868890010189836) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 13087146036) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 8043744281021662281772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 1044940128319766570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8117315080136474017828) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 6346436651858344083484) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 864791191529979958) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 108864469663814) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 8560136018197622521894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1098993765584617528) (lf 2483101701)) (node (lf 129205167038635) (lf 6862972514117985091624) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8117459179931387346952) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286285) (lf 1116999921246863400) (lf 945870276863344720) (lf 1286285)) (node (lf 31339638579237) (lf 6715398563727063498796) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 860290893927120932) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955257345633878072) (lf 9002758786880050085908) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1228948) (lf 981891933633462330) (lf 1228948) (lf 1228948)) (node (lf 33539064504365) (lf 95665028235310) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 122608163455032) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 7748434241857140441124) (lf 8658067577) (lf 8658067577))) (node (node (lf 29140078338053) (lf 6715389547731715719196) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834057990151) (lf 9150512907644345892928) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 122609505861712) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 846770194340085802) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 909830484728037436) (lf 13221666949)) (node (lf 33538124898317) (lf 1116985074618105896) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843409) (lf 1004400582834143244) (lf 1843409) (lf 1843409)) (node (lf 16577880243) (lf 7305649320498383061004) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722761) (lf 95668450787374) (lf 9597722761) (lf 9597722761)) (node (lf 64325524299813) (lf 963864884029063212) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 1098983323445657636) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1044916484390191124) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 1135002771931398190) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 1004410481660166204) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8560136017098110894116) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 981870486713958428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352517) (lf 1135012667536048192) (lf 5973352517) (lf 5973352517)) (node (lf 6912794663) (lf 134155384815704) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 882803388063350834) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 878297595318222876) (lf 9002902928456405270596) (lf 1122439)) (node (lf 1433647) (lf 8265006128515753967656) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 1044957718492545036) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 76971719983116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 7822284272944942678060) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 1004418176765280294) (lf 6510288981) (lf 6510288981)) (node (lf 16980598973) (lf 7748542319452104507412) (lf 16980598973) (lf 16980598973))) (node (node (lf 990878240020267148) (lf 117660831318102) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516155) (lf 981901273039798324) (lf 516155) (lf 516155)) (node (lf 123709958095056) (lf 945863686705791044) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293461) (lf 936838888352776228) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 9298140914424935563348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487820840) (lf 738665109437841416) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490127) (lf 882803389405626418) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1098981670956531768) (lf 1597573)) (node (lf 1044928033423917192) (lf 6715389554328785485864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832771213) (lf 9298276029010826690656) (lf 14832771213) (lf 14832771213)) (node (lf 16980467885) (lf 1044909887320424456) (lf 16980467885) (lf 16980467885))) (node (node (lf 1155085) (lf 837761900606865448) (lf 8560226107782356140102) (lf 1155085)) (node (lf 32439284441139) (lf 9298122875837170237480) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 122605479329812) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 6567779561946705330196) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 8265123224305089069100) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555816989) (lf 882810542271004722) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 6936741473815424745508) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 6862945485923151052828) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 9150539923744552026166) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1044943978019749958) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 891803991590617126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 1044956066809086008) (lf 4630618117)) (node (lf 129204361715851) (lf 783718701655769128) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191291231262545068174) (lf 1004423672310235144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211049) (lf 8560226073697495678984) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301723147) (lf 107213926858796) (lf 990907372917162066) (lf 5301723147)) (node (lf 33538661834773) (lf 7822203208151649861676) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 891817740586237988) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284712) (lf 9002776801278559600660) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 7084387489496965791790) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766813) (lf 122608834625592) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 846766893926121508) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 9150539929242110165056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1099000918584492112) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 882798991359115306) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 8560226102284798001212) (lf 4764803079)) (node (lf 33538124849165) (lf 7896026211044618059816) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 882810539720867852) (lf 50033483997203) (lf 50033483997203)) (node (lf 9224480056519836713138) (lf 8560027917512914272268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9530605704) (lf 837765199141748782) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593222676) (lf 1116987273641361452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 1004400584578973734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 7748479269057321205780) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 963886879429279828) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 864793387331960884) (lf 139100906021037) (lf 139100906021037)) (node (lf 778319) (lf 105015977639996) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 7748515306650433257508) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 1134992876326256668) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973254153) (lf 8265105228598277226574) (lf 5973254153) (lf 5973254153)) (node (lf 15638257831) (lf 1099005865245966440) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 97862440910898) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11342520453) (lf 878307490923020316) (lf 936856480538820676) (lf 11342520453)) (node (lf 855780147877691534) (lf 7822347321140702724136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1004392886789505044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 7305757406889440149516) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 864785693971841068) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 1004423674323501094) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 945837291514511380) (lf 17249050813) (lf 17249050813))) (node (node (lf 270359) (lf 1008926174237950042) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 1008923970718318644) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 990899676335603775) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 9002956954059747770404) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999399) (lf 9298113862040845713436) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 1117009263874408532) (lf 15772377291) (lf 15772377291)) (node (lf 1117020816129425576) (lf 7674584199774221926408) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342675) (lf 891810588660383794) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1044942872669356088) (lf 1597575)) (node (lf 1400875) (lf 7822194198753371848744) (lf 1400875) (lf 1400875)) (node (lf 1613965) (lf 1004392885984198664) (lf 1613965) (lf 1613965)) (node (lf 138554170441900) (lf 846751502642413576) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 9887652997285959254020) (lf 927848736896958504) (lf 1044943972181147718) (lf 9887652997285959254020)) (node (lf 102816619585683) (lf 9298140890235679752232) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1098983322371915796) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 7305649324896429572116) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1499287) (lf 1008913531129298998) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 9150593961442522431532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 1004413779524010034) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 7748398213060121411620) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 7895963154052764991516) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 9150593966940080570422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 1044926379995103270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 882808886963765308) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 837761893560385576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 860268902083624972) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 8560280116893024223240) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171591) (lf 963877534184423468) (lf 1044956066809086040) (lf 1171591)) (node (lf 64324987412501) (lf 783720900679024684) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 945860936114782244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200461544) (lf 7674647256766074994708) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 8265006131814288850990) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980386013) (lf 12818513976) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 990882084149461028) (lf 8657969217) (lf 8657969217))) (node (node (lf 125905692598437) (lf 783712100559470620) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047012421) (lf 9150548936441364922432) (lf 7047012421) (lf 7047012421)) (node (lf 16443547845) (lf 1044957723190165586) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 8560181056392919564330) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 1098981670956761148) (lf 11208351879)) (node (lf 103915460059277) (lf 7084387486198430908456) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438002440724053245970) (lf 936853735249412108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 7231889365801174908940) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13959790728) (lf 927837191689322542) (lf 13959790728) (lf 13959790728)) (node (lf 93696104730989123407757334) (lf 7822239236948668891180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553853078) (lf 882810541465698342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 9002857866071852417044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1008922871206674467) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 963875879145439284) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 1044940129527726140) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 7453376408669798318116) (lf 3195149) (lf 3195149))) (node (node (lf 6715398561535624495238) (lf 9297996768450533867548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094281) (lf 9150593980134220103758) (lf 7047094281) (lf 7047094281)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 7674692309255023198258) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2885787659) (lf 981891931620196380) (lf 8117513256112264724548) (lf 2885787659)) (node (lf 3154485289) (lf 927833889731887144) (lf 3154485289) (lf 3154485289)) (node (lf 48933972369477) (lf 1004400583371014164) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982748884) (lf 7305793435686459179020) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10182836931262867980292) (lf 107214597963828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 8265069181109560524844) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 122606955462698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 1098959680724205588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614215221262) (lf 1135026965952036954) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 1117012562409111604) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 1044957722250641476) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 8560280132286187012132) (lf 3178789) (lf 3178789))) (node (node (lf 7046766629) (lf 9298122869240100470812) (lf 7046766629) (lf 7046766629)) (node (lf 14027415749) (lf 9298140915524447191126) (lf 14027415749) (lf 14027415749)) (node (lf 136355080077480) (lf 747672310840082440) (lf 136355080077480) (lf 136355080077480)) (node (lf 3490135) (lf 9002956961756329164850) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3539291) (lf 9003001997752602951730) (lf 155659)) (node (lf 7046766601) (lf 1008892085954936860) (lf 7046766601) (lf 7046766601)) (node (lf 1810635) (lf 1008926170815397978) (lf 1810635) (lf 1810635)) (node (lf 13355992209000575352874) (lf 7674611221371986198536) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11476770955) (lf 774711505823563816) (lf 8560280149878373056580) (lf 11476770955)) (node (lf 7583834159) (lf 954855487496159272) (lf 7583834159) (lf 7583834159)) (node (lf 51132995624981) (lf 891817739512496148) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 9002902897670079692812) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981059645553156100) (lf 117660831105076) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1531963) (lf 954857686519414828) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 105014769680426) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 747687701855387684) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 17181450430) (lf 136347495825460) (lf 17181450430) (lf 17181450430)) (node (lf 1990885) (lf 1004417079401119814) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 990883183661088806) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 111056580591672) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 9150359772062875484200) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028331806791) (lf 1004410478170505224) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 8560172030501967134728) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988677) (lf 1008898686447255592) (lf 990902974870650954) (lf 11610988677)) (node (lf 1089973376418857106) (lf 1134999473396514856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785941) (lf 1004400584444756004) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950812216) (lf 7231871355800711905300) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659209) (lf 927848738104918074) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026797) (lf 837765192095268910) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890978005) (lf 1044940128856637490) (lf 123709890978005) (lf 123709890978005)) (node (lf 1827007) (lf 7231925407792333471780) (lf 1827007) (lf 1827007))) (node (node (lf 1466531) (lf 9297915703657241051164) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 9298113878533520130106) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 1044957722653294666) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 7231970447087142141994) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 8117459208518689669180) (lf 11074117765)) (node (lf 3020251149) (lf 981877083783725096) (lf 3020251149) (lf 3020251149)) (node (lf 15101206735) (lf 1004393985764278284) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 738667308461096972) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 107213927350316) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 864785690750517292) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254355) (lf 1004423674189283364) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 846758097833099284) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 954858786031042606) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053717661) (lf 134153237332024) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018081) (lf 7674692301558441803812) (lf 17249018081) (lf 17249018081))) (node (node (lf 1026915284114751620) (lf 864776894657495068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047159879) (lf 9150593972437638709312) (lf 7047159879) (lf 7047159879)) (node (lf 7047274535) (lf 127556167467096) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 1044928579018358826) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 756694358065217564) (lf 891820484265033796) (lf 7305658333200028598407)) (node (lf 11611185293) (lf 7600923341861002149928) (lf 11611185293) (lf 11611185293)) (node (lf 118211795902611) (lf 122604942458892) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 7231925394598193938444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9150404810258172526636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288983) (lf 1004413778718703654) (lf 6510288983) (lf 6510288983)) (node (lf 14020102025498824769596) (lf 7453376399873705295892) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121508719730837) (lf 981902379597906006) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 1008919572671742004) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106390194929471084095537184) (lf 909834889686761540) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178773) (lf 7748542328248197529636) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 8043708243428550230044) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098345) (lf 666607517547266056) (lf 8121098345) (lf 8121098345)) (node (lf 3359055) (lf 7305793456577180106802) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 103359999082552) (lf 1138821)) (node (lf 128104447385737) (lf 9298275991627431346204) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712325) (lf 9298276025712291807322) (lf 1712325) (lf 1712325)) (node (lf 1925291) (lf 7305712368694143107080) (lf 1925291) (lf 1925291))) (node (node (lf 13624369291) (lf 107213658423336) (lf 8117477228414757322822) (lf 13624369291)) (node (lf 7583834153) (lf 8265105207707556298792) (lf 7583834153) (lf 7583834153)) (node (lf 51133264076869) (lf 945860935041040404) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 1044912086343942156) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 136347495333923) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 8265105209906579554348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 105015306289202) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8560036937906308562980) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 6420223628153316507676) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 122608834773062) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 7748515307749944885286) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 120952453791800) (lf 4630585349)) (node (lf 129204227498123) (lf 7084333443002902364200) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929432590) (lf 1004417075240370184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417357) (lf 1134999476013858856) (lf 990906273405534288) (lf 1417357)) (node (lf 31339638579221) (lf 6862972516317008347180) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 1004406082002976804) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 7305676346494193844244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1228936) (lf 1008913531397734458) (lf 1228936) (lf 1228936)) (node (lf 33539064504349) (lf 1116988373152989230) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 107764957872184) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 801730899531415588) (lf 8658067569) (lf 8658067569))) (node (node (lf 55528894341157) (lf 6862963500321660567580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575865442498) (lf 8043735284817523802176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1908965) (lf 1004423677142073424) (lf 1908965) (lf 1908965)) (node (lf 3178809) (lf 8560136020396645777450) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 8117477222917199183932) (lf 13221798021)) (node (lf 4094009381) (lf 1134999473396023336) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 105012756152332) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 7674584201973245181964) (lf 16846315731) (lf 16846315731))) (node (node (lf 14026924173) (lf 107214061076526) (lf 14026924173) (lf 14026924173)) (node (lf 64325524299797) (lf 981879282806980652) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 1099000915631702052) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599003) (lf 1098959680723943444) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 113262784806990) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 864791188308672564) (lf 106115557187741) (lf 106115557187741)) (node (lf 794719) (lf 1004411581171810364) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 9002857874867945439268) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952419553314) (lf 1008892084880834588) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047094341) (lf 7896161339924160348238) (lf 7047094341) (lf 7047094341)) (node (lf 16040927463) (lf 1044956066809086015) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 891810587452309554) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342520455) (lf 107212853116956) (lf 909834882774548548) (lf 11342520455)) (node (lf 3154468903) (lf 864783494948585512) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056162730178) (lf 1098983321835044876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 1044912086343680012) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 7896071249239915102252) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 105014501244966) (lf 66526963769429) (lf 66526963769429)) (node (lf 139105067049149) (lf 909808494495481876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282651873428) (lf 1117010366271782998) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516151) (lf 1008922871206674484) (lf 516151) (lf 516151)) (node (lf 140752589668572) (lf 1004418178778546244) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326229) (lf 8560226089090658467876) (lf 3326229) (lf 3326229))) (node (node (lf 3825541159) (lf 8265096193911231774748) (lf 3825541159) (lf 3825541159)) (node (lf 12175328519691862294538) (lf 1008922872280514644) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835915945) (lf 6936714436824497684488) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162451) (lf 9002893911361545863218) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 891820483057057848) (lf 1138823)) (node (lf 1044928033423917192) (lf 6862963506918730334248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712269) (lf 860264503768612872) (lf 1712269) (lf 1712269)) (node (lf 2072805) (lf 7231970428395444469768) (lf 2072805) (lf 2072805))) (node (node (lf 1206980094170578948) (lf 864783498371137576) (lf 945864779305205830) (lf 1206980094170578948)) (node (lf 92487031301390908245950482) (lf 8265123222106065813544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 1004423673115541524) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 738671706507608084) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 927848737836482614) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 981879284283686956) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 1004410480989077554) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 7231889378995314442276) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 7084306414808068325404) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 9298113876334496874550) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1044957722384859206) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 8560226090190170095654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 7305793462074738245692) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 9150368779262130241576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297806) (lf 1044940126038065160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 945830694444744712) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301723143) (lf 878307491996762156) (lf 1044950569250914386) (lf 5301723143)) (node (lf 64325524299827) (lf 7895990184446622285868) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364932) (lf 1004411579561197604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200477940) (lf 6936777493816350752788) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107144219) (lf 954870336271843392) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 837765195719196718) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305045) (lf 122609103093816) (lf 15101305045) (lf 15101305045)) (node (lf 8658034785) (lf 891802890870915108) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414891845003001860) (lf 7895981168451274506268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 9298113881832055013440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 115461539430482) (lf 2007269) (lf 2007269)) (node (lf 3391803) (lf 8560172049193664806954) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 945859281747066940) (lf 4765048839)) (node (lf 103915460059301) (lf 8264961092519480180776) (lf 103915460059301) (lf 103915460059301)) (node (lf 63228026216531) (lf 1004410478438940684) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 747674509863337996) (lf 2007157) (lf 2007157))) (node (node (lf 114358739894408) (lf 878304193596047406) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 1135001672419278892) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 105014500982822) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 846758099712180244) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 963886881576763476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 102262098051124) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 122608163684412) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 882795692824231972) (lf 3326211) (lf 3326211))) (node (node (lf 96218610196615) (lf 7084387479601361141788) (lf 96218610196615) (lf 96218610196615)) (node (lf 7046995977) (lf 963883577471844430) (lf 7046995977) (lf 7046995977)) (node (lf 16040911047) (lf 1099005867393450088) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 990889780730855474) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520453) (lf 927848736091652124) (lf 8560226106682844512324) (lf 11342520453)) (node (lf 1071961176664260774) (lf 7896134297435675148328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 860278798225293332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 7674692288364302270476) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 9150449846254446313516) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398278219) (lf 1044940128051331110) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 9002956945263654748180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 117655261069364) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 990899682979577924) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 990882084149723172) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 8043744272225569259548) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504331) (lf 9298276022413756923988) (lf 14698504331) (lf 14698504331)) (node (lf 128108541542568) (lf 738665111585325064) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1098986069003108408) (lf 1204363)) (node (lf 32438747504683) (lf 7895981175048344272936) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810573) (lf 1004393985495842824) (lf 1810573) (lf 1810573)) (node (lf 1957999) (lf 8560136001704948105224) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258692) (lf 954870334661230632) (lf 1098987168514900038) (lf 1206988891270258692)) (node (lf 133603213631667) (lf 1008898683024703528) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 7674584206371291693076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1761431) (lf 107214598438966) (lf 1761431) (lf 1761431)) (node (lf 9224227824150619963546) (lf 9298167914032467279916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 1004418177570586674) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 765702102512386084) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 8043537106642709839900) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 864793390553235514) (lf 15369674949) (lf 15369674949)) (node (lf 1597603) (lf 111063492919370) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 1098969576328855590) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8560172059089269456956) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 864783491727261736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223439) (lf 1004384090159480844) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 7305577262904345001996) (lf 7852679219) (lf 7852679219))) (node (node (lf 1433743) (lf 981891932693938220) (lf 1098999263142838360) (lf 1433743)) (node (lf 33538930286629) (lf 9150368781461153497132) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002017000365523092) (lf 1004418176631062564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 7748434233061047418900) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 105564055928896) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 864786793483468846) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304989) (lf 14965997624) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 1044925280483213348) (lf 8657838145) (lf 8657838145))) (node (node (lf 774711505958748292) (lf 6862972507520915324956) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4765294601) (lf 8265123235300205346880) (lf 4765294601) (lf 4765294601)) (node (lf 16443547813) (lf 1098993770618060882) (lf 16443547813) (lf 16443547813)) (node (lf 3277117) (lf 9002902914162754109482) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 9003002003250161090620) (lf 13355835527)) (node (lf 12684992683) (lf 7896044225443127574568) (lf 12684992683) (lf 12684992683)) (node (lf 102158438020455122562727954) (lf 1004417075508805644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 7305676342096147333132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 927848737299611694) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 7896026213243641315372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1004410480183771174) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 7305793440084505690132) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 103914386186389) (lf 1008922877850550356) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 105560632983604) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843297) (lf 1044957721713770556) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707362447522) (lf 7822284264148849655836) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7047159817) (lf 1117005965339525198) (lf 7047159817) (lf 7047159817)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 846774592386596914) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033271307) (lf 1008913529384468508) (lf 9002956971651933814852) (lf 5033271307)) (node (lf 4362461229) (lf 9298086847040151207976) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610195) (lf 122605479067668) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 882782498684698636) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 107214866432052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11511056563710617616424) (lf 927836088755142700) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 104576584825608357357895706) (lf 882810541734133802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980353213) (lf 8560280123490093989908) (lf 16980353213) (lf 16980353213))) (node (node (lf 1269911) (lf 123158389456992) (lf 1269911) (lf 1269911)) (node (lf 8657575993) (lf 1135026961187029044) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 1098986074036666436) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 9003056033251550101540) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 8265123215508996046876) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712331) (lf 1008923971792142422) (lf 1712331) (lf 1712331)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 990889780731117618) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p26453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45928b7c39922dd44b60d0912ca27f181489f510f8ca6443a872c38b21c943ee1b690fa88d315642344a5b8a6a296a13bc37904ed07160d081c4837f06840df41c18342070221dc55d087508de0d282368477069411d4239834a08e2282c5590a090fee1cb83fa886b157421a44338aba10ca21cc55d08710b8e1bb82e285cf0ddc17342e986ee0ba2190c37506410c6e1ba831a86330dd418c41e38346078a0efc1a303bd07960d181e4847b069411e42a1834e0a82152c1a7054911de1cc847688e30e6423841dd834607721dac3950769137e2ad84de89bb156c26e44db8ab6136a170c37705c10b961bb82e48553069c15442a3834e0a8a153c1a7054d08fe0d2823e876f0e541db43b3872a0eca1d7c395075d0ec61ca83b088eb0e6423a44d78ab6135a26cc55b09b115be2ab856e8a1b156428645098ab21422283c5590a0d142e2ac850a8adb155c2b645718aae15c28b9c3952329011e2dd804688df0e642375157834a455a2cfc59f22e5466e2df9110a26f068489b50df8ab6437a87cc1a721f143ae1bb90ea84f307740f185d904f11db6405876d020546662c786748ffb205c3fe47ab907e1eaa756cead0cc5465e09f816a9d5b1f5441a4ea79d4e3ab28cac0650bbe0eda8c9c0c70186009a8c8c591003a07827c7c3770d1a04741724ef58a9e1cfc2b34ea99d5211fc24c84951dc13aa6754848d09123b8a754cef5094241ea239c39908e53a9e7538ea909423e3a753c48d09123a9a8c7c193065204d40ad518d829202ec0c851258e6e154c8c284510ffe200442c884f101a1fe4892817509a5462e2d785f8a31306548c3c81902b61dd63e78774a30b04e4364845109f9460e368831a8ad7153c2b5518189de139454743a180860e828bfceab1f16053c72b517d86ee0474170517b902220f641f883ca2f3153c0ca851f0acd45de2ea85f4a2eb3b94842848120fd3c067809089091642ea239c65308e53e6e1cc839309793e4e2ad867d22d21a4c26e4ead9d5a3e6c2458f92a0833b7482c848b208111ce07b8472808f011c13381c2a2e7164400e81e2863b0dd418e479b8f821e6a8b8c18b025145be0768474a2db45b4241847b1ead45b67b9848f1ea945ae6638cbf08f6330a8b4c05903c511be2ac855b08dd459e2ee85d90e510a5e0cf8296a2cb1b4418e5163873211ca8b0c11d05cd457e1ca85d3076541e68369073084641e28aec1a30baa077a18fc375063d456e1ba86d1063d456609f8170a2af1844048823ca2ab1cb432d86e2a2a702ac06c427b86f209ea1c1c3730705071e0d085bf038d08860ce807d0441454613b914f8c5e18ac2d0514d833a01f4112514ba296420c1e59066a2970f5c1df909c870f1d2c1c351498e2a1c2c35d51478e5e1b8a8a2c11f09b5450e1ba86470c960c828a0c17f025544fe0ce8081044944f60d08263225944ee33b864909711f5640587d4a27305fc09751378b82013c0e251358b7e19d2899c0e3006e0b4424690e122634374081512f90161db2896c047038d44ae2db86fb0ce904161c5815121ca0414894c7d70edf1f043b746d98b1a163c36c467d8bbe19f2893c0fb02b544962778566a2471d2c1c25121817e036288fc35d223b1d141c2511b8e660e0288cc7930ef91b2e36587410e51445e1ca855d0ab60eda88ac74b01d1444e04082228f3f211c3cf51118342012c0e2510f81ee11da16dc36f05b544362da81c2a217153c2b481592213203c883c84f0ee11b3608f812e8d971b3436585a0a20b02fc06d41c38342070a0f0c1a303c119f60d1867ca2070dcc3a48386a2030dcc1c346d3826e13fa21bc55d019610da234c6d308d2142287fc7cb102b205c40a50fd808a039c01350fb8d9204e418650f98ca603dc15246458c8a16843448678820b0af425080e1020943de2d381b6a1eb02342c985910b1a08fc3acc143004d1af642487588d731af438686b8a1e707f412181b4a1e3034c8144fa384de3e8a3aac7d50eaa1e14877c1fd036943b620a8e6ca1d71a5c09282e4a1d301ec04c50e7824e0642872c5a9007212841ce50e3891a038c08250e18b560b440dc50df8d2e049426d4777832a05f42b3877710b2203286ec7830ed7209c3b545738d5e1ac439440e98aae15ca073c0e901ce064221bc631086d436e1bc8278a193069c86450d98aba10da3efc8470fbd208e08e81908f27211c3c947f3823e06423a8c7510fe51d3e3a78822a1af1704867478b8f1621243d050d590921e2a13ac37904e9434e3c588490f291e264238788a1a30e4c1d0479790721e5a867c1a1038d0296052816ca19b046c08c8026870b0dcc1c24a5b8d9e0504284467d80ca078a03ac7b510b2212a037c06f00ea009a33bc67d0b0e19da528ca5105f20bac17b8a5a94a329445c782ed14e1294617782fb14a1432e865847b091e4062865d01b090640aa864c0eb0c960a927eec11d025d3f460d1801d0b22079279cc3bd07ae0f4c71541b5833206d2792c1a30b1e0a7c0f24f239e463c947e84f339e723ccc15582bf1e553cce7ee82ad1e8d3c967928f4f055a3f92791cf2305860aac15f8f329e4b0ac41638f249fa33c8c7e8500d81d6009c2cd82a69e47403415b82cd1e4540367a082b31fb53f4679a8fcb0576405279ccfd11e720acc80650c780ba01840c850c5808a044a861c1970701) (q (ReplayFast.packedGroup 6 0x4fc8b245fd8c9619e22fdc5fb0b0617f2917c10b0222009a231c46309b548b62db8674a42b18c490a522b85920af416d520fa41e056a914c7eb1025489e058835322b1489614a90faa44703ac1505221824a137290fc11f09b948762b3921ba24a1b8a8e1c731238548668c9827aa42f0e641cb8506a42b032c13d52118d0a0b6a1f8c3f12421455e8ab87e8a42705140c852118e161c3c285818121b1483e3b987baa41b14dc2b747718a421dc2905c22921b5482614982e4a40f0604285520383aa09dc13a871d240548160ea827b2407061c17351cd8bbe01941da51a1869a47325c3c0cb2341029e0538b86845b08b418f5201a24a159a264c18101b505f63ee81370d8a05f426484fca3ff047409651fd896a43428fdc0bb01b147e602091e58b76433a8ecc801101d2d860398027027604240b54b2f826a479256ac13b027a009a526c1430321029e0538b61051e0a341438a4d15aa2cbc05791d8a3cb0cdc8f251f780da009a8fac13f22b547ce313842c8c9b193439451f18096071a8f7c04b219d47b63e588150ad547a609f91e8a3d714843988568a39b0e14113870b0e1e0c7c0c091cca3d3089c8e68717063d479e09a91e58d8e0c3a053c0a70705477e3078238a3bb16f48684e6184a239823f9c55b0fe5476e41987c4a3a31f6c40951bd821a04240135195843e0c3a8abc7fb09a92e260a091bc814f2e1c05380ad23ba029c1ac8ad5232a02b414091da88d71c2c387850b0a12455c235919321b5243e3a1853d0add029e5c3890f15aa0a345b080a722012e0e13a827b0c5608f2053c90f15aa029c3a2828d16c12df63c387d696b301e44e9d1d51223061c094490f814e0d6c8ef8b868d8702e421740a79712274c8e88b8316b22b541b48367014e2e1a360c6d70a19029e22283230a420dcc39881950ad2204440788130f5620cc41586e50dce1c1438386c30d8a1b0431c8b7d050215640a58b2f017e064408a85a306f6244448785e50ef61ebc05391e384f62d463879100814f46540f381c903aa2d4418282dc8143029c050802696b32d645c351e189ce0e94342811709a92d664e98b8923a22e0c5ac91df815e47765b09195050e476e59791d9817e475603c80d496b346541a68b5923aa02bc8ebc07901b9475636385210e620654191843d2385474e08e82e4a3a32e1c8e8838706d147461c38b61089a02bc06c80bf050e2cba8e7c0110549473611390daa3971dd442a44ff827213fa8e4c0bf22a5471e02c81e0a38b102c86c51c3a26615a28e0c5d503c107062dd81c0a37f050428551a78d8a13fa8caca4d170e469c8ca51bd87e2142a8ddc6fb098146565c38a4d232a2e228dcc0b1236f043c0b651b582961b5c28551958e5e0a2c147828515aa2d8459780bf015e0d6406c89d3087a11345c18521032a46542b451b3818203628d8c0bf21b546be02081c4a21344240ae51ad8c420e9421751ab80ae1d343e851a98082442a8d3c28f05162d841ad8ad4a34b0e941f0511b889a446a8d1c1370d8a114427e51a18c62436a8cfc0410b7607128cec5d522d14656407883306460d345ac918d8d8e1b928c2c44d01d145d63a887d2a2c30d341535151830e04ba899c6e5224b20cc407438786e60e1a88dc53f0ae1444e3cd8778a21716d40e250f790362032879c17d103d438636286d2a18701040df500d861e1ef440c4f9381ee194c1534861801a006408947778a9e1dda13cc1a304f1217e340912490bb0ddc8b0485b86f2454242cc1952215215e0d18f92909f3aa48ba484d834e4032424c5592319211e2a89184907f0dac88d4839833244ca082c039020920b630291128da715443694817806e4382405c19921ed20162d390f2836306640d84225833a0892111c19d044515a62a7856885bb0dbc16e41d38336074a0e7c19b039d07460cd81d0839b066c0e643ed871e0fb2185c36d061506de0cc81b6836706640d941b9833206e214dc19f05350a660cf82988f9f0dac861438186d60e021cec38b073911761c8845c88c30e4423044ff8aa213fa216c55508591d5e3e787568f9b1f3c3e647bd8f9e1ef23d6c7cf0f5905f640b817c8ee7205c3b947ed902e1fb23eec81710091f0640b87dc80171f0400547878f821e1a3b2c7c10ec91e963e087a48ea7202c3a9476390161d8a415c82d10551fae41687ea8fb720b43ed47a7907e1e9a3fdc83f0ff51f6641f87d89067213c4264801909e20023dbc84f0f6d206e42c881a8fff21643ff47f790b21fda3f3c8590fcd1ed642c87b48f5321643d44827904e20ca404c82710111efe41387be8f67209c3d947e190721f823afc8390ebd1ec642487b08f3b21243ce477b908e1dea3a6c8470e991fbe42387ee8e132184384482590b61c2240fc85f0e11207642e87089037215c3844607904a181a2c0c81d0b011dee40d85808ef3207c2c0417d8ef205f23abc77b02f9002e3ab800a8ea71d4c005474d8e9a002a3b8c1950a9e15a4407884f0ee204d40ad884d0d8e1b8c40688590f6a0af4186c36d06190c3e1b6830e89fb154427e44d38aa6134a268c55309a113562a984d4885f155421743eb871e0faa1f7c38f07dd0fa61c783e888bf0e4422f45678a9e159a2b1c54f0ac515962a785649deb065c77a518386ea460a1d0c393074145a60d19168a28b156c8a2516586ea) (ReplayFast.packedGroup 6 0x4a9493e82bb1a324aa61de8d26a54f0aec68a528586ea0ddc1bc81dd03be006494252a586ea0ddc1bc82a30542163c00c81e4a5470dd41bb8d7f250634526ccc37506ee34649418d98a543021c11f529f80fa026294bc37506f24a363088091047d4a1e30283eca50b163c154527f8b560aec0db421781c20ae410b527d86ee0de48f2c5df00ca07926e3d1e524fa372c34f8dc6a4fb1a8c3508dd4a3cb34f46a1869d1a8d477e2c6801703c933e602d83b499bb020430283ee99af1f541ce4cd38f0a1d8c04e4cd182d6106c0b74ca186ea0ddc07b8653055131de0d88c458f020262405c37506f2202a3d1c04f0edb170486841bd86ea0de48ef407186ea0ddc3b680711942334401487a323ca06f493e8c45006a00c466e8c772446335c66982b123fa33e293ec071250232828f2ccd1005201c48f28ca099b7058c1b047a38f4633440148071194216ec867826524fe336a3d1c37506ee0dcc5aa927d0f46488c66947a399a200a40388ca10b76433c12d82650f453346668927d80e232841ba837324fa4a141328362a50b49f40388ca12502311463b837503060dcc66d816b029e33ac1ba8377250949f663b807119420dd41bb8cf719b649f4942c2cf056a33e466992838c960a8a93ec07119424a046228c7719ee336c0a7818302d60dcc93e89c699ef4a041ba818306e6099437f8cf6a4fb01c4650928118ee060c1bc8cdb24fa05ac4de828713a14a062dd8267225949f60388ca106ea053c194833f188a099c5624ce586522d6a668c0711942012c8f28ce519f20ddc1ba922319a601c4650837324fa33441328cdb056e0c245aa927f86fa335a93ec07104b63282679c07d013933960388ca1009616fc8678267188a096c668807d19ca090404c4ce580e2328402585bf219e09041bb83752446334c0c183730eb61e4c93e8cdb04b6099c6688c45061244fc1108ce5080e33cc0b88155138a275c143833d0c36283293ec0711942012c93dc5bf24eb099486747818ebe1e02038d27519a649f403850dd8b6219e267bc16d06c133be0b5814f19d7271c4e2832b13a933a637f83649017021c11b4431806e085e08190dd101501c60d4876d19ae01c466e8ce9014e33ac2188cf7042e1a7c94b4b25806e2c92675ccd7031233bc09686a1096a33e2674c1890e261c8403b8431025a12d435b44318b66062494640778e261c8435d4071831204b43b681e7007616b40db87830f661df43f7927519a6335c389872119de01c467c86b70d42029a038c76d031204bc038807719de335c67480a70d4633dc2d88ceb0cf2163c2184ceb88f212b467584eb0c86039422e4ce98eda0624097807100ee335c0f383750e261c841b9869b0d760c142d885ef06fa336c93d843099c3043c1b2443199de062438d81830e420f341dd8ce919c20ed41d984db08621924076916f0cf6044c29a850aa4f316f48fe52758eda079c1ba837705460a8487c92230c96037c6758c7719f2123416880370b562c9689881b68edb1db4650927f06ee4a0c1b98b4f14760de4592476da5060ddc1bc837324f21db23d1ccdb061233423b6d28519a644dc66e928319f24a0463b92870072128493a863f052e1db43d1528586ea0ddc15182a10b0e00440e25275a4ea0af4669528199f20dd41bb9223250a4a04669529d896a4a6e02690d0a4f349e45a78a3b164b0a0c59252998b1e462a94bccf9252b16f41d052938df60d8a943c37506ee037c07082a119a54a0e94387130e424a0c35b528da1a24a240268128a51316cc1d0528399ae4a2465081f925164a0c94381890e261c8467786bb025e16c49468a490ade12cc1d08a4319ba11f46758529252319248b7528d99de4a0c946928f89da290a946d2872506043c33784b31322293c2908cf2a5170624096528983124a2c8cd85bf25114a2e9419285250e062438987210d6a16d4944c1c5008204a2943d28306e6029c66b82f305ea28fa942ccf9009607142da8cf7250a029c34f8cd6a50b1c4c39086b4a50749d4669927f194249e467c92818562335a93fd27519a649f61568cd6a4f7043c3378364a4f349d4669919b18ee0abc66b5277808216fc0e2527586ea0ddc15182a12446161c325801118ee071467c82d1194149ce1bb837924e301640ee526f867a20fa936c36d0d8e206a935c32b022e1a1414a82eb05b620fc3d487c28ca32df40da446d8b1e0ecc2364277834a068c13b446d88da137a326c6510c99482e0139193241549a634084eb0d49499e3b38102a4cb053c77d51f3817247ca90dc5130d8a1cc40ca91eb068e486a931c0ad02e149860a586d70a11497e3a0866f0d6d4876398921ca4bb1d1c35b525b817602f4013453b8a7649663a3856ea4af04f409d91f780e647da92ac1350d8e0c32929c7472419479e1a4821f23cd49463d587b8a49f1edc41247798f0e1de2926d1250dcd385670a820703f63cfa70ace1503fa37b287ec087034a43f2925c5f304352f7e2228bdea213065409b85152212159a924c5e7153d491e289852113712aa62f38aa8980b13cc2738bfb0a263012922c12509bd490e36291c2a4831a0435340f581ea03c40c8523f86ea04fc0c8523d827e0c7a91dc10f02552f762208bdca47302b406e4bdf887e2f7a908c117242148de9118f22a46b021c919c60f047547d61ab91f4a463))) (q (ReplayFast.packedGroup 6 0x2f3c2ab8be308264a8621f8db2a527156c2ac85130a3a2f8293ec55b0ab22f942888bfc93fb2ff428a89fca48b156c2ac85130a4227da8edc4a10916375c2378dbc97af105c8ea4bd59b66155c2ad855d17ae2f542208bfe97af36cc222855b0aba10fc5eb5175832e1cfc3628513067a49bc8ed86e2a2df062c0974c19983231b28aec0ed08ed44c62ad855901be038c0708c63189a194c23b50e38ab61564871446f8c9211ba871c0ed08e136fe1cc910e9b631bfc62dc1670a95311e62d9173188d36961328d958b7647ba60cc55b0aba0f5c1de8c1918b6364602d83b09b1b37146e883d31af115063a185410add362628989ec9b0b265c89189a09aef143c289850913c135c6183823c9adb181403e824b07de1f943b280989ad70b3412a81b89abb0b3c0a790e29a331b3c2824cf780fe0262286c1410a19333634b9244998b08ac0a38318997b039415982990f1606e265cd175073932d60f481b4994b43543bf4c9d86ea0dcc949478b8f3e1df2205c40b0efa06dc2bc8575052e1e2c0e7440b8f121e7c2054c9985b234ba647ccff04de01c2643c0e50c86117a63cc26f105931ce1ba8373158a2b1c19489aa98df32d40384c5398b206e2627c6f9188316dc33d48458f9a211261ec30904de2c9a614c16304d20d82595c76f0205102e0e7857d052d10262048c29188232841ba837706f20dcc15092230546007c2ca864b047e3294595840b04d20d8a205ccbd196231cc24583750e4e0de41b9826906c205a452d8cc5097e102c65c84f717462d1410f8b0296570dd42ca8379047e32946668cbd196231cc2458071195a0b3c137837506f20dcc5958b27165212fc19583291662151c4de4c2999c2102461e8c28901709644054c3d99ae4a0461e8c4e98931e240e84c3d86ea0dcc61e826519ee0d8a61ecc3d05924ad4624807106f20dcc629826f06fa2ca2630c76b0fa64392614cccd250231ba204c293081216b42d592a28813335c2048c791ad6102466b8c79187a3284630803b191e30a263ccc791942321c24584a119c236fa643c03b191e3574647803b190e0dd41bb82c51a31323e0f4807098f30dd41bb82a31942323c6708c9d0912165464c8c79007601c40f482431a4d35ae6708c6e9abb0b440db87850faa4392693cc59036934669418d4698530b4461481b69a1b16bc2f94ce186ea0ddc941440999ae31542048c82985312340719130881310246148cfe881301c40f48037052632846b68ce1048206d43c188270f0a44bc3be87ef0f26038c0cd826f105a359c68682d1091a18f4871866508be146c2048d769a1b0a4c9514ce1901633fc12188392545335e1ba8377244532d60f481b699330dd41bc92a0990f31640db4c778912198a635c69f0cc53176245839c98b3335c3c24c2986ea0de430792a083bf01fc27b83ee80e301c420e8071031a3382038ccb500e231640ef824123be30a41218c489853094465a4c1798aa092c67f41df982e317460b8cb503be169c038927d06ee0de43c287d518d60e7461483cf077a01646c281e50b1e11e4038927d0e36060c1ff84130a163644241849d1b1245bc6434c6b80e2077c93e8d63078e35c262cc1df00e249f46358c591ac531ae0ef807124fa0f3c1de84171b09317665a81df0b4e06a48ae80711a3206e260bc07103be32d4019803b24fa305c6b18c5518b3105c1e18d6a982f01c40ef8cb5006649f420e840f18b20f0c62e41df98d6305c0ef4c6ba2ba01c46a18cb5055a4a9260bccb522ba00ec0198d7b083a31aa0efcc1700e2077c93981e722ba49f46ca8cb5036231dc635841d082e35ec1dc8db098ef457463b8d0d00fa32d40198c17188931de60b807106ee0de40ef805903ca16348ae8d4324e6079c65a837523be097c11f82611aba01ec63582bf006631da61bc7630131305e8ae8071196a09041218c9883bf4574038927d186e077c20e8417257e35ea0efd15d186e305c8ae8c6b1a4e30dc0ef85ff255e34343028da5080636346bd52af9a4e32d4016837506f208fc03d81fb250b31140da4d27996a45740388241049632668ef8d0c982f4574038927d1b2a32d40d492af081e0f146d841dfa2ba31ac65a8c37005a06a4038837706f2305c0da81b903ce34640ef92850b72163c69382bb05660ae464c8dd4982f4574038927d1b2a1df43ef8d8d1af6103c2018db11b4a108c03f83ec8057305c017802b18a9305e6128035182d32d68ae8071196a4ac4962841d256635ea962c41d19614ac6962807125624b1e0c680d4a58b32d40c68cb119c3103c06c4cb5a2ba01c493e8ce1256232d2670d15d00e249f46c68ce0a58719248b152c1841a04ba8aec07106ee0de48ae820d25793636038927d077e0f546c652bf877e0f446c252bd831204ba95dc07d00fe33fc94b8d66a5731814889913ea56749f46b192b125654ade3c9822498530ef41eb8c28a54b4a9469351df86ea0ddc1bc823923be08da95ac25b03794ace1e58c24a563082493952afa55e169c2d28cb0a55f35ec2d68cc8972b0bc45ca52ad8d6a4aae34f80a6a553165433a4d19a54a34646588d15055a34ba68cd27d1a3232d666483bd1969366632480ed095a458a68cd27d1a3236641568d43077a34ca670cc37077a30a264cc37506e607f46ae8c990df6338433d4d99a54a49f49548d989a33) (q (ReplayFast.packedGroup 6 0x61438c87110e3e1d446ce8da11ad2169401a839d0fa21f5c3f787610afe1e6c68e864b0ed60c7c3f1c6bb22551e6e2568d9d0722368423c855b0aba039422e800b098a01441d88d828ec31fbc3c9839100fa06743b0876b1a3a0394321845d00161dec26280510b86445c6c147618e320614183831f229a36941258cba8ea31c640c286050ec235bc27b81df0fca1f8c3cd8751190e345c3b58307063e45346d2824b19651d8630285a5006a0e743e887d70f261f7c3c381df0ec21dac68f8809100a32fa404d1f11b4a09046a98309227d1dae325876981d60a9a3b0c719030a0c1c18f914d1b4a092c65f47559a020f4c6844525895a12d423c8095001206142ac87550ebe32cc6638cbf1976169401a839d09ee01fc3e887d70fa61fbc3b28809190e329c32580eb054e0c440b88caf02aa0274292834513991d7e12d91f08eab12b425a84790012169c01982510ebe097c6c687610eaa0e723b0c5570ab615646b98d6f1ad213dc58a84e716191d7e23c84b5095a094404a87190e22155c2ad81850ab205c43af8d731ade35a46bc8d4d09ee05544fb89ff248a19bc4e68a05070a0cf46bb475f8066169c1ce85618066169c3eb87650f0e06d40ff8cf71a6d1336352883d1039128e27b89e7074a27da238c5590aba108c27b89e686ab45ec355426384c627f2086c05b222d0416254846e816f156c2ae8d908013002463681051b9202dc61c4105883a35f2004c4cd1b4e00240828dd106aa35f4238846f1b7a13dc24185590aae2f9c08684e71b9111c61aa8d7d006a13346d381051ba201fc1c7810d0ab6156423c84711b7a0e6488784ad1a52326c6e4819f01c2054407f87670e9a02dc1d58d9688e30d546be84a302190d56086818b0ab615741aa84a9096a36f46e4812b098a36446cb4355820a37442db84cd1b4e11bc6de83552536326a1aac095030a156407c815102da13dc24389ec820b04141aa8c9b08e21584627864b1a520abc6a245618ac20432238c35519361be408684710ac312942b04471806213346d3807f0aae15642a591db029a041c3b4875f012d0d5608684b321c636f4627858f06a900266eb80091ba211c43b088170ed6351240bd0e31b7a10646be8489102e332c2d58033073a00cc2d590e31b7a18f42ab85590fae1f4c3c388270372199412a86db18b6357a40bd0e31b7a18f42668da700fe155c2ac85bb083235f401a85a909120e743eb87d30eca209c33286db0a9605348f7824101391dae16382c313951d86238810d0962129c6be85619b7a128e6e484c5016e365a238cdd70ab6156464d80310ec211c42b08399221e128c5ea8d291afa038459590e48ac3375c2388419097911c664d803108e236f440b876b0fa6158240bc0e30ec200c42ab855901fe35740a68d5f0dfe152a238c7610ab615641cc910f08e234a406f82bd0832040c6308d7c8ec312840824561a1ca041620c8d7c8013375c2668da700fe36cc08285611936054424f809d0ec21d943b1876b0fae1e1407f8009102d15866d98105099a369c6eb807f0ac235f42d4849b073a1f5c3b28787013a05546af8da5199606e41638d449b6700c401a8c9b0ac235f2082c2411bae156c2ac81050ac236cc6de80ed08ee161c8f791dc9b67375c6be849b0b520e743e887ef0fbe13346d3807f021a18f427b83eb08be321c06f8d291b660e946cb4db38316156c38f855d22e60ebc173858f054915862668da7021a43cc6de84f70e22155c38f85591b921acc2b084eb181115862b0840f1b6549162ab855913fe13a450150f38956438a082c241193604146be85b921e647761288cca820b127c0a8810521ca34a43eb89eb0ede36f407180fea1e7013c867481780620544872849f020e205c6be82cf199616e46af804f24e930e61dd8d9696572cac3eb4c018aae15644fa8bed0a2a2fca308c5590aba024430883fa97731bf42a549cb9772357a266c3ff080636cc6be83b9139510a626684cb085610a48794bd58ab6156488784a71a520af464d40b78ab615741ea83b100b630e205ac0b5016e1d325b9c83d0d5527f62df912c93d7156c2ac8dbe9397365c2ad85590aba0ebc1d8858d002e0fea338c03b1a4d0d562ad855d1b9213141d78d96838f062c258812c821b2f540868d450aae156c2ac8dd113d6326c0e38bf906aa27e40a8851b02a631b46018d5f0c2e44f45ba82c519950d56086818506a9071e0868185038e0d5605691b6838f04344f59171193637444fe8d4503161c7c4e582c105920b141578d5f1bae332c69486710cd646bc02081c704120d5417382a293d737446a2855b0ab2043c4f589fd13962dcc6eb866f1b92300428a84f317f5300627989fa96e71c6438886571801272e2ad855916e614544e549fda48a156c2ac89fc93d735142ab855b13d62dd2600c701058e2ee66d28cca93d71c442ab855b0e3e1aec60082f922022ee2086c5570ab615644f58bd51ba204345fc91dd21c636f427b84831b4e100c6be51dd993645c424f849d1bae4a546be410d9ba2156c2ac85110a3e27dc056855b1ba214442ac851f13ee06140b690e3021a36f424184851afa47746eb4bd588262f524f5d2a50ab2156c5f0855717c606146e8851513d64a849578da709ee36f4871841702d94abe1ff92a18ab6155c5f1855d25422f3a952c55b0aba) (ReplayFast.packedGroup 6 0x307a3b0c55b0aba1d825eac19d048a31e25e7c08704751f8e388871f0fc52ee65dc82ad057e344a5dccd2d056634425cdc4c517f52cae25690e2941b306462b4a0583fa00223a8c48f001230fc3a8841d190902262ac855d01120fea4fec3c7077a35ca4fbc16306d127864f08a0c93eb123c4fa92811832315c2078c5e93eb10f40c7928101b1123e00583ff091d093612689f382aa02724f6c4a508dd17062e0804b23f927866068515182527660198009001615642ae825112ba1e143b1860d21d20fea4e5c14d013926e62ab85591b61257601985a704a243ba3b6c4b10ed925660b385570ab212cc5dc49558c1e08f240bc3d7077a0f3c6c380b7185d201625390e28ec3171c2e28755994645cc65b469d8c9612cc627400b8016104c247c095031e0362005c0090016123c3aa45618ac22faa247c48f001115865f8851513e5123e2078c8d0786322405b83dd1835002e005848f0ac21d8434e90f300121c4438f86b3100a43cc40b84f707be0f1c61880b71b15205e2ab855b0ab23024404c4e717f520162ab85590aba36e427b8c0917b610fc40b469d891e002c2b0876121e60024402869d1011205e2078dac901300248b780b71b1e103c1e18dac900b155c2ad85591b9a370427b84f309d62fe2330c6611b9a1a8c6a44761801236841ef83c7185a02dc6c1475f8ab615742e385c519ce45cc6c146138ab615742e385c519be45cc6b24561891e002c00487110ab61c7c2ae86b30ac235a46c08d7309221a74309875f09ee35bc1e386071aca163c1d7475f99be062c2ad871f0ab22fac4bd84b7221e345c1748b9b05b234c2309cd730ab615748b983c71ac9158638f800b0e221acc24780090c261584330c69f0d3a34fa31dc55b0aba33c48b98d8e8c27184c00446258ab6157467d91731b3515862b0861387a63732303c55b0ab245722b0c0350b4a1c6438885570ab2126c1ce87d3104e158425b8beb17e2144c28a866117ee27cc31d863f0c7a1c041ab87691a3d158624d85a50ab615641cc910f01da11dc31d85870cc2198c36e86070ac20aec1e98d228c0f47bc1e982651aad15861e98cc28a4b0f4c6e2448f8012116e6e283df078e30d405b8d9288b30134216c5b921a10fbe2dd825b23dd01462ad855d0b8e1714014ccf522e6364a005c009005211bc292879b001636ec6bc8051076311f46e24051812a00a400485250f3610b40058d79006a16942378dbb00fe06142ac839d0fa21f7c3f7805107de321c3028d251a161dac3af831116da331c0b88d5b0ac20d0c4f64051891e16dc00485a508de36ec1c7855b0aba0ec44ab8bcf12aa0f9c02880e508b634943bd864b0b8619ec30985a080a300243a68051077a364a1d8c4590e9a01446c984c51b890146028855b0aba0ec2247c199033a331c3af8d0a8017002c24784f9890611ec6b9448f88de025e6b7848f1b71002e216807f08de002c27b8d6f0b4a00d41ce87d70eca025c04e814d02aa146c6a986fb1801025e12091f1012d0eb6307861c801710b403f846f001635bc2d28035073a1f443eb87df0eca0fbc30284f91a0a02743af809784a232fa005c095085a06142ac8097001605c46a6815513d9002e2ac855b17c225642ae8bd10b6e01fc1c78da50df632cc33d80330b1e192c68b87e501ca1fd40058051075a445c6b24097885a01fc2d28035073a1f5c3b2809709f3155c2ac8be7029a05543b085211802090437d91f104a232ba216c46f012a36746d18d690b4a00d4241839d0fa21fbc2db8421085a321c68e864b0cf61bec40281551aa110b621e8da308de367424180350b4a0e743e883910aae156c2ae84f910122f8c5e9895d08ae116405a88171b0617141d6877b0e9a189403e842d0fda181a40bc55b0aba0ec402d83d7185920266d185b7012a06142898515100a27d40b88da519762dc433d864b1a3a0ab469b4805812a061430d86fb23e205c46a88cbb04aa26d23cdc5bd25351d862ab85590ec22f9c58185210c362fb23b0c5570ab2147c2918b150c36302a292c46f012a06142ac8c97191605b464884f70ec214944f647619916325c2378c9109ee155c2ac815519021d845f385210df62fb23b0c46f192214962418c850b7a0e848b84029812a00240c284790a4a325c645816d00fe00a43b084a9190a169401a839d0fa21f5c3b28787013a0554640879b04be099463d880518e91d8664b8095030a05b42ac8c9109ee20243b08c75102e32040aa89cd057e31fa40bc03304be35b463d48098aae15644dc8b1502aa491c64086fb16311d8638c8711030a1564132825b19020c7c1c2815513b2278419289cc805314946458009102e1f4464b8095030a05b400489cb0df609042db847906ce1d84648802918fa0c441238c7a805313dc1208c870fe21f840ef85771012433c014804f073a321240bc8171397094c6404817848202540c2816d19161e6c64b480984a231d23f2c4f7190d1e6e37d87ef0fbe11e41b38761192213dc0ef8c870c0a31f41888c7a8ec312a43aacc850ea30f4c64a4525801211e425a84ad0a4a1d5403e819d0ea237146dd8da31af20e4430285a5006a0e743e887d70f261fbc3b0876b1a4a0394321845d00161dec26280510b86445c6c947618e320614183831f229a36941258cc68ea3002423c84b5095a14943aa807d033a)))) (q (q (ReplayFast.packedGroup 6 0x2f6c05f8632813f1a0c355409b8d062dca000c09f0002026a6dec05b22bd36ce8bd856a9b6302b406a4da7817e09d26d0c813105618e26cecaa5051a29c26bbcd77144926a64d482871361365e0c080d49b1b016c1d94d7d8c6231826bbc5e7144d35c602581be997b190c65e4d6d871e4ae26b4c277241531ae2d18c6a849b01f41264c5d807231726afc5132485085e01b82168dcf1cbc373485f89d2217a3b8c3310ee12dee0ca8b7a909316b442445ff806e17fa6aec0350739356e949927c9aa30d4c8f44d4d888246b20ecc5192345048e09181d8893311e424c4d45866e4952694c19523d52e262998b88905b067441647cf8e7e1f3a63dc04118f50fc622383f09a3b098491a4d0981f227d2682c4ad2521296e2ac8a5a9a073f041378f969a03093c1218fae99f7060406c4ced849e090c7d54ce78b5a12744244ce39c2a07e41028df899bf2e0c11b4cd582ce044a665c0e70225326e01f9278991b1a5c91045d18b9e17443944c8b8d060b6a643c0870106436a63dc20f221931e62c885890be531b663683d1078a419a636ce2b07723892236c17f02d9048600c812108d931862eb83b298bf017c0c841d983b20b9a61fc2031c2930e661c8ec105663a8261cc2cb056a3cba616cc5f185a30fc1e58c38985b317c6168e230786389a62fcc61187e317c61c4c61985a388262fcc3f07ba418a61ccc3920ed30fe1e88c3e98b70ef41e78f5e98b3316415c82d11ff5316677982bb1d79314e62982bb05723baa629cebb05a23fda623cc4720120b447614c4785760ae47814c3f87ae0efc84a4c3987ba0f148354c2d985a38d41de8e28985b0f3c1dc8e2e9857083c8d44c1980e207b40f58d4298274a3c5244bfba2ce431c0f14bdb8aba03040c84b7b8a2a159a1fec4e907f915c614a82d286b70d6c88e43f18a520fc42b84b778e9615ba424c03b18a518ee043823c894721248fb8559242512662408499092e36042378d6e88e306540ad43fd8e6e4902005c00b030a178c5bb810516f618ec6338db9091e03e420c816d0bc6123c6e281510ab615642ae847107fa128c6d044719b5a11c42018da097031bec1b44b7b883a2dde4fe800a9657038c0708d1e93f32a042748a848fc7156c2ac87798c9211da3afc64b0ce91d5653a8a8508862a1a2ffc2c5036d02263bd85ff011118ee1e3800a8c6f146c4fc4457877a002a0edc493090e36e2086c55b0aba1d52005c00b17f60f7c31d40fda23244fa005c0b7021a32dc2d380fd1b0e178c20b8413081e0ffc5ed8d931aca002c018895d093a3162086c0b70fc503f605b81db1a9e18dc2f18ce30ebe04342c68051186232dc2d380fd03fa093c5ed80891b06115c3a882cb1701115e1c781990ab615642ae8b2b1832304c5b48b7716f606cc1f384570ef1304e15f8bf683b702dc31b85e319c61d7c086858d0ab230c465b81fd1826123c3a88bdb165625640448c191b26360c27b8a9916f6076c8648bf7055a30aa609c0b70ebe338c6188cb718722e0631b85570aba2da44ecc43f170103f6086858f0bc6169c4ec8c13059600dc12a814f03721e1489780fc9827156c2ac80df01c611dc60c475f821a16443128c13016e1d7a609c55b0ab218f431f8c19221e30aa3afc7e3196e066467180590c4a168c08685930b22163c2c680510bc630b461f848f0ea207f45ed803f0c0e304c0448c191b060e443bd86051a06021c01380df01d61d7c6154c3f8fc632dc31287110e3e178c16892ad17ed30b62d1877d185a00dc16881b703fe2fda616c8310efa168c08685830bc61d440fe803f182606dc01d8d6517ee1a7c331847921a1304e1638bf68fc7338c0868583041246ba086c7110e3e178c0868ce317ee1f8c65b89f51862189435a82c925551f8e3f18c2b17ee04342f18c1318720b1c3a88625188e35941e9863a98271f8c6158bf7021a1c4438f85e3187e359461687511826311e388871f0b7a12d435d85fc987f2fdc0ff85a7007606dc3c287d50076169c3f18c2b13d630641ce847d0c7530b63f18c2b13d630645fb803703fe169c0db8785225e18ec606c0e30902040a3f1c10d19c601640c5871f05260b9403c81e28ebf18446c1838f0526067c043875f04ba1d863cf819f0ef60a642ff8d708ebf021c3088d83071e1c640c28d4f063a093c0d9877d0ef617fc2e3c2610479170e54f843f14f901462e385c500a230ac3af8bf680a3178c2e185c70b8a30b45fd810d187e27d43b0805117ee303415f86251a9e192c3f14c3f8b8e17146168bfb00a2338c61c8761186218941648bf698730b145fb4c31841249da617cc2f13e91d7e02885e3055a0abc3af4c2f81f204aa616c3df185930ae2ad855d185530b62e285c70c75303602885e3058e0b243afc9f50ec1184e337836888bf00dc08140518b8a171c2f1863b183e123c5ed8c2d1832117c23d847d00a2106c309445f8b8e17146168c1917ee178c60f89f50ec207fc3a8848f17b6011431d85750afa0f4c30984050ebe49e43128c0d106220dc3f78787036e000c22f84f708360142616c5e3183e1d442e385c50c7643cc1e986129857346c8b98cd4983f062c60dc0f9025930662ad855d19da45cc6c54c13a55a1892606c5750afa31aa5fdc55b0aba30ac8b98c1e97ef156c2ae8d3522e633625edc55b0aba311a100c1ed0402) (q (ReplayFast.packedGroup 6 0x472e2948504a1d704946be8ccd0ca643aa6bec62b0c5e18c438e8d7d0766369c1748017053e08f2269c685022e1c5c38e87fb0f56134a797c2bd1e5d45765138a1f22ba1c0c275909c963b472c58e84e71625472e27984eb161d46fe8df84eb09c62c228dfcb0109e22c4a8d2cb0f09da2c028c4cf63077e3d628c3c7030cba1aa2232cccd073211948a747038bce17ac5124655834a068c6d344d389a6484422782930ca91ab623291448d531ab438186a899c71bf433b4889910e22248a74c3f987e338a8abc3a3074a487c5774fc1887a158a382c811101e20f441986a70e0a4552751c43f09da065428f8ea29783022c11d4a9997822a641218fc09f6742c483a83bd21253eae05c8f13822e3c4a7cbc6c5026e3dfe3718f71a396056a7b7c65f014d3cc61f291f29e5748048c64f13874a1a148ab4f0f867a3bca6ffc1fd03d237fa784cf091ede07a47cb4f0983fa07cc7844207840e07c40fd8f0e8a6b14d48df4ea3a30e159274fcfc107ae3eca694c7370cb634a21a4cb510691396608b84d28dcf0d0c3734d298a4234a41a3924c8dcf196c3734c5ba31215a2623cc471d46316c7bf4c5998b23dc474f82bd1e55391e7898e4704863962789c251048e3c4a6fac2471c95316e15e82d11e612bf622292ce86932bf487780bf0e1e316c8d2858306922bf487786311b1a37d42d785b70e1e187c38e9221051229f454f85c3032e1cfc93c8a91074a139c2b58811101a1fec3f3842f02f643fc3408faaa44346942c1834915fa43bc3188d8d1bea01a42dd8a2515fe2c6c0cb873f087e49e458883a509ce15ac40887d907c208140fe8f36a34b160c1a48afd21de18c46c680bf1bea16ec2d7870f14de2eac8d28c5b1789469693c8bbb074a139c7b081fd2139455e8ab842ea1a7093c1298e5295332a647b75009882615ba6fac5af0b6e1c3c38e86b51bea0a3457e90ef0c620a3c50d8441017e1c3c30f8ebd2562316c5114df595fa43bc31883491bea0a2c53380690b5e16dc2c1870f0c3e1c746c6927914d61f047d5c6b51b391f0622087350bce13ac31c87c1234937d62d785b70e1e1c7435a8aeb088228642f485831b1a01a430f8ebd0e6a18e441487d924f245ec57784eb07c1316e923841f0add2f0654c82431f720ef47d94afd80f20d2255dc445157618c42208afc9533316c7a943499f560d24910925525a62f041448a9f032e18c405f87170b86434c4d1833f01b6185c20b83ff08262a9c6cb850b1abe2a625e0c5af0b6e1c3c38e86b5244249549698a2506922c8417e863115fe402458d43499f5648849698a6f24aa18c45d58af5178a10fc2d785bb17822f1438b90d313c6185c20b83ff082606541a44bc1a5aa081c0fe8df48693365c2858bcd17820d246af52219f56488414692d324aa18c41478a1b1446110c2d785b70e1e187c38e92b10d6a3af2910cfab0b5e16dc387871d0d66488296acf6f03f638d2958c5e7032e4ac2910d2d324aa18c430f90d325ae0a2c6ce922114da265c2f392d4a5af286475e8aeb15e626c42f4844125ab13cc0ca8da0a5a716ec2d7821aa5a31cec2b5520b8e76158a751cc471d45314e629920a9d6b3ad41218ea4a59f179c95852cd8a7215ba804d0d3087e40244dd83410c2e2c8a965cac3067626b295fc33b1dd5452e0bd842e9e73452c79c5255a57e43be92a91ad21de2bd41418abca5930f5c1e58f50a57f160c2c292bf0c654b166fa8f5307ae3dba95fc0c117af2f5c06d52b9882e036a959c43f1dd54ac62798da0a55f00ec1ce4ba988822ea218bc3170321368639d8da10ad5210642083e2a54b0cec77952a195e60a1c55d4f0388923c0a94fc12505cd376e6ed8e5f0796398a949c03b036d3126624877c8f831f04417529189e21964356528f8f520b72800cefb0572400293ec193068220fa93cc71d243d46de2a291b6a4ab46b48778a24a48f113406c52458066491494f400180660004922c781036948861469220a24b440c2fd46e190961b82373c5211a52449437347718e621dc2063c3b3018e09d26bed1eb00ca35f2921ca6f05e6296291ac20503de3c3a910ca67088629b2909c06103c537a610181ef1bd136766ce828905162f2a905cf651d3a0af47944f939f260ba28fed1fd24160f6c1e68df0a4173d4c1ea8df4a3fb37dc7b683d11ead46b68d6828d05020a2c51751ed879639328d6d1ad14de09fc51a51eb80ca07828f4cde903e637e28eecbab087e2f128edcdf703e23c2a8e8c381108a1aaa79cce391e7238928d6c28904fa2cfa869c0ad16e53c46396865b0d4d3c1638791849d273c4474982bd1e09074686981d0a3530eec7af51a3a34646a46f883bb1be546a61e483d51ea13bae0cb8eeaa34737dc7ab83bf1ec12afe57b8287157d45ee8ae828f15d60e94577515da2ba286a882d1d10ad53eae22685850b0644147d548418fb621028aec3a5143d453656c828f1429446617782f915b1445e29b8b76a21f065c6eb50ff874a135287bc351054d43be8778287051e2842877ca19050a2ac2872c6830d4d40260cb84f31dd53fee17c910115e92dce5b98faf830e03527d5c0db018218ca781c0c101b53bce77a90ff0f9d3bae39f91ed0f9d3af657b828f144d385636490f69baf13cc1aac3550ad537462a481129b93075442e4b738b0a160c3928d9701aa) (ReplayFast.packedGroup 6 0x2dea316c65b0e6e1c12314c515026e1dda231c39924c225f2059c7170e1e107c380406f80de250414488aa80df0a2c146889880cf01bc033870f0e3a440c87780791fba04bc09880b30d6d05de21f83a508c615aa052c5cf0bed01be0528b2100de1c3c906817688c748a4361401b80360eca0bbcb5100de029403383490e3a2af458d90ef15ea01e43fb84f313522b940bb8b11023e118c91d8b1713762b4c28a813c82ef13cc46388c50c3e26ac57f862d0c5203042d0817701b526ae05c843f1e2526a608e812923de086a461c0791fb901be052806f164110be0c9833b07010b5620e8c2c80df01bc052806706921c3c1c390ef15ea1fdc583807915a63fec217865d0e72064c07d833b07021f1c3d382d50352086a45ec1a303420842444c43f0ac521660fd8dfc80df0294033870f16422c6c583910121de2bd403c885913762c8458384ef118e231456982f911122c8c056806f01ba0c8c21e8eea9113147478748598e1e440457a84ef0a3e2b4c09ec2f9254904ee2c785950c6501be056854924c604f409d806f1b2d210e1cc8395199a22f2417c82f13560ca4562482f86760c944d74823830e036a29ac18701b1134e08a84de89a3148c7bf40a580ce1c3c38e8b5121de01e405284d124ba04c40978fdd01671aec8f8811b0b9e02ca268c70f014a48341a4870f014a019c5a887f722362afc2f3890f09a62afc268865d1352230c1b48677068e4182052c06716a243bc03c83490e1e1c740528fdd0d7604c409785cf23de056608d80b383ca0842052c0a500ce2d44059810f21de01e41a48b59225a1fdc10d40b396a2019c268806716a24a844d48195088a2afc05992d110221cec877807906921c9438b87230e1e1c7456d8b5122322ab2059c06716a213cc95040a580ce2d4495084d315be210c268806716a243bc44489b109c6111439d807906921c5c387861f0e3a02cc4d480a50a6a178c41786388167138c39d806716a243bc03c83490e4a1c8c0ca851f22f203ec406880f0fce441c05991d5012a44b442c82110266208c0ac40b3816603046a68ab290872b7c0338b512542210c26841598e4a1c5c391870f22ce079402e811b23aa06440948095026603e40ac4aad907a019c5a88aad0d061aaa421c06716a2134c55f84ef0e7643bc03c87170cba2bbc55d853510862bac0338b5121de01e41a487250e2e1c8c387871d15b514d639d88150fda15ac90581970a692bbe0338b5109a62afc32e84ef0e7643bc03c83490e4a1c5c391870f0e3a26a48bc8811107a2b6c575caad2232439256fc349156d2b6e08e885d0252459c8f7924a95672acc5754ad98b2e18ca052c6b5043644b486791ef1b2e05ac37e80a48a6b2ac42888af1171214d47988aea959b04d41979126959303040568ac188920362556caad050e2b6255dc43d24712ade304861c95670a1c5594a1b8346069c17147058e0a159a4dbc55303b21b144d9c80110491aae2f386aa93632adc1438aee935b173c2fa48c395f20a1c56048c19a8a0cdc09a920e8fef173c2f944d3956a0a1c57644d1958e0a1c555417b817235320bbc43d0801019e0bb817b00cd119622680da80cf231c46280668803065c200442fa23626ea200c73f05e613a42b58401102105ee782817a880320f42698657248105ee0bb817b1182230c033c0bf0c5e18c4392872323aa01e444483af014602a4866812901ce009c0eb806682f705dc315862f06921c3c38e865502f613b427984e7080222248d288bd136e453a200cb0904061ab4589417b84da2d4455d8177069201e438e86310fee05ec0cb92d110221fec05f8db1111210bc8f08ac9080226ca217c42f05d62b32200c2eb257d05ee03c819725a220343f388110ff618c405f8db111121cec38b846515b626b456f92cb23aa036c6a683a5012a10040bd84d122121054227850515c1119605f81d508ca08423fbc0bf15d6372403c888915b236c457789b123c206543fb880d25a126de33486b6919344b410a4889823e1ace03c812e8ca70e641ca84d688cb44b406a442f95de26dc95f8acc85bb069c1cc86530b41080e46488cb0b4105de0bb8b5106922bd41018f051635080e32a88c7229e18c457f862f0bee1c3c30f871d087e1cfc0cb82031622139c1d2856b102220343fd87e723c210bc572817b21fe1a048ae8b208407065c39f863115fe10fc32a88c7229e289431785f7023e1acc590870309e60bf42b58dd710221a0c41e8ae51afa1194583918715a505de7828889069218bc2fb8b510c621c7450d828f0bd22bac0bb8af722ae1acc1d78203204905de3188b5114360a3c5758af30bd209b455d83490c5e17dc16e83af15de45ec0bb820383f2080c7b18e2f0082070a0bbc68109e61cec6eb86ab02ee210c3f68d4c85bb2d4450d828f15e613cc39d85e904da2aec44480bf0e4a1c8c08f87f321d6453417a8683013e375c41d8175032a1ea44d882dd247e04f40e48b8294372d441368abb11120d2431785f70c621c3c38e8a191446286c0cb8ebd0d66287c27392d110221fec8f0914d22bb3e3c32586b48d671c3c38e811f0d66192426d4ebd94462d4450c81970e7a09b455d8889069218bc2fb8ebd0e0613cc9688811107a47cc8a6811d1afa18c4875915ca3e70bcc04f488996a21954315862f069222242d0828f116d))) (q (q (ReplayFast.packedGroup 6 0x3edc1e58e029c1b39fc74183bd1d1d37ce6f992c92311177e2ef83b29be737e46f883bd1be534f674d82bd1e4d2cbe7088e0f077638324c5cb2f12ca262c32e8912965f2cbc4b1865b12092cbe32c8f6e80eb1cb43638b2f00ea1b8a344c6d106411a1e69f8d3d0321186634486870b41185630a8618a10f40ac8198489203541860b5903f8dfe05b281ccfd520660aec79d44dd8d161372802c5db0e5140062e885f287f718341fd4ffb821e3ee6236812c9f27029c2f58f929f3b09dc013919300b209ea7c9c5e714953e260f481f91f111de62608779097133ce29f844d0ad91e063c08cf29f1b04740944f878b1e19e27bfc5970b12187200dc59300353df627189629ee31a0427590fe80bf163c02f4b178b06163430e4a87834e046408e8b1685b72a242f38a8682f31f1c3e187ab0f6a05e416d4125824a323486f8f0d1f253d7e0058008820f1d1c07441018b5a122c0718b248007041c00181009e8f174c2fb4997931e268c14389969e63038c0708fea979b1cec3988bcc99db2a5c551851b13412cf659e8cec9e5707bc1028f8c9e2328dc1438a7090bf144442f46c38c4e1b0a356c68f0d593c3e34b929e9e1b177c8f54f0586ae48c2235d21708d510a62aa842882fb15440be4b6180da2d82781cf0303fe07d47854f039ef207ac7ce4eff9f2207ac7ab4ef783ea07fc7864ebd9f0e40d40f68f3c9d4f16cc2fb4e9f9d3e418c1e390769d3f0f4c1dd90949c8f0eec1e983cd212938f64278ea9092e11f477b49df9762277c28a8bae9c6717a46d04e0780b2381a5cec24b10912d1e141828f168d294e1798a5294c304dc09a8a6085e30bc417e8b9c967b2cf4141828f169138be3029113105933b66768a6c9a9b35345374e1f9f5e04ba70dc4130e0137960cb8195132d37866f083bd1bc92fd62f585e917e9385e04092868927120424990ba9c2b43340944a31946229a41438a869bff0a1414788d8840f081c6ff91e89c0f17640f046658c7a19926d9cd9d12c6138c4b84d9d89d613c44ab4d7d8b9e2f162d785f6967b2f141428b3c9a9b299419489a299db2a7c1438a32911b22346768941050a236a676c28f050623ca446c8ab111a0a1c44c44c99046132406d8bdb00bd322e9218aa493a7274c27584f3151d2f5e5eb8e031c160f3c7034bd79d3e0f745eb4c2d985a387c70b83cf1c3530b661683dd07ae40e2616d03f07a241525efd0cd025d04ee224813a88e304dc28a8470975347742228ba897bb0efc7424bd787a23eda5cfc24b2489035e0c380d6971303dc25e4b838d8e04d45b9cf710dc92d5e057924696472f7c5ee8c10963716dc3af45718f4e15c21fec73709d236cc1fe4b17854a166c8664b1382fe061c04990cc8f7b0db434182ef052a1c243d687bd061b322c0bcc17906192c4632c84ef0a3a4872422c8451e212c260d281a104d52bfe363872d0d062bf614a88250f6e35120e9c05703a52796197833113c92be617c842e95eb3b1c7e582b91e692bbe0cb856a8c3318642d043558e6e1a04274835495d71a0c17989fa95cb1ce48874ad983262b6256dc52b08ee12f256cc33b13f52b4e8119031077a406a0ddc07903752b162908f2a958303045604abf9dfe3df415c9004957b08ac049444b8182112c06c4abb84120b9a559d10507c100de01d80371dc52ab632582a49523030421a440188022d7c5cf832f13c527ee39c91d093bb119c26d49db93b627741ee83c31c55277671c83c52139276e7199093079642c24e8d0011ef126fe4e689cf0a2627524d8cc6d1c6641d41df9092935b38cc83a83d7216118ce2c1863291930c9419d833d13b91fde3e087f713051f0627987c0909b139c4fd47f789ce25c23e0c4eb12d5070e07581c28c67161431941bb819e02bc0dd42dd84de3a9a0e1d25b0b360a920ddc0cf0e3a47540c380bd017603045b987f7043606840dd82dd004e070c8e9829d109a04a2232c33b064a26fa200c40113a20ca45ab440186760c944ed41c3a3aa02f45b987f70386086216ec59115b1070e39287170e461c3c4d841218bce38f485083bf210d020e04280830321017e02f83b2819f232403383490e1e033c1bd8289051a2ab4039806d03862acc31880bf0caa31846ce806f229e0b7406c8121152203a4144828d0c6229f41d2871d153e170c2008f5f14b2090c7dc827310b90486392871d0fe6048404291f685bb0d2432a806706f601bc8a78739051a0a243188a7d017e18ac31780730386187c21e80d305ba2a44275844d153e065c2b58811101a1fec3f381aa85bb01bc0368c610e4a1c7408f87f30242137c8fb82dd011a391c8e9924283571a041d2914b09a9033e38781ab019e2acc05f924701a603a216ac5eb14dd033e0d588c906921f044d68465017a03040678c6105a91f0622680dc835723240d5806705162ab45598631017e19545a88d9d00de299c53680690e4a187c57e87c1032a29ac4cb92570fe506ae4648349155a01cc0e18b511192019c6ce8349135a29bc5af85eb05f606ac79f4aad956602fc5564ab391921c3c88090ee955b036c20b80d493a72a842738a92937702340c849b1a2ce0792464c079119202fc5eb48c980f23c0c46486090c65232603c83490b9e176410a88c923de274a4d7c399072612da4d4cced1e8e091478d477780ea4632382c54f1c2a) (ReplayFast.packedGroup 6 0x1e143b184a51a0e183c874823e894b0acc12a81b90efa1e7c3c9807d0612089465e913f0afe36dc6cf82990c92129428080df08e90d2e1a58cc1081234846aa807b0b6e00ec2d6837918ca4a2c68e8d070612092465e8db70c9212b433d434b998210246908d55056601ec01d85ad06f21b6c37c824d18ca4a2c68e8c6f1a0e1e0c18482490f7e32f41a58db7029a03b425690c4849b370c66084091a420acc03d803b0b5a1c6c0c1825503723a6c67387851b6e324c3b18d05049a142c94b8d0680f7372c66084091a420aec038837506f24a2c03d8c651a3a341c1108c3d1aa908861ba8373185101ee1ba83731562126c6e1807b1666355203dcab1091236dc07684790812348401d837506f20954502877d0f0a1e4c3b182211a0e183c11f800f00f6272c0894221844201c2558c4091a420aec55883c5173a341a599c16719d110266508db719c2372c1cd840906ea0ddc1bc922305460a846498595003e08fc683824b10712ac66aa825510912abe16882bb1926488c6904aab852a3f2a508c0bf16ad28162d58d6a937b16b46ae49bb807e3ec24aecb17231520ee3a283510709205e05f8da721b6064431792128f53160c2c7867a8f2b0cc418647778e920e1211bc237011626ea14bc0e5052d17c638e8e0705cd17be2f785f10b410fee1fd84208dc3194c26d819101da496a0d4c1a91a7a3fbc15c8ee48c2311f424a8e8a8beb00cc66981b88aeb16942d490c08a4b406c815848b1d910c2e19587770615116e3709066881716442c485f484cf14fc2b6422385f20cf432d82d283a31a3442e41cf95aa05aa0e6c2b5029e27120d8c031029e0272015c37506f20dcc01581b1037a33fc647824515622abc1928aaa836300ac191818306f206c412d826719fe323c62a81cd1a2a338466b8d7f190605ac167814f13790736038837506ee0de41848c99166506c60e68c8f04c231541208071196207a4019802b1a5e0afc0d887850ec60dd41bc8c8f251a33dc6b341cd996200ac1bc83731a5e0df415f8b28800b102c3be80050f120732015c0711a960f1467f8c8f039e309402981f103a20904134826518aa00ac1118cb083a3352c1e28cff08b6090c0e88cb088b7352c1e28c8f193a35fc0e88cb10a4a4a2a0e8c37503060dcc6d2836306c24a0481f41cf9a960f146478cff00e20de422d81cf18f632c40f4824300f228420e7c3c5191e33fc038824104d2099462a8cb103a200cc0f48d67105a1e543c990d50efa06d42ba85ab039e3264951445b9a9635ec22d824104d2099462a8cb1006625743c287630c36315495d837506e6272c1b2445b9a96116c8fc8d4b078a323c1bc8cff048e32c464e8d7f0a4a320c1688aaa8a4b0dd41bb83791556488c953445b86ea0dcc62a8cdb25150f1612f81bc83a34a5c04a8cb1182e00cc95d807103a2015c1e28d6283a333fc0388c8f03d207421e2c0790763174c5e243af807e332c0b090e6871b189c7d5409f89e61cdc2f582f50396027c6eb883b02ea4a3a023c04b221900a61c6843d0052331c0c7845b001204146c983c5186a083c02380d8871b36bc2078d79071a1494004438d881e35e40148cc718560e32082c55b0aba0eba014c1051af210740144105820a0e3674a8c34820b00a4069881680530e346bc8105189200a450281e7076217dc2d88dd310920b1c6a043b180521844502438d871a0ec2308c5d503d233d21c6c18f087a0362014c029186a0e346bc80b71b26103c6d783c11b890ec62078dae871b31a40198c490b5a06d43c287d5073a041623c81051ba611bc1d88dba820b12546e2402998d200a46e985ab020a368c0fd8611173e342a082c0291ba616ac63481fb00fe00cc6249284805331a40198c49033207ec0828d93071a0f2c00485b11a4a368c03f8e951af20264014875b0e9a1ea494e8c969a4b18446858b9f0b5a100c6bc410583f600a40198c490ab615748b98cf5020a368c3088d0b071f09bc1114105820a3a546bc410580fe0e3c2ae855b22e633d41ca81fb005200cc6248199020a36ec04c875b0f261d3471787a901ca342c64b848f1a4a183c25a85d30c96431a014c55b0aba014c02a80289d2b156c2ae83d7077e00241d78d92902f15746d7881707720f440048d931b7a30d2624cc490486342a624c723031e156c2ae825118d2347413d841d082e45cc6bc8daf0772364a3d4c0e301c234944f58dba8dc3427c24490968af700ec01c8e94844701f40e8c57b0aee15d40e882228af706d4370877d0af61e4c11146e1989206d2186c2ef052a1b1c396865b0dc21ea43da830c8ae315c43dc51099e1a032c03251058a42065490e48018a2e211a3fcc8010ff143fe0558170875f174c1d7414582920512875c43d086943960a586d70639435e2e98cf8a18f16f486880130b4118361cb85b70c1905160a28026886b14dc2b64433886610d438e818709bd42ee21984350e2e481a360c14b0d8114c629885048ccb16ac24286dd059a1992850c0c10871012602490d08c1b18342d05095859231aa7dbc1ff0bfd3ec607680269edf1a2c8a242978c860a5a110c253061209bc1104e9b89062122747c06d025d32d62d68cb49c5f01f45cf826f0aee088a027c04f21ad38460ce8e2e8bbf0ddc346872880cb01942ef4e0fa18e079269ecd3d05a20aec75c4e039f62)) (q (ReplayFast.packedGroup 6 0x3bc22b5ca9f14f62a8451985e708820a046818a23047e0d6c1a68aa314922d846c2834720a904ce02d83b30f7e3c340998583094f46bc280413380b60ecc2ed8d9118c2006c13380730f7e05bc78680b700d20e8c1ca856d06e61fcc87a857f00e60dcc3f98ad50266047c251858f0b06451407a802708ea020c0a380d9087a1bbc2b584a7235e09ac58b44a78e56047c1918f0f025a03e425386650eb229ec5508ced1342298c5248a571546155431085e71b9e2bfa3acc75915362a744cf8d29148d1d662a7874b134e26644d289951326264436286210f791d2e0ca851518b51bbe1b98745223a1bb4394457f86e61d2c891856f0ad61bbc394456d956229bc5178b3514ce0b5422086c30fd21f641f084f30afd15ae08f80730e521fcc25186d911521d62133c56b089a28d41bd828f02de0a0c5a585eb05fa1ce42b580e90ada099c3a189c3169a49f43e3883d252214dc2fc4a3582de0dec44b8f0d156215ac03980b700b611340578b5719f614d4225818d1b220ecc2ed86e1025915ae1bd816f1e1a01a41d18ab1167a065c39f80af164e2ccc59a84f30ad62acc40685e70fce28d43618ac114f92c9e21e91b3164d2cd67888aa496671cfc0cb828f05062d2c27985eb15651efe0b785d3231505be3df816f089236f20b7d19f02dd26ee2908195238515fe5ab8b3c82df15fc4dd87bf01a202dc02d839500e6440c44b816f166311246c8416f9ede047c0b7812c9377176c3458cf88aff3c34280c501246a15fa454c7f30e52051c36c47558eaa316452147bfa2061efa0d4cd3d03511efe786805b072a22a406c80c1003636f46c883b30b06163c08380d901822c9c05d853508ca26ec877861b23ee1efc07b919f0cf63c2462c8adb95b628fa593cb3d087e2ea42228b430506170a454c0af21dd225e454888b050e225a56dca4b050e28aa539ca39154e0a1c539460b8c12182c3944ab1956243ba56bc0f3004d0c2e363830a9563033c2524aaf850e28da526cefd1d420aec7604a05858e0afc82e427184e229344aa49f38e1a440218bc40709710b7e16f831693bb1a3492f49d58e821aea4e6c6090c1e46c24e5cf4904a239e22c2c585255108d611a862b236127267ab8f7309163a82405c7410cf51efe34589dc8f031c7438786ba8cdb199c33685a08edb0d641c1471b9ef21a7c7bd46dd868e2e82355c70f236119965258aa714ca2a943ca8a5888ff406423f901e8c23184474484891d21192634682e88bf32d1c59d8285176517d656f827a89b7183c26d45c184be48ca2dccfa31f0915fe2808f0703e63cfa29ccadb098114060fe8f8889b7255411c808b04f5081610281f91ef1129605f827a88cb1a2c26d442986e210a4361441b8a860da2204c2f5169d0b562f382d4878b047490941a983523d6a1c7c331052a48949289210869714e43a1856e856f08348ce8f8f0bf108868978002839b073415c82cb1fc9073676e82b31d89072e0ea827a82df1aec35c87131a0a05140c8407d8d0213ac355407b8b0a165433d4053a27619d2026c04d1aaa01ec015805319820994027405380f600ac2dc804d1aaa01c41ba818306e601f437d836306ca09a40f48c65006608840298c3319360e84257816c80fb01346aa83c51a0e072c03d802b1b9616ac0b7841d18ca092c03e85f4839701346aa837506e605341b2861b06c105be1ba8377155d013603d802b03060c8c0268c9319a205bc0a78153039a31920b7c1cb02de0dd41b989c5138e0c9c30d8c728397072c0268c93056a3384690416f809a324c191807b00560dd40c1837302de106c632816b029e09220b7c04d19260c8c1ba818306e6370c0b78153049333ac46489e513ad072e0268c931b960b3c124834b0395092638d83230e26102438041cb809a324c191837503060dcc6778c64809b01ec015804d039633043b6837506ee488c69082491b960adc0e58cc106461c6c389818306e6370c38086dd16b62d8c18483291a0e27544058170849301ec01581cb0b8233020e5c07b00560e3c03d802b039612d42de837506ee488c69082b306461c6c0c1850f049219ec3248db70a1210742018c6502e2367c0aa84f71399092603d802b06ea0ddc9118d2105660c8c0c1861b083a09240b88c7283970dd41bb92231a420acc03d802b009a0c8c38d871303060dcc6e581cb1b6e03b425581130812370c38081710dba2d6c5b1832701622b5a204c07b083200aa0e5cdcb06ea0ddc9118d21056601ec01580710e361c4c1bc837303960e3e20c8dc2839716ac191850f0dba19943808b6316a62cc441b8b5b03961e1c19381b2869701ec20e802a849b01fc4f94249849206f46834221848201c41e2838f1a0d073620d8dc280f709346498221012a01ec1cd818304aa35540b581cd029e34846708ca11b9612f475482cf1391073603d8221012a093412a8d55256a341c18481cc84ab0dd40c1837304ca0d8481f8362839b09346498221012a0dd40c18d5502d60732126c221012a01ec95a8d0700e20dd40c1837906e6369466b8d551a420c241378b27166a0adc232833d1b9605c437c8b38844301ec9408c6480f7093403d8c6504424a2a03dc24d078a341c03d86fb198200ec038837506e6092c1b2814d0f0232d2126c07b19821024690803b0b5a0dd41bc8d5505660d2c12a824d0372) (ReplayFast.packedGroup 6 0x21d205cc4cf00de236c1b88393072e05ec4a187e90e5a0764148893d01720cdc214881b104a212c3db91e7116e113405784210a1e1b92214c5510aaa24ec1f88934817302e449c8115823e136205cc0b902ea13440bd89430e5a076403788db06e2133c3f48399072e2494360893b0aa220743fd8f70817313442678399072e2494360893b0a3604dc0bd89430e5a1fa403788db06e207642a8881f0fba13f48d387ed0e120a4449e80b90eae045449c89b7085243ac49b4115822a1362268c397052224f41ca8935088e2a42267c39707321b1c3aa429183b205ec4a1872d0fd201bc46d8371072e0e642a781950a421f642b3880d102a207c936875483b301bc14888da82f702e40bd893d0e6214840ec893b0d8a1f6409b87bd127206542a7806f11b60dc42b38629101a1ffc27e84cf10360a463118940817301bc46d8395072e02e449a825d88922a420ecc1d902f624f41ca839707321b042958505242e1c5c0c0843b126a249419b8521029a1b6c1ca839712020d943b890470846413a0ecc17b127a06543988397073224dc0ec86c1124a04d419b86c709a224020ecc93702f624f41cc893b0f7e14840ca873109c207648ec856682f701bc46d8395072e25043de893924a624dc12e893b03b2200c22687eb152205ec49a425d8a524962037c29100de0974480806f0522097406589350bca24f421f829100de097443a8399072e1604360893b026e251436285e5127a1cc41a3819509a224dc28d8c5b243603e432b8f9a8bcb02fc5ab806f1efd160603785890b2e1604508861c8b030a44037825d124a251443a80cb126a24f43b8844312810f9e43988850f2a21c212ec59b004a0f9c8d082a7017e00742c889f304ba078c8f1425d817e44041c191d50e1e09748d843e78b12005486783e7220601e463c821a87cf134c8d880bf04f60f9c00e859103c627cc188838289ff24544d3888489a7440c06743e78042165c1b3823d0d560e12037c9930eb20a4443a890f127a06540658935017e01bc21f87d9128218847198899083e4752037c29110ea243c49e80cb126a04dc28a81950aaa0e4c1ca8399087e1f642b2880d10320f9c30d88b71282188439d8da100de13fc83e8d7520d213ec21583a510361d5c49c867f09a513fe28a839507ae0ef403c8e2c87cf14540ca87d90aca20343ff8393072a0e5c838908f0da60ef43838da112810a46148861b15350a465338a9b017e354449291c9087a090406589350aaa218c1368389128a1b1c4a086210e5e18c449d8139142224f428987d90ac6203440788130ffe49b4419882b09fe13f436f863907ce19042d185e50bd216043ce82909537299c54d80bf015a475254dc06f116d299e3b680210b2e440c1c1834f047a033c8d849f3823a27cc17244d9872a0e6426c4a47923a33344b54a3587260e6485e90b70906420a517ca2f13061cec4c34a2f8e6a1cdc4bf49a7934e26124ddc871199a21ea4d7c70b0709269e28a897c93330e5c1cc8d18932b1b1c4dd49938e8a440248ac9150a3614844bb491590fe144c43e48c99192148c290895e919321e428e887e9153047c26c47e9872a0e643418681122a333449c47d9873213cc27389430f7f3dbc49c44d181f6197c26847bd8d16194a3acc53112751b3e33789ae8a630e5c1cc86cf0a6118c6299867c819718c40654755924a1b14360893a81970e541cb80cb08751bbe2cd85890cf51b861cc84ed09e2138c4c18f6f12d519f60a0921684c3098433e46c38c362592130c6c3117602b4130814112b604fc4948393072e108430d843d12ca1b841c189368dc3065c1958d5e8d8716242cb82410d8624dc88f861c8d870a344b0466581623dfa130c26112090d1648c8ccd12ad09860b8826112ca19941a280b111751996332867d99e6257a332c59b0b12098433d8965242e256c289905f13161cc428986c525021b947a58855058e1f343e78777126d09862cd85890cca19e433e86d1247a456438082610e8a22ec4b0828d126d19f62c4859b0cca19e401282a702e24a047914665a42e256c2cd80250cca24641528f0512521b2414a83990eee3dbc49b925912ae0bac192895f0d0a05e43e746658b3600943468777126e3e3c15386d1247a45641308d1d11763724144889e8bb704d40ca873709d22dec408880d101e20f43da910721f6056c15782bd2481170e8698f488aff286451382f9142515b61a082488ad709244648ce485ab0b5455084f115090b5627984ed151103de1958b1080b703dc02d82d5017e15aa16ad1cd0cfa0b5407b8065170e44240d1805b072a0de403987f3011a2b5c8e9456ba42a318413d44a79e7e212480e43e180e207bc0f48ca887470d4c8cb42d58bb61a5c67c409f8d06027a099d0e702d903de07b84490265099e0a38abc82df26544d38795132504ce07b816f1e1a030406c813301820364880870f238904ce0578ab081ef099c03987bf02de3c3402d806907460e5400d8d910766160c2ed813324b6129c07b8a6f145e2cd4533844105aa1b0c3f487d907c213c48a2846714d103de786816f0f7e099c6c8805b0766160c2c685db0266034406680bb072a006c039925b094e06340c0858f016e46bc88a856b0afe445408f8073228a1b8407b8467074219e43aa8c59182615b22bfc4450b8515b683a90b30942))))) (q (q (q (ReplayFast.packedGroup 6 0xb4412881f106620543728ef505fe14f448542ff80f222c215bc08104d2077c00e85890b2201bc05c830505fe440c34182d7220220940f28745106617cc3728213116109a6395837f220202e20dcc5530aa21182040c36f06d60bfa01bc00107260e5c8378f57006e11e404082691cfe00cc03f82b7188a06e20efc32303bd0ade2cd83930b56313c8424269883e00020d9c2272079020623c839301023b8c267875305961bf481e40818726122c81e82bf203500de1c98f5704d200dc156901a806f0e4c0d9908504d23d5c00080370966241201bc399072641ec0728199006e3b8c9338399072641ec0728643072e41bc1ca90670042165c1c4879f0fde0a6422e830707561d34040807f1f6a171c73f41b3872609a41498f57005a16242c885ab0576406c1f681b303fe3bfc15b908287db0e641c9907b0c860a4c01685890b221df43c1879f104e0a5c63582d921060adc7c8426987263d5c7f68269210a112c16383ec88970e4c1ca9067072e41bc1cc907b1eae3fb413490850c7a16ac0cc859b004a0a941538ccd060e241c1d48d6d1f6a0e4c2cd8fed004a0a9c188903d03be0fb2134c393000219447718f570b3600942c4839507320a941538ccd0ce21d7c13482c5203509a61cc83970d82195c1c9907b20de0e5483388b5120e0e944818755207a0d4c134844b0e291d561c98227203519c637c80008ca3166c0128589002a12cc6e8867a80d716b433840018eaa00b41c98395072e0e640008f571ed23dcc7b0916d07723db40698e53006a01fc04c875b0eca1f7c3eb806b1ab900063aa802d0b12164403c85f7005a01e43ab8393072a0e5c1cc87590ca228d41e183bd0b4e07fc7d9906f20f6034c27b8e0d114a00044cc85231161194601680790eae166c2c48393072e0e64328906f20f6420c27b81ff113e229425b89990a0a452433a46518b5a00ec1ce81f90ca11d661c983950732419c84b909d0b5a00ec24181ff1a4d1d5e2c483930b220e542fb8ad28eab00b41c98395072e3ddc840909b214e16b401d83b9215e034c746807f01321d8c3c281b503f240ba3a9c59b0b1211e433d84ce8adb0ca447f456b8ada15aa39dd10301711c5643789131212242c27d91048e0f3f5415d90328da7186c45f46bd821e12e2355c025002a150c08986f91df90fb61c9901a83bf0df41c180b880d715dc03f83ed03be01aa320c025072600541cc847922da272408981671eed122e012801519a901ae2118f7700ab104c7b6402f872e0e64851848b1ddd00b638a8393005e1aac7ab8395005a39fc20b89b0805b0e4c0178e25005a19040f3839520ce01541cb906f04a201fc04c875d0d7a01aa355c393005e162400a901b044e49d481e464187260e542c485910bee3ce212cc39707323da427b8f7281fb162400a9274805f04c401783bf072a0e4c79c8c7901fa408c1138da52089089e191837d00af1ddc05c402f81fa00bc1ca83931e72162400a8e2b00ae00d46f185e503ce082c7098dfd03a61e3c3c687b30f2e31e48678259227a089c59782ab1c39015e1ca83931e7216242c8805703ce17da02bc3951c5603f41c98f390732015c10586ab2322333406585cd91460e9444e405781fa00bc1ca8e2b1bfa074c3c687970f1e1ecc3c8805703360e5c71883991c6e0e4c79c85890712164400a85f718f2384c867822704b22cbc07282ab0ea6387404082571c1109662c48015219e09041cb8e310b36009415282a70d1a0c1c173913f030e382412c80d4844f166c01288fd0da61a3417188cf054e089c90140fd805e0e541c989b12346190438385cd01fa0efc6fe81d30f121df465a8251082e378a07ec7070b9a0e4c1ca91a30b5a19041cb908d0422408c07e888e8e2b0e541c98c791e711c1e1c98395234616b4320802f1e720e5c38a83bf03f64234811870701fb0b1416382ad057e3ba484f8ff5208a1dac188830701fa3eea38ac393072a468c2d68641072e38c470981f90e2a0b1416382ad057e379c71d8b2f1c3a1dac18883071c1203f612180fd03691c561c98395234607e42d68641005e3ce4383c5890b22223c47e81b703aa1e0c46787b30be61b4e34d8301033f0a1c486402f872a0e4c00e859107320b5c0cf91a3005e38ac36981e5019601bc70982eb05e6240c05383a51ede241a369c59b05ae009415286d2833f166c16b8025054a0e541c98f390d561b4a017c3950b360b5c01282a5072631b436981fb0b5a0e641ca83bf212e166c16b8025054a3fd4072819f005e00741c4859103ca032c037902305d60bcc0538903036e24343be8f6f0c4202d478989068da70e5436983bf1fea408c16c8f948da70e4c1ca8b2f1c260b646fe46ab803a164410581e28c8300bc01d8df68c531bf433d45e58b1200540e245cda3b607a442c4581a04e0df482644d987260e5c1cc906f0912428a268c7150e161ada0e9c5cd03a5133e1c983991d524214263cefd091642e2214c59b004a0754901917d044e0a9a148c923199a25ca05cc06f11b602e44a289410c360a0445b41d98a6200841c98549015a0fea0bdc4c709f902e64a0817b017221d4056806f23ae22320bdc41302f624f40ec86db017221d40bd893d0cfa24ec2898731099e16242cb861d244e1f6449289010ac60cc489941d9872a0e5c21e8443152224d20bdc0b919e6) (q (ReplayFast.packedGroup 6 0x3dcc7bd864101ca190c02a8f7704b21f943fa87f10f4a1f8466e8f1f0b8208f4037830705d60a6a02ac4b30915001601b800500aa07e40f78f0a80ab00140f381b70001001e2d69292800b00dc00082410042165c1cc8055000a01bc180823b0f5e1e7c14b8f7304863f0a002c05503360a4c000802d051a09fc0028209000e077c10681b0800f015401b83991ee60a5c3d087b10605001601b8395073200147b980071ec100162d6803b000a4a4a104c03707323c2c7cc85ad052e1e2c949405580020b5c16c820900de0a3402a88aa841300dc00082410042165c7e8823b1e16090c7c0405585b2066c04c803700020904016839906f60a341be8055041a3e7c7858f991f1609440808e571d561bec4fb4055806e0e5402a81df800209040108597073216b412192930efa1dfc3cf874f041242dc7e380e50c86077a104c001048200842cb839507320ef42f690971f7615f407281df847a0c1c14c419b806e0004120802d003a00841c483930b220e541cc906720f63d5c07286430336077c16b82d91f22167c0f2820d00de420c121828d0b8a169c7da85ed0ec220820efc393033600dc7ab839920f60e548338293000200b414b87a121aa1d3c3d881d306023e440d8820d210617142d3828d0bd906c64568f8f1125066e1c9803703f23d5a04cc0010132066c0d881b7a3220a2403741b183360ac431f803707260e6477f85a903620b640f58f73052e1e9441b8c76836300dc0fc8f0a83370264158888e813b1a34171409981320ac40168393072a0e640f3809d20ce41ec841820d1f220b64003c007052d02760f38099056218fc01b802d0b5202742448663106220dc3cf8787052e0b649498f0b041a3de204ec1e7006e00b41ca8399212e3dcc85b803b041a06dc7cc877d05b21e240e940998562195c2f186b9014d00de00082410b120054867403580de238a003c7a121aa074a000c02d072600040038269041e420c80d8035210a1ae434f88cb014e0b0c132903c806b000400a927b0726001c000901b0b3640f404c837d0069001e0008589002a071401b8397000e4134000802d0b3616242cb8591002a083c854902704ca49ec85586b90d3e080a003c0370002166c1cb8323000e42ac8138581044e00d605c911d2269001e01b8007006a13642d4839d0b5200dc26c8399072e428c31e8001005a1f4c4139027058631ac33190a90d36083c2054037806e0adc000802d000e162400a8395038a433c615820904ca096c04e819b0fa21e4c0d8882d03be16e20d8cfbb077a3f1a0cdc02f1ab902761c483950732417482b904520b63e2c7d6863d0b8a09bc7084037800200b400a839524f630ac01b819b005a0004615801524f60adc003807f006a00940d887d70eca0274126814d02260e0c25980b906fa40ba0d8c59b0b120e4c1ca8d5d08f20bfc569419b8002162400a90cf04b600b4618927b056e001c01a859b07260e640cd81b11aba11e429282ff844e19e20d8c07f012a1f443eb87930eca02740d8917f17aa3aca0cdc07f006a0e241ca839920ae411476b8f8b18ba038c0cd91aa856f0004016859b002a1694134820f0aea40c493d905b044e0df405c911d245909a62f28000836704fc18c4099872606ca003c0010b1200540e28001005a0e4c10780071cfe420c1c9839520ce00b406983c320e9001e000802d041e0e4c1ca8e0d15a6077c0038037a08a0ef482d40078002162489e4001800200dc003809904d243b48144269872a0ee481141b9805a0e548118e6d077243c204cc0071e76001c1cb9027006e16b40dc83b9006a001c000802d009a01fc04c87650fae357423c82691a7e40a406883ae84d311e4000859b189e133a0dcc007072a408a0dacfb307720f3c84e41698b1216442fb40559ec20ef47bc402f87260e541cc845b077a42dc24490c0800f077c017800700aa15e4017803700020e6401d81f9036a1e143b187d502d21bfc82b863d0df241720b4c579006e0e7401b8001072a0e640b49097077242b420a8cf71d1105a631e81b8805f00dc00083971ed241342d6803b03f206d43c287d5073a11e4245802e800f077c000800702d209a437f8f4884d300dc01a85ad03f206d43c2876319ed05a600086ff006e00b41ca82b6800f001c13481df006e00040168389072a01540cc85ad007607e40da877d0f0a1f7c3bd87630faa33dc0b482b7a08a39e41dc80d320a105a62cd858907260e541cc839d08f205a41dc867b08b505a615b83bd074e17241d485cb07320e7423c83e909ea154417f8169082a152c8568dab020e045424484fb099a25c217fc4790b3616241cc867b0c210ade1ca8e83082a424a02ac03700020e5402a40818c823d22003c03700020e5400380559ec20ee402a4007800200dc0ef80810aee00ec0fc81b50f0a1f5400382c7058a00dc000839d060a06e623c859b0b121d4c33d848b20b902061ca8399212e0ee420990ac800f06e40728007006e07e401d8577036a1e0c3d980810efa1f7c30086050c0609a40ef80010a1e0e5c1cc884908a611541f58555056e0bfc33f865312ce1b04298892b061625ca0dcc037007615dc0fc81b50efa1fbc000850f0c0618043c187b303720adc040826903be00b417f867f0ca60eac1818681120d0eae342837f80f2228a182c5490d550bfe30086030a1e) (ReplayFast.packedGroup 6 0x1fe018807f0a86440c05c819712e60c8c14983930732241c0db89670362195c15882bd097a49bc0b387cb10f61dcc23841b192ce25cc8ba8f8f035f0bac48d407f80fe02d629b87f680ff151443d80310a1e01fc05c823b0526241c05a8f8f123502d63998341072e0e6414a82eb125649f436087cb0f8a259c3b988330d8a089415e86e280ff0dec34d80b480630454018807f02fb21ec2a289570a7e1b8203fc03100fe06c40be854509ce21fa0bec59b0b120e640d781b902fa05740d6849508fa19ec82c41af835e13842a48878835f152443f417d835e05f427084e5130505f60d786db10f205f44b141b9930a13844b241af8eee02e419e890b09c206ba0bec59b0b121a6c274895f021e05f20d8c5370a7e138c43c41af8eee02e419e890482fb19d47cd4031806204543e085371b3900c608a807f006206c44b8817d0a6e255a0bec14d02fa06e402b417d88f200941c9801502fa06bc0898ed083730d0429e8972836300c403f81b10372448c05c833f0682138c36188ba837314dc01841b1806201fc29b814d02ba06bc01280150a7a1bbc4828113037106be0128015073211e40d84031829a045403f8025002a0e64018819b035e05740d681b182fa11f40898ed4835f06bc4b1877701720cec48241af89c2260c3bb80b90676242a0cdc6e112ad05f61c983990902125c81d4031822a143c1cb8399006205f44b58967032a1b04296892b12e61b1c6a28731066e23043da80f910963e6c32b86e282fb00c4273817c82bb0e4c1ca839902b905f6295897682bb40ec2629036806301fc018815d1306253406588ef0eee02e4143897e82bb00c408a807f02ba139c4a480cb11ce0a1c4b640b582fa02e2018c479022a01fc2878543006202d40aec15d017105f63bb897082bb1ddc3fb40b589ce25cc21f83410e7e065409b8c5b0ad203e44078f9b1066195c0ef4031826e0e241c98395130625ac43289850d8a015c1b581930682066c0d787730fba05f40ad815d09fa10ac01880e31e8a40dc05a87d1137906be1a0873310a61b920cdc395072e0e6482184c520950406311894e80ff04540cd81010b3600942c4807f0916255c0d8867b035d06e62cd8025035f0e548ff82a5035e0eec62941b1820201fc4ab853d035901fe2cd858903621a6c03f8f9b0dfa19d203fc1b102ce01fc43d84e9037101fe0cd84b303620404113807f041108ee2a189728413166c01282a507260e5411d86a1041108ee2cd8025054a3f6c11d82ef123501fe01284b30b363f744f982a721ee01fc188834d108625cc32d824b05f60dfa125cf411f4a092c738422782ce03e4191850f01720be439c819307021f1c3e587a70ee6088c112825909d2089c0db897c84b30e5c1cc918f044a093649586c112cd089e191850f0dee4b34296887f12ee08960c9813702b5077e36287330dc506de1cb83990d8214bc1b241b183360404191859b004a0e5c1cc854503620a9415386c100fe25c44ee868d23fe259c4b986c510f604dc28780f909661adc92e872b12d606545b9407f8b3600941538311060e0e540ef8055036e01fc1128227049a00cc73582c51c7d09361ca83971dce0b1481042279f420b14757422587260e5480b82c51dbd01fe1c98395072e3a747a88f5d1e32393401c807f0c0a091c1128c370f3106de1c98399098a06dc11383bb1ea9089e1c9839707320b147218ee11dda00cc75841df8b3600941538311060e0e4c1cb839903be089c26290a51d163dd47e2803320fd089e1c98395072e4244743906d1eca3efc019c07f006616b41258605049a0e720efc393072a0e5c0ef82270b560b1c8108e6b1f42405c03f8d5d04961814126d2b70fa1089e1c98395072e3d447ae8f191c9a16a46ae87d10f26091c89f41df87260e5c1cc84c5036e0b1c7aa8f671ca23c742d48d5d0fa21f7c70b842308263daa0dbc39307320eec80c41b183360e541cc8227036206dc259823b058e077a11dc39507323ff42628ff6844f066c4b88f8f12360e4c1ca910301720bac104cfcd07763f3a0d8c395073206c40db82c503bf3f3c2628fd2836f0e541cc8f2d098a3ca20d8c39507323afc2628eba833704040cd81b1036d06e629b887e836f045448341b18b3600940d882a509d6139c053890b0d1a49720d8c1af072a0e6427583bb1e523fcc7348ff70b5a18f47568d5c835f0e4c1ca83991fd613147f341ad89ce257a0cdc1010b36009402a819b23fe0a920cdc3930732066c0d684c5035e3c9c7338eb91f9a00cc7988c0d0ece1fbc22e857903f22c920d7c19b077606b61c983951fce3ca475d857b0b5a31748948c0c83370e4c1ca83991fd60eec7f9410188f200941c980150732040466a8e3c820311e42cd85890c51039647e8ccd120d026601d85ad01c9001601b8393000a026479d901b0b5a00ec0cd409982020264002803707260e6479d901b205640cc2d686430912198c41a87d51aba06e2080c005020206b402a900e835b00dc79d824f000104061cc8393000a3b2481580371e76406c1ca809902022b4c0f3816881330014149809905660ae480781ad0e0e015476441ad813200040d781ad000a066e1c983970732406c8159027205e432c072ccb90fc9026600280371e75001601b8001048200842cb83970732026400282ab055e0ab47a48ea11ed2))) (q (q (ReplayFast.packedGroup 6 0xc463c85e7082628d20ddc1af0d9215441b6812100fa00c44a3885f0a2205f4341881b0e0a203443b8563087a076209ec6210c4e23ca090c12111ee261c0188281000104864c3806f051a02d60188000813f009400a811280fb01f412e829112f600c41a5898304b6027c03780b911ee029c1ad911f119620ec4418931032a04dc28a83430d92087c8068564813f165c2c4859b00fa16440908203006209741a5898304b61cfc57788110ff6065c08a8971013e22b41478986813f00c404f88f7037605dc05a8950813f032c214809e824300c403e825d0696260c12d873f15de20443fd811512e20904144827f019e22b447b80b5017e072c04fc95123c2248203ec09f00fa0a5c12c81150532097414889670e6e00c409080791f1a03e4087887b120e065409b851518b604f4191911d017104864518121051e25b2090c59b004a02e44f9883b054d027e03e829704b2045414c891b0d06048403c88a30bd6027c17a88e715ca01ba090c07d052e096408a891b02420a66222896c8243045403e868304ba0a444b3829704b20e4c1ca896d18f2179c2a18121120e1454177887b15ca03f214bc34b04b9096603e811512d501f612e834b072a0e5c03e843d1522067c113c43f088a253a0cfc94d088225fa03ec07d04ba0d2c0cf822712160be4340803110fe096456c422784ba264c05c419f84ba0e4c1cc810f0a8e12e203ec25d00621cdc113819715de204440687fb107a1f9c14b807d10de067c15b88cf0cae032c05f926907fa240c2f582f30356223c47e861f039501f6018873715de204441e825d05f20a6403e865711020ade1c98399021e151c25f429780621cdc57788190f9a0a4414b8af912110a5e018873715de20343f388110ff6145409e819f119e032c48181ab0c422432113c7370d020974148803100de02e41ad883b052e447c15b890910de23fc46782270e090ade14b87370d02154c15b887d10d221cc43681390d920cb410f830f0f6e209430f8627016a21da15bc7370062065415b82e311d605dc17fc1af12950b8e19785150bb50ade0ca803111ae05dc14dc1af124d0a660cb82f907f902d61ca839701690a5e1b6837111ad0a46296899882f70e541cc868102f509be1a781b284d311144c4425d80623dfc120800084b70e541cb843d087e2a444a8423b8b36009411d42598bce25fa125c1b712fd08ee4f991610705089e311890c81cb0e541cc86810d0603920bbc62702ed0896065888c841306e41138031036e179c26641b9872a0e643408683148d06c62a9855112cd06b622681ac835f0e541cb825c835b0e4c1cb8421015e3dfa0bec3950732245c666894882f71a0c148415d872a0e644698ccd11cd041e1ca83990d021a0c4dd4031822a00c207ed11f017100c601881ad02fa49644bf81ad006205f492c81af02ba2614485822701fa21fc08385530b3600941cb8399036e1cbc0bd86c10a0a24bc15386bf1f1e24743428afc82f706b4018817d24b206bc0ae89850e5e06dc07e887f12160d1c1cc8393096e195c11381070aa613fc4bb81370d8a451c429884b0fba05ec40d41af835a00c40be925912be138c083417d82fa36ca0d6c4e7020d066e28a81950e623e5a0aec0310d9d041e07e803107260e5c1cc887b020e255c25b84b90cae03e4483815d12d606540cd866f12e6148439883471f2e259c360892b0ed623047c782951235066e083895702fb1fdc0aec39900620e4c25b859b0b1249641a58674820f03f443d80310b3616241cb839908f213b44b58b770ade02e492c872b0e161d0c0c989710a0a25cc33989670682148c32c84931f2d03f607e815d006249640cd84e3006249640ae81ac81fb057407e810682bb00c41c983990d79041e0ae8cf312d500c620f803081fb13ac7be405788fe125423e902c80ab05fc0964031806204540be84e700a900c608a80550abe015c3fb859b004a0a940188589002a071408380210d1a2a1c0e88abb041604c425986b880af045407e80550362015c3bb8f8f0172139c0d789068363045402a855f0fee06e42c480150062433c08a80fd00aa08240d884e712e506c601880fd0b12005486781b9041208941a381b0844b244c12581b08413096c8c141b981fa00c402b8777017206c419d856c83630e4c1ca81b12015041e02a8107037204540ae41b989c213a44b1415d92ae13bc4b8410780aa157c3de84e7033503f607e8030816b030421d405780aa157c08a87f680ab02d429b81150fee015c19180b50a6e14ac4bb854510fe041c4c280310a1e162400a81c51216440c05c873302ba03e402a82250d72441c10587c503a210bc175891c82bb162400a8b590389015e05a8537022a25ac018805702ba0e540d8c3d307760f548248c2b1c31015e05a8537020e26142a2887f022a015c3fb41078a8602d608380b5022a06c2083c6e112bd01fe1ec906a8063041c03f80310372082411381b70aa6130c149850f0fee1b844af8f8f0a861514295891d130a21fc4bb86850e5e1b1441288330476092e19180578682015a11dc72f0dc9089e1b5837100de23ba104c4e700fd06e6083807f09ce25fa0dbc6210c46253406588ee820f01fc29b80b589c613ac083896280ff045405a896b00fe06c64ab84f112e2041e2268106816b01fc276895680ff02d403f925312d5) (ReplayFast.packedGroup 6 0x26e0178015074a0e5c1cc824c805f00d4090802f0cb2026a017c0350b36162403e867300620e4c63c802f210900d603e8035035e251a01ac06f00fa259401a862112c100d603e803507320e5c00a89290d82256c362855102421cb407e8031103e1ff43f681ab022a255a01ac36b06e200d2037c07d00de10f41ca8397013e2a444a3409f80fa11044b0407580620e4c1ca839908b501be037859b0b1201f4339803107260e541cc83b908b501be03e898b0b36162403e8673072601bc03a8397087a0e5483c853f035e089c4a6407580de10f41c983970cca1082037c06f087a166c2c4807d0ce604841c98395072e0e6403a809f016a02e432c888508c6146483e906908a2108c4b9843312a502e61c98399211241fc27b887d0a46118a05ac59b0b1201f4339801502420e4c499892d0cb2145c844409f8b36162403e8673002a04841c98395072e0e6436090bb1266249c32c907880eb01bc2cd858900fa19cc0908393072a0e6403a907f20ca1964211809b835e254a03ac43d0b36162403e8673002a0e4c1ca8397073201d483c809b0a961b0414d409b8726166c2c4807d0ce601d41cb843d072a41e429481150136114417f409b87260e5c21e839520f206bc4a44075802a04841cb83990cb224cc360897d08a2027a037c59b0b1201f43398393072e01bc4c5907280df0e541cb839900de12241dc908a80df166c2c4807d0ce60e541cb83b921210076146828100de02e441d88d6802b005467980b4802b01d4090807d003a21e432c859b0b12026c3398307004a0e4c00a839902260a9c437833107ce41044f98364816b01d400e809b060e048403e859b004a02d443f887901ee02e4153886f13e60f9a05ac07500fa032c33e80b512be25dc28b80e4816b032c33e8075024201f4080895b0a2602d448c87951209040633e812100ea1cb4363859b0b1201f404d8673060e00c401280210b2e0e4c1cb83990cb2147407b8f01016a01bc154823f200e3f24184905f0dc6058c4298421102a3f02065c50f024201d439686c706da01f40188533016a032c07e895f1232153c09c81af00de251c4718627103e205444440cb8a1e14cc065812100ea0e541cc80e5020219fc26b41018a1e04042a786590e5a1b1c1b6881b10961b7a080c0f7017201bc32c850f0e5a1b1c0188395072e0e6430f8101086610ec21e81870ac6137c407870d10661b8c1918384820304f408088de81ef1b1c0cb80f682730cac1798ef281cb01d409080b5123a1e5448540cb816a01d409080310272032c4b581b912ee247407287f91001032e03a8121016a04e4065891b0f2a241a09cc1b1024201d439686c706da01f401880fd12be256c4ab8919035e04e44a3815d0f96207c31388e300de0cac0dd40b5824201d439686c706da01f40188395073233340d880b501fa257c4ad8957027206bc4a3815d0f761f2c40f862711c601bc19587cf05fa0c3c44f821d2405057640a87fd0fba159c2b191a702ea108c26a40b5872a0e6466681b1024201d439686c706da02d44b581b912ee20043ee824b103d02d603a81210cb20e541cc8ccd05ae1cb436380cb12ce04e405a833516221b8c0cb884b00de1ed48ca815c819706c403a812110be032c19889088197217c34086590e5a1b1c58886e3032e212c037926d035e23ac313894a80eb026c00e88850396026c00e888500ea04840bd807d12ca0db42a7873703b225f4288817d101a206c1018953019606b2101c6211311076604d801d0c6222120e5ccf3130906ee17987ce835b06b447d417d8e6e00c4134856280eb0e5c1cc86bf0d9214344be401d803a026c090817d130a0654018873700fa259403a8567101e441c5668912835b188c4c4417d8242026c00e81ad02fa1cd44c441ad872e0e6435f86c9239625f20bec12106da026c00e807d12ca01d40bd8395072e0e640d689530196111c1f888fb131210cc0d8897d0c4605f44b941ad813600744c4855502420db404d801d00fa259403a817b0c42207c3ee81ad0a5225f4423809f822a25ca03ac50f0a3e06b44c2401d829a026c03e801d0a1e06b4464401d866e048439686c701360c1c03e80310b36009400e80fd13160a9c48286e3061a214448c883d0d4e0be44f980b8803b01f42cd8589013619cc3638121066e196403a8031220a0534183801d072616441cc809f20820d941b3837b00de08ec1c381e505ba23ba04fc07d029a027a04dc531121e026a0bec9b3108d03f6090807d072a0e640e5409b824201f41ca8399145e026c4b0897f12f2217c288896d199a247c07e817d00de23cc31381af129d05f601882f31de60c9c30d88c681fb0e541cc885f12da333448f86830d92153c288836d00620e5c382881b110220342b1843d0866076204dca2f00fa026c4ad8977006203f443e81950a3e45e44079107159a242207ec0fd051a1b4a04dc6c901361544517812100fa257c10481078cba242a072c4511cb1026e517812100fa00c40d780e50c42188c4a388df10be1444037817d05e63bd4408863501350396517812100fa0e541cc81bb0886039408381cb8d021a0c1a241078d9215441b6803110361c14406887915de1524130835d0171039651781bb088606bc364855106da048401885110ac62034407881b220e072c0ec8107032a2b3407241cb8242)) (q (ReplayFast.packedGroup 6 0x143c0c2926282f31a14175829502f20e02130d1ef0b6a342212eccbb09ee32fa12dc18502da283407c848e84b3130430384b684ab156c2ac84f7173508ee11d8b84849b1a340e886bb0baa471c7ee414198320502125c5fd03a2432211dc9cf0a362de2113c3bb1d0908962d8867a80c7018c62f421f8aba15642ab8a77151a2a3c09b8ea2843b02b42a2813f839605b2037c06f19e62a3a037c06f148a1d0488f8a6b114204fc1758a5506ee04740e88f8f0ed61b448fa8213000208cc8e3812e842707248b385d51ebd04fe6cc8a5b151a01bc522911f14d6195c07c8549043a1f1c3d3813f05a60a4c7828f8f14be087c52a406fa23e29ac2af8d9914b62a34549810f150201bc52285110426297c78285b70bf9087e2b8922481930324013421d8f9e04fe1918339064a287c52f813f21fd084e77a880d0f6a0c9477982f905d62a4c52a866f1f1e11cc1498a5b21f62a32104c31506c9081638e870f0d6900d62ea80348407175c80241f585f221149374001800219b20efc0012431076600085ee83a7000430a4145800205120e7c001039d07360008f9c8397000456a41c3800218620ddc00117bd06e60008e14836f000458941b38002128a0d8c00123ed06be0009256835b00046b441ab8002496a0d0c0012379067e000922e82fb000487e417b8002453a050c001014105de000885a82eb00043654169800219120aec0012199009e000802682b700042d0415782ae090c73041579e36091c727414d8c9e140c23b414b829613cc273896e829726042758968828301c466481f5195104f60d381a30c9103ee0ca80fa8133120c04c413986f615aa09ad28104a900de273803682431cfc57741178b4e3eda08ac11b1d1d041e39f8bcc82030cdc5c140fd832a316a07dc731158903de0d381c281cb139c0bb40db864a2792065c00504fe0a0449f40b9864a0bac55540b5816a06840d18079042102d61c1809f816a027c49f800504da37fa05ac00504da225a04fc283000902762c585930bed001632a80048137047c26e40958d120d82011ce49048e3c52009c24304a2396a002c0051166004c46c828d11e1001630d809d0026236447c809f10d6064c1a088cd01361f2c3e187730f6a02d4474800511aa0d946a2809501f20af401140b5802623640c9809b0f8a20cc3e587dd0ee61f1c3d580b90682068c09b851b0d8a02d48aa815b09fa23d415e844f03a23dbc468921111c9025600988d90682064c09a8157012a2c2204fc09f119a02e600988d903460be417588f503a2234204fc09f0f9220ac00988d911e21cf40d081a3051e222c56488dd0c42110431c85e30425027e47c801311b2027c46a832b0f9e33cc476409d91e2186c47c8657002623642ce858b119a19d433d833d013a23b43a3853b10d6064c04d87c5106602d447485270add02d628d81de813b004c46c88f9119a0cf42c5859d0cf6195c0cb809d10d6027c46a86c701361f1441991470a1e144c47481412371026e00988d9067a069c0d1883f05d6026a04fc1a7034a0d4c0d9409d91f2233404e88d5000a23a4222921a813b02bc0a68013060e0d945844013834e068c009809ba2fa2342009d103013a026c00988d50b3a069c47a88cd052a0bbc7ed912b1f95027600988d5119a0cbc19888f9223e21aa04dc09b132623e204dd10311ea196c4664013834e069400989af0635008e0d381a1039a3d3a009c34d11660d4447c88cd034e0694137886b0b3a008c0d0858b0026026c470867b022603ec32f8eb48137026c88b88ec81370d4447c8323034e0694137886b000a23a404f86570cb623d404e809a813f0d4447c81a7034a09bc435800511d2486c22288f0813b1eb43ba81a7034606943a484d1013a1adc18d88d10cfe1a2c19188e5119a11c408b922a8137001447486c50e6214540ca881910aa201c2b486e321c2195c04d88f522aa233204dc3e5087a00144748551034e068c0d2874909a2027435b832111a219fc38e818106de1c2486c842511b900160a580048103021406c407d800201f403691f7014247ea03ec00101ba036c05e80a080eb1754106916880df46044fc40319d52213c71e84c6805b26c4018802d079a0eec7144031805a38841e08e22805b0f241ed83d520c5009619b8b62802b39dc82981511da500160d381a50dae0c82000c02d0b36009415280150d3600c400280011fa900de31389aa805b00b400a81d1072a00040188589072616445698035841a17da016c0310059000600a873b06f600d4446837b006a089400a83991ede01bc00040219ebe1ad2000c0bf06f2005434d80310042165c1ca8001006e00141028781048217348d8827b047a363c7fa82df0b3d01be0b48035806201e4016402f83a63294003401d87ae3ef200ac1af006a048400a8a2f12fe067c0db85e70c72048401a81b900fa257c0188829107a041c3524015835e01bc01780150c3622e400e894e80df00c41c98395087e31e40168fb301a600bc00a807d00620e4c1ca8001006e3834869801d04a202044b04035921e00be00a8121072a0e5c1cc8035005e01bc49986c112fa04544b98451131231e42f383a5213101be03780350b36162403e867300ea045404d406f824200c42cd858900fa19cc01a86590a2e42fc09080310b36162403e867300de00d432c84132165) (ReplayFast.packedGroup 6 0x3fc0a88153052a098c0708103077a0abc61180b71a690a5601a8d090042143c2ad85591b7e12e2131cd1304c6313207fc0ff01be038407187e3155a347a149c06922dd080601a8200841716d410591108523117c06f82a516550a36146829118fe0afc6404291858a0b2c696428d995631d41608cae84d3156c2ae826885130b1c653427f85620ab466742698ba60eda01ac18b006a07de615812e806b07dc01a4259804211e46b9827f1a45076e0c584b5025900d68b78269031e1c8c13d87112202041412c80210e3e17ec92f81db006a07bc0f48caa83b7155c59e855b0ab229cc28981db151a139c6c7427f8b5a0ab4003426f831604b2134c18b258217542fb82598b62008428785870b660962130c58d238d09762ea918a84b70eec6594223877632da0edc55b0ab2157453c83a5151907664fe855b0aba35cc6b283df1b22309a0bcc513133d048e30786fb04be187204bc63d0c7e025c65f4007a55e2df400340b1804211e416891311649025e4f58ca680f7179c2f489a4804300840ed80b11ebe01ec09181c9031604ac684821480f700240c58c2f02f10086111802103b600240ec809700f627f405b8d8e8447076c100c7110e3e1aea0edc1db024607de0c586b28043025c01085570ab215820fac2fd1729076e0ed81c9012e1c8c0c78711220209ec2fc41db83ce02c42d8916f235e00d601a8cd903f2328a0ecc18b03b204ac94a80b08247025c01085570ab2048a0ecc79b016105e60e4820103ee3072091c99b150a145454140978162025c243847b024616f494d8c94824713e404bc0b108de025c058846f0b7a048c94d8c90824702c423781da816300842ab8559024602c40ec817903ea088c28f8c068447155c2ac843f13fd07d62888519140d05e60bc85190aae15642ae89e70a3e2f620ecc1230162155c2ac855d03b2146428f844117b1076609180b1004211040bcc5570ab215744f4851113cd02c60fa817921c6076424f80b083b3327c6da849d03b107d624284831b6a07662078d8082f337046d4849b081e35ba091c0210e22155c2ac81231802186c0bc89f103b226d20bcc7110042048c600861b0aae15640bc851516062fa40ecc28d2202277a0bcc021024630042ab8bef0c362c142ac828d03b2277a091c0210aae15640918d8913dd048e2ab85590a42146c5f340218a1e061401081788163124464a407b8aae156c27984eb17c50086134816300421164287825a8043008403d81231ab6138413480b1048209840b181d480f702c412085af03ea1874388871f0b1a01ec35b8d0c83eb09a41ae83570162090413090e302c615640fa8baf051a2fa20fac2410e46063c06a80d9006a0ffc26d825d04a2090c62541d598ce094466140218aae00840ea8bb103b31c4488041d58aae0084058828d17dd0086010812384d2048c23d84850df63732091d0e304d236e424886fb1b810086871826902c603e405882410aae00841378b8518c6123c69d81231b8212446dc4123a1c647c41128cbf0c960ab468f4021a1c609a405882410aae156428b8b790cbe00841a781f521c6048c6e0847b1b99048e871850f23e21dac8b582ad1a3e11ec69140218ab2155c28b8b7912ea09a40b180b10482063c0c58711030a1c7c1b18bbf04460bac17c82f71732302454b82e505ce048c188829f0392068404983f903b20082058c0b10a1e06140bcc0ad02d902c60ea8269031e062c2ab871f01f2058c87180b106be0d7413f8ad115e6318c2478d3b05d60bdc5718a2305ce08346d840b1a1c609a40b181790162145c0ea8557163e09bc5c283591a76155c5e4818f05ee475455140b183aa05e4134850f031e155c0c28559162a02c41ac816d16f22efc11182f723aa2a5a111d0e303eb07d423d8d3a83eb063c0c581850d0d07560bc82690ab2147428881f5044607541448b1906b22f0a144c35f06ba2bc2111c55b0ab22ff41af8b0c83eb2dfc1af8ace83ab05e4270851104d20c8c0ea835f0ab2157457d92b30ab2157457d873f032e1c7c17582f715c228846e480e5157107560bc84e10a2214741348323031e156458c80b103aa3bac17b91d5153907560c7843d22a505e6134850f0aae156c2ac855d02f22f9c5818bd117c2489c1ac835f17462db45d78bed032e49ac5c881d515060bdc0fa8beb03a207241d28bf683eb065c274868103e907562ab855917ce156c5f0855d17a21c7c42e873f032e07540728b4482f309a4191850f031e155c111828905222c2c058922706b22e9c5b88bb702f20bdc8ea8a8a82f32edc2ad8be516e21cfc364819702f22e5c0c5871f0f9e1f0c3da920921f50a46134835f06460d74576855b16022b2c2ab822305121cfc1ab8ae90d92065c0bc8add0e46062c38f82e5052643ec3da87c3160e1f3c14382f7156a481450e4289960a0d7c5f9422384d20c8c28785570ab606142ae85130d8a2c145e98be30162489c1ac816d174a2dbc5d880f921c61ccc144838f1726088c0e4829106da062c2a6871f1a760b945fb8293084e132c92790fa8523156c2ae917321c60a446c58d8709ee0ffc6c142918ab6155c5f1855d074a2f4a111c18b0aae1c7c174829321f61ee43d3822303a22fc2144c557031e0bdc8ea8a8484ff155c2ad8559161e2c542288b0484df155c2ad85591806302c2288bf284d3)))) (q (q (ReplayFast.packedGroup 6 0x45bc0198dbd1aca13145b54033803200cc6b94019800600a400c916e8113000c20a802880df12242508db9100a3252028c1370e9500ee16c8d22807312cc1374035800e155c2ad855d16ce0e945ba403380120f4c0ec4019895e4a52005c5b70245001e00c80070e32062c0c2871f1a22002c6a480331a5a0b341678cab18fe27d410582e724460fbc18f40338e224404003803919fa000c014800b1a9200d465582d118fe059c37f84071372106401083651a6e11e46988c51060e00ca01cc0070016352401a8cab05a231fc00c8d110622000c01481670e22440412f8360806b00d42da913d1856063c06a4035800e15642ad80191a2236fc69d800b1a9218f41c880030052002402885a3007600d401c8cab13ea44f42468c5100de33f40ce840704ca34dc02786051a621dec3e88d5c80df1c4412b831122020d8a01cc007001600e46a4403b8b76001c0058d49195600e6168848f00423142005c00700323444001802903161c7c01c8f5f03920b9c864800b051a1bf42db87110e3e1aec3af400b800e0064688864b0e3e062c01c8f5f03920b9c1528011054600240d385bf219e071400587230ab61c7c2ae803b02b608646c885e08073062c01c812c80771c640c2822c807316c400380191a22192c0d3800300521c9c38c818b0e22061438f895921921dac25982e7063e17f433d8213000208cc097820d04990066003818b00320ad41598cab03ee27d200cc0071a5a006415c8007031e062c0c28cab0072002434380071856308c08283c91a6900e600382bd1a920ae4655800b801600e4020927a807307242f1800718460f5c6988219226d0066003801918fe001c01c8da5195500e615d8003005225640038d48806b000c37f80288043000c20f8028803334b4003c007003230ac8b740198316001c684812c800f001c0c5871f0032072417380348033001c0c58f5f0b6204b4003801903ce000c01487270e32062c38881850e3e0084259895914360b94173864b0bfa1dac109815b049a08cc18f40078e22440400c82f705f61c7c38886b7000e155c2ad8bbd09ce2f1a00cc06f0072000c0148097199e0b0c65781670032043404480eb000e00ec258825a812f01bc01c808901d6000c0148019058e0afc3128d6102ce001c01d84b10776360201dc18b0075022613f82891a5501be0c58c1b0e3e062c04b82e5000600a4037869d18e901be2ad855d0e3e062c04b82e722e60b943258003005227b432b85570ab20afc04c806f011212cc64a8c91191213145478a95151a066c2a2899c80df000c01489ed0ab61bf41468d571a9e354c25984c500de2a0410f899c81331c7c0c5809705ce00649608f5e812f062c01ac02102590066001802903161c7c0e482e7006a0a3401c86fd012e0b141568751192a31f42d8864b0cf60a942578019190a09a41dd8c88812f1c7c0c581c905ce00d41468003005200e437e8cc318ea0abc653864b054a006404484af1966025c1348222812f00d463a8039000600a414686fd055e329c3258089095e32cc66183d300110226388871f0cee089435d40398072333c1648c7480730b141638c9e806b1c7c0c581c905ce0084003871f03160724173802104fe000c01480350072333c65382c301d632bc0b3812f011200fc65984b1022502260c5855d025e36f41114039800600a40c582c7057e34ac6b080eb02ce00e401dc113007e04ba01cc003005212c46c083bb020a366a01ac71f03160724173802104fe000c01480f90012123c01a82c718e234ac0b280eb218a071c1e98d80806b002407c848f000600a46218ca702ca03ac86281c707a632ca010c003005243244ac8bb9194e0aac65740079b9a0b1c66140038316306c003871f031600d40018f5f03920b9c00480390b4e0664028802108f2156c3a8848f096a36648648c511a6234ec688838b255e026432187d1011234da003c71f031600d40018f5f03920b9c004803903da00840038751040212d486482590d46029c15683d31a2d001e38f818b006a000c7af81c905ce002401c81ed0b4e008423c85ff058a2c943c280df225e1f8c595864b0521000e01d800300720084287855b0ab2001c16382ad012e34aa003c035001200e401d81ff00061c7c38886b50b4e008423c80072556360201dc003006a002401c85a7004211e46988d4900764abc3eb8787016234440fe927e81630084287855b0ab2025e6df84b6800703fc05b8097006a040c3a88021001200e42d3847903fe0b1408b8785225e000c0a880e1083a02c2081c0ff016e00d438f87110d6a00e40048661014e00d438f87110d6a43cc07c848f0012198408182c701c1040e0c7818b030a34d46288d3b0d0e101412a8d3681ff00d438f87110d6a00e41498009184630ec16392aa807300d401c8d0904dd038620e8c70812f34d404b840f1a71025e01a83c3001100e601c80350012008423c8cab19660384667841d012e310c2478151212a0b24110883481c3076c0104039852600d400480e1007227d407f40e1806a002414980e101ff307405b83bd196d038601a800908ae00d44fa8d09001216940108479073a1f5c3b7839b0a1e072407f84bf13d645c405b80e1077a346a070c02108f2038408182af057a352207fc71f03160b9c01a89f5001216940108479073a1f5c3b7839b0526) (q (ReplayFast.packedGroup 6 0x37d478b422d9c9a091c78c42279bb6090c0e691ed1bb1066652681991e5e3dea100c201044609441138e7d078e3a02113c3d3044d088e1118f51078e3d62111c3d307763d8a102cb51236100061368005019e18ac0008204844300ec8b1421f8822208a0fbc1f70b76004c89e8da516b1084e08b83b281130d841b486f501121a220adc6950d22056a101c26d000a0de4118831302ba0022100ce0d04a207fe7bc8f57077a3d820e6cf21048e3952009c241002607040098241039a36545ac41cda502004a089c37902ba04ca00ece03022600747024113877a0efc70540b383861ad201ad1cf219d008e0a180088027008c0ff82410166008c20b8013004607fc1208035190e00f40e68379016a090408991b08027008c20e801323f907b696281ed1be20f747ac41ed879e0f446fc40b3817e02ca01ac0b50692033c30482028047004c12080230c1e084c20781ed1c9602d40ff80bf044200d410f820083db090400980230c1e084c05a81ff017e088401a81ed0401088605a85f504f61c3c38b80cf0c5e000470d41ed8026094c0f68213a24207fa01ac5af0c1e00d20f6c1ed0425083e021805b02f9083680a82d11d8d004e009860f03fe02d412080bf041a02cc10785af006b00d430e40b3816a02ca107c20d082e07fc1278013041a09cc20e808706f202d41208c2d007a0734089c15d022508360ff80bf0026183c05a8241041a16bc30e803504f647546be403586f209cc2ea8034841b07fc05f8251049e02d41208e7b041a17d413d870f0e2e0d24067817b0cce1c0420984191cee0f3c739420d849e09441068e7a816717d413d8617019e05ec33380b2806b17cc0e18034841b094412781ff03da39cc20784031cee10dc03283c31ce907b61e981ec8027093c1218013083a3e9c0ff8b87082e26a41e78d0107a20ee47008dbd1f51080e55b85d9000202ca011c023048a094c72242019e9a094c72a41ff84063474100820f0706080c0ff824101ba103c7a1820d041e07fc1008def07ae3d3210fc3d30b85084e2078f42841f080c68e82010706080c120820f041b083410891ac841f07fc128820101ba103c7398ddd07ae39ea106c5d5016a48cc30785af002e023411c815b1e4a1b5418e420b85923d3a101c1ff04063c541238e49083a3d0c1008def07aa3d22100c0790401080e0ff8243002610747d382031c020f547d6420383fe090c00980d3135210747d383cd1f5907fe127824504a607fc7228417083a3c5c78d83cd1e3d08061c191ac83ff0e0c1209233011634748ea91ac83ef01e410d41eda1a6272a0f3c0eb004d076e79b83c71e7507663768096831b063406c404380f2010a0eac7210e261ada078c0f1014d010e0368042838f3db485982bb1ff1071621f8b4281130224152419d833a11044ec419d96d211145b3418fa36a0d92078c4f309d62dd2021c419081e010c753818f251217ec6de809b0b26163c07841458356009c23b80a3028a0fdc0494199949a0b4415c900281e31344078819f014647ea078c4bb025a03c423b817f02ba0fdc285418f9d4e17542e7859300864a2425a84a9095e17ec337812d02fe061c0c4811902ba00bc051818f03221b64201826683230fdc283418f8b26440c0ef90ee83170ae41628fd4830b14d4096417d8b66029422490a082eb3a7c7d9416580da06bc00480bb019a06840b6413786ee04740044133817e0022030c061088a11048508a7a80c32a7c21f90a114f90176030805d0011048e189808d12a9048636383372209018e5288a3b014e0bcc51f40038006018a08bc0030405044e0018270821b000c09941058006182a081c003046d03fe001881681eb000c1d740e780064002041c003010503860018e0e81bf000c2ef40b78006332a058c00321cd02660018bfa812f000c2e8408980061932037c00302f900ee00180f48073000c8b34035800605d2017c0030ae500a600180e68033000c394400980060642003c00300c60eca001c019000645bc2ad855d07720f346c88d8e800715742ad916f1b2200d400c839b000600a46d68d8f011227f4004802f1b9a00e40378006807345bc1208c7b03a9001e00c839b0aba156c8b78d91006a363c4fe8009000e212404b402f80320e6c2ae855b22de364401a8d8f13fa00240018029031e062c0c285b1183e325425986870072083c1068cc319e2092c01d802e807300d40c2818f0316307c64a86872336330c0fc8711000600a401a8c1f192a25642ae855b22de36446c78385030a063c0c586871aae12cc4f68db900720e941be8a6a805f006400381eb005d025e6158cc2806b00641dd803500120f4c00c4035a2de000c014855d1b7a104c6c3403380b208348e04019800600a420c916f016e359401983a5003236046988099185632cc003855d00f207e4520403380323604698809922de00cc05b8d65012e00d204cc0070e221c7c9568008812f15742ad800716ca10fc8b780690e22178c1f187db102604848808b5c806700648b780070e22156c38f855d1b22359401a84f30d6e029a010c58f0b0e17da00cc0190066008462b40398ab615642ae8a7914ea114453b4033800600a401c8033091e00646b98003005227b46b7855d22de36f46b284c5000e155c2ad8b7509da2daa019c007003235cc24c855b000600a44f68d6f0aba) (ReplayFast.packedGroup 6 0x8429c415b82b606620ebc1ed15b5073e0eb81ce83c7078c56941f19d9a3cfc15c8fd8820701646d340f3955a192c07980ef02060a8a0f6c1ed051e0a1459440418082442c8d785bf0d7107be03391b121dd07b65af8283165903ae0758b8883d30ab475b41e383c640741dd902483cb29741438a2c83c70f1c1e9901683af17ac0eb8bca839f075c537411386ee044a0e6c1cf039a0a3c4cb41e1a1063bec25090c083bf17e451841cf839e278a0eec521153902ce3a080b283b3161c30e407b80f6282c2f589a283af17a42f38a70839f265c14189c2839b265c14289c080b349cc02c9271017e09e2018c4790061070e0e182cb05663b0a0e1cfe305723b6a030c55f00c106ee05a81ce821b20bc19c810c832309dc0ef41778caa05da0bec1bb0385010e0be8042829305240c8413386f204ca091c25f024503fe1bc80fe824b1a5c09240678002019a0e5c2cb059a3b3a0e4c1f517160bd45da408b8116023405840e181c23db200bc01703460b820e2ca8914a629a2044c0f3001100de04486cd006e00120e1c07103e230820e0c02b077634ca0dec1bd03823db41568ff8838300441568ff507723fb20dec1bd01c20ab47f483bb1fe106f600883cd07820ab47f341bb83de01c20dcc0b5035506d67c181f3202500de4538891113600dc450419383262bac4fd868114a906a652b8aa314922a843ca8a6282f730e476b8f4905723f7a012c02516a9036e06d86dc82eb023411f403b897200ec3bc4097812e13020b9c0d1001101761e2805d026607820b8c1631bda07c4783416383d207ec0fc8dfa82b7314c1dd81a88167070c05986e90031056617d8af702af0bdc17e80a6829b00ec23a4143828606c204ac09506d104ee09b808f036100f608b8002801b00f40068026807f02d40b88173007e072a09ac333138d00c6239803081af035c095410d864e0cfc4e241058d9a274a03fc17500fe06d483383c3210501fe72383c100fd040e1ba800880c7294403140fb808a02da044c089037500a60ae8027005204b2008c01107820f347a840e1a3523d4a031c063014e0bf42044097829a12f200bc15b05c9004e0ad91d2800300040098241002e16bc0709103235a0de44e6861d0dea1bb404b85f681c316bc4ae91770dea2ac41b980e081cf023411e40e192ba07648c540cf912a22bc45380fb10cd02260228130802f00040098241002e0dcc8818088819702a405181b8802f005c042c0791c3d005e06580790002004c12080e7008a058c00b8211039201c407081d7017e01bc01491b1004e1c743878349019e05ec1b0808522861ada070c0790026000400b82110baa0382073c07912224ae2070c8c300f2056409740898b5e343458b86f50dda039a030c9e10a42144c500404b8e3a1c3c35b4023889a10d200bc5b5227900467ab83b91ec100360ae8022800307dc00091ad070e003400880d303ee016c0668241000246b488180cf0872347420e90c315320184145827d038a2d22008c1f704820034861805b0002004c1008011081e14d49198123037a02ec00440118022012c00b83c3081e055a027c6fb0b6e041430e40178022005c1de804b845a090c1288e5e806b16dc2c2861c803b16642c5861c802f08cc12182511cb900460e6824304a2398a007c3f321b10036007800d01ba365c06a84490176004488f80348023003c00680d5017a03742248faf06e6000400982410022005c027801d0095013e12081c08097003c06e844901aa02ec6cb8035881e003c00683730002004c12085c1162e001c11b4017801a003c06a8faf0026090410d804f00963e32008c00f01ba11342248241002207040068993001e0374224844d0022003406a80bd1b2e0004009824106ce440410c870b03ca005c2c1858f006a0c82008c00f001a035405e80dd087a3ebc1b980010026090410d81dd040e004400ec74506a2040c11386ed0425004600880892206007452c82ef15490226008910300260c8c00e8a9f13462a9455384f3032a1484316404fa2021c343a28a1b05ca0d9c14e81aa801f1074007400380060ed2007d281001a0dcc20b800e803b0a0451b898f14661b9c51c401194560a04525400f803a000412081ed0992090c2c68bcf17ad0036120800d009e0382006c00103c60044070837701ba004c12085bb0472433c37686f5001a003c9198449042608da008c2410022013c00081e31b2e46b4120821523ca089c00b80d4802300040f18d9701ba46b40098241021a09142dd8da5026a433c830800f00220d849198689011204ec1524245800246b40f1810d0026090411ccd9701ba104c6d2816d06d10436000821523ca37cc128810c83c74a04070c001043646b200ec0011be6090c68e801c802f477c5e0858d01c100060f18017048200048d84237803a091c0864227844e094412381cd045a0f2c6f541e3802e090456f91b08227056c00c410d846e37841eb8bdc81bf0ed479c40c38e82037a000c62f0001005e00982390dda1bd4120860f03ee185c086835112aa005c06184d304da00141bc801904f6056c2ee81e2821b08e400986ff0482048c1bc80bf022602b408680d48227090405f8013024609b400283610462044c054807301a908e612080bf0bea004c0918379001207dc58b83c4807300e40f142379cfa3a041e58dde8467))) (q (q (ReplayFast.packedGroup 6 0x46c280885d00a205da071c01d01c503c66cb807901e2186c07e40f180f203c41b0410d80f2467a07ec36501e3027c0a140e382860d9a06fc1430072019a061ca49132229140ca8354811f0434089407b8a8a3fea007c41d001d01a60478266801f01a403c839f235e01a403c820f001e038c01186b90186042c255840f01b201f406081a3034e01ec28080df1152274a047c06d00e6054c0d3813b011e488c1ba80b0802f45f4130801681cf018c02340e38186042c0348079081e01cc06c80ef0355037e35c80df1f26067485840df8d72071c591903904221c6a061c40f030901ee6c88d8d0d264512034ce1f043e04ba030c1a5034e025405a404f809e179c5d68b8f177a0e345a0405f839e0cec03d404f97562cfc5c6838d1775011e0238de51dd629ac53881cf06a9011e55089a114da2a7c2f3819280833e4c0204043826643ba020d0b721823bec41c8f78807301e4938916900b204cc2c680e6802b01e40398467191a06ac0d887f3028e023402f8124801f12d4257800f015a3ee2007c5bd096a04c403c8043095e12a41cd800f002a04c4039812d016a05740a48023023a047c08c807924ee2ab401c911d00c6011c0f881b502f603f40d4403d809e2c5c34c4015802a003c2de84b5026201e402184af09520e6c4c98039825a046408e8aad026201e493b8023023e06240bf807300d2195c23c81fb0cea01742348039007a0184781820d0186293c0bc89d08073071401c804101e23bdc55f4015801e16f425a813100f2010c0118014807b047c0a580df0292057201cc9d301c50056096811d023e04640c4817f026201e4039811524ee2ab403180150de61bac01c803d008e07c40ed850113a6062a023cf9301e240c2020cf3d1fae40d47658ebd042d005608c811d155a19d4323816e801f16f425a813100f2010c011812d023a04640c3817f00e6045425784a90cde19a402091490f022ab42848197016a1ddc18e815d004a028c20780b5001e011c0e1819d0029070e799817b07b2070a023d053008e06720cbd14900e6440c0b7c17f06d20d9419081a504560572021cf470085011e6ac8ed9008e065a0a1c1470285037e06f8c0509d6300c31b8bf880c3071406f8061047627442f5924880c305bc03040e39df242d47bb90bd03fa038c21841a993a617a40d441c58bf607f47c990bc83532ffc2758c1081fb13cc07e416f888a179c42086a881fb202428a884c812718340494051835205bc530805103ba03f208dd1c7023649c20dad0111e7a0acc7eb419b84d6022e045819e82a3065c0ac8151057239920cbcf4b05723f820add23701d5055605583a282a7069c0f3400d86ea0032070c65508d5004600880e0826b3cac0da411786e602da06fc0df1412283c2898a02821b0d0c086832d13ad037e06f85210a2a303a089c10d16aa04d456340eb822603ac08b820b1d31045e16182c11d49044e10381cb1e820b3c74b40eb858a0afc1638edc818b17c40894015937e054c00a403183ae056c01882a501d6077a035c19903e6274a013c06b1959003e01380c5001d01961b2837500c9031e378811680cb0024104801880bf2e1c02f80650b06031a0a9c15302aa39020b7c16f134905de4c88a49149e265451e40df81be305209cc1cd065204e46a68283166d04e614781e480bf2e1c032817700be09d206dcb1b21f212f2064c215032e03241e983df1c4503260cb907707aa38d2012c025049204e406d40258272009412440c5818a03220cbc3db079a0f64713416182c200220bccaa9154d05c60fb918480a716dc30d841300a5045e33586e9022e074a0accf4b1d320544724415782ae15fa094c1a10251046e2c1858d0b1e1da4009410583920712080c15902e2029c17a8ac281bf146c60440c38a4205e205cc6ff2375015e02b90868167086416a40458b664a6a01bc037025e046c8a89139026e4af41c38067008a09e2044c5e91641011e04482a4806f44e409880f9008e4af401b80df020a1ae432b821b0002288c50c873f032e02cc5148213131a0d04290819b1fba040451090c921ca285a059c0b50d7216dc8a487810166030c30790c922b602e210dc6b917021bec109c10f0d720764620410581be00dc023800114462864513812f144a047408f8a15143e0bcc27485e72061037e8818993162e04bc08d86cd006e011c08283b501be103c4ed40df962e037a106ca5715420bbc52440b99432285450980b9142d0806106820082fb09e403340378bf601148818037170e43ba01bd15101aa011c7ee80a3006d058e0b18a8f09c62a120b1c4e709da2a02022c1a522a204c406a812f008a021c0ae4159944e28541778a12808f04c40ac82130262011c0b185d5227205f402e40038ba6000a0acc13102b235c461f4219839213b427882f1178d0566098804704ba058a0abc15702b22b1a0b8c2fb05da2b9a0b1c17102c637a210ac9ad042a38e41e78e24842b0f741e8908284271ae48f88c3e8317062c7644211855a0b1c801420d940a3d241618f7a840f083479a42019e76403c166903283ff022415341fd9ffe3be415c8f7683b316540ec41c383863d32077c00101dd019e8778067094907ee2c1919881df0014443828511890226077808883f3088c0ff41f78e8e1d0c33b41f58b06163c40541f3988e07f40f98e9283db) (ReplayFast.packedGroup 6 0x323490f870d2202008a005c01b01a201cc004800b023a009605b812c8017006c0688073001202dc00d80d1002e47e421e812d023205fc03c807300120004079800b0f02452488190ef032201740fa8098801700040bf86771326002c02940018d72000404491bf020240c200bc01b01a201e40398009002e047c90f88a9025a1a3c08b809f001d007603c8073022a195401b4017806a090400d80d100f201cc00480b7025a046408e801721a211342c185870b7a484c11082a50d72140416a8024802f006c068800900e602dc096811d006a034c03c8115087a00ec05a838304d600a401c8229045608bc048865702e216dc9388169002e14044ea878102c610ec00e403b801201cc05b803b007a0d6c8818676807b002403980b7025a047407980790016452437d816e80170c8c005867719c6484c379856f0a02033a01dc12d023a046403c8073022a002435c8039070e44041a6870f054206b4938850100d60b545218f9303c100e635c812d023a01e403181e2806f00dc0144017887a1124226801703c6073409c80b3009e49947064017826a0b540238c8b002e416a01bc229020500d6086801b804e00dc0978e1f117a006a013c0af1c3d00960cc8040804703bc06f40158bf60ddc1b98015020a350a00ecb3d039a00746f281070242039200ec1e514c9005e0e785e7155d00565fa82da801f00240d9814c801b18cc052400b8b063e1a004c009001602ac03d400b801601e4077800b00da002408780730439002e00580ad0011002e0048d97236d0026004800b06ee0474041800d00da01cc03c80cd002a17ec0074015823a0ddc09e8028801f003c0048015001b3f74005c009015e002400b80cd00e601b400580b50046021c006815d0039008e0058017070601e402c8066803b00e466f401b814602a40ae4017801602d40988111021606ac00b400b8012003c005810b003601b403c80d3003a02842c9858b0bee004a00ec00b0012006c03c80d300da003c00e912500250076066836106ea01bc0be401b801202bc01b80090016042c08888bd03564ae2005c00b001204c403c9125001e005606980790025002e00a800906c2006c0398079019a015400590ee803700248a080610195005e95c8008802b02bc004401380b601fa004c013030e002405a80bd0176067c0964013801202d408a80d500e601e4009801506ee04dc014808d233e09aa00ac0090706004c00480b5002a1ab408f812d002e12b48a288a908ca1c84063922c802f035403c800f001204540098015023e04b408580b5033e467c00d801709ba0ec435c4017848211e40318016802b004c12080d500f2045400480b5001e11e48cf80150216067c00e8023155a19bc662802504d6022c01583e1004d008e00e8009016a045400a80d500f2467c00981d50335007600480b5022a00540cf810b01aa049c03c919f0026018c00e8aad09663314135803d0c1e05d404586870e260f842b789d2803b01e403180b5022a067c0858241001e11e400b801b82b601a4791401581aa01e48cf801300e6002405a800f025a04640ae8015003608a4115805f01b20a843378413004a075c00e81cd02a207a40ac401d95ea075a00dc12d0232045400781b700be19a40a28316802b002405a80d500e604b40ae8079233e004c06c826b087a08ac011803a8027035400480b50026006c1bb8014803700241c18013023e035403c80428027008c06a807900e606fc00480b5003a047409b812d0286006c2db876b0025006e05a813702860e0c03c80510002006a00ec00907060354007800900e601e400e8115016a00f4877401d837e04b40bf8119006a12f404b90f9063a007402fc1ed0d7100d608c817f037e02d42db8aad006a19bc3348b17075a18340db4035806a014e8b2801c802b005486f405186ee3e3c35c802103fd006e00d8b1d0401010e42b8066807b01e41bc808b020500ee031803b01d64a0c2fd8af500be07c201dc5fb014e3e4c7668e6f2026030c0a78401051e271a00bc5fb1f26129a009c013139a005a00dc01b0002055a00ec5fb00c6006c0f88af5011e022200dc5fb1f26044c809400980460022005c137040603fa004ce1f00f201b40078009030e02ec06880c1025a067c2c9858b003617dc03f40098012097c1328e1f00f20144191800f026e036402c843d00160dcc1ad834d2206449405887f301b6014c280806b02ed002e00587210e261c940c4861b00c9002e05887f30172104c1ff818f0075002670f807300a2003c01e8009030e046408f812701722c5c0ec801d0a720574005809280130dcc0368009025a02ec0cf8993003900f670f807900a2003c01e8377023a04dc099817317b602ec20d83fb08420fd41b4811d0dea1bb430b8061018900f670f8051001e02540688413007a184c0ea80b1098100f604a84131c3e01e40398051001e0ffc02181890232047c0938779098202e487791b508d2038401e404380f2010a04ace1f00e601b402880d90a6a02ec096819f02a6069404a40cf93a6039a028c02300a102260448d7680a301440868d9681131c0c044405181e2365c191812319f6264c071834d22021c34395843d1326440c03c9125040a05fc224812d00a2068c00d8501243e052c067405180f2060c0c0817f03660142072ca7f1472039454a405181f2)) (q (ReplayFast.packedGroup 5 0xb52006c00b00020dd41bb800324460dcc004804d03aa17ec03180151b8e343c6a38017014e00ac15d87a31951002e00280ad0109000e00280ad000a00040c1816d08260632000c005015a00040428003013a002c03680d9000a061c05d81a10259000e0428001000a02742fd800b01a206bc88180b1026e05ac03a8067000a0004615809d035e04dc00480210fe6000c05885fb22064a2400e835f044a00c2005c001010a027400280d51f5e02ec05e8128800f4a6486e4001800a02b400d807300da00140048001001a049c084800b007e05940af85930b162f6c00383a100fd00360c28001803601b4002800901a2000405880f502be00fa000c01b0002001400483a1081a162c23681648003006c036800500e606ec06880790012003407781af027e04dc3f9800119c61bf43d4910322d2019a006c01b00da001403981bb01a201e400481550eda0d7c0968119023e0474150801d001a49dc3d492c319f2077c0eb81e303f20b141568ebf1d7211f4760400d8d72018c02d81e28017059c0dc8160800b002400580050e260624038804d01d2004c00d8079251217ec0ea812d0b62466c7a3809b02c607040f58010800b003405f800b001e01cc036826d000a007c00c8028803f002c006800f017e09b40028079003e01cc03691ff004600a200fc00d001602bc890400d8026003c03c85fb2206003c03c800d21dd003e0098009001e0114009800f0016002443080dd01f603048af802c801b004c0058009001a16cc94480450092035a006c013004e01e42fd91030026009c615803300f217ec0e8800b013a0084039806d001201f400f8119005204b406080f701da00346de8025005e1ba4112402583be075c0de8056804702fc08180d9046a08c431d4019810202c2009c01900f201cc0058009085a004a00cce1f083a002c064400f8016208c095400b80160dcc1bc800f00324af4005401980f243ba007c00b009a062439080090032003c03c80230b6204b47a3919b243e0f842268162804701e40ea85fa8033002c026818906f20dcc004800f00f204b403b81df0032005c01587a30282113416a4017892a005a00cc077009a1c4c8cd814120120b5200bc3d31ba9003e00580af258d002e08a801b00e601e4068800b0bf6008404e91250052003c86b801700ce07bc2ea808d00b9003e08f800f08c9005e00d80790016002400b85fb0d5e16c405286b100320084374867a802f006c03c800b0bf6026c01a80d1022a01cc04e8029003e449401080092512012c0d6803303a202dc018400b8036034403980090016047c012400b80362cc400d80d100f2005c005811f0fe6) (ReplayFast.packedGroup 1 0x2400280010006002c006919b009a003c2d8800700423d1c112809b0a820f840b1400f809a01dc0a086770a82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26453 : (runProg 6 (evenMask 217) (s26453,get4 s26453 0) p26453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h88 h90 h92 h100 h102 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7624 u108 108),(R u1 Z4 1)⟩,⟨Z986,(R Z5184 u120 120),Z986,Z986⟩,⟨(R u102 Z1954 102),Z5858,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2712 49),Z6782,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4180 u120 120),(R Z7759 u108 108),(R u1 Z213 1)⟩,⟨(R u24 Z1186 24),Z5292,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2140,Z6128,Z2140,Z2140⟩,⟨(R u63 Z3024 63),Z6998,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4380 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1416,Z5397,Z1416,Z1416⟩,⟨Z2326,Z6312,Z2326,Z2326⟩,⟨Z3226,Z7169,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z748 79),Z4714,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R (R Z5581 u90 90) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2524 49),Z6568,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7302 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R Z7652 u92 92),(R u65 Z30 65)⟩,⟨Z1044,Z5203,Z1044,Z1044⟩,⟨(R u102 Z1972 102),(R Z5982 u92 92),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z2814 63),Z6839,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u72 Z276 72),Z4230,Z7791,(R u72 Z276 72)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z6170,Z2156,Z2156⟩,⟨Z3087,(R Z7048 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),Z4464,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5415 u120 120),Z1499,Z1499⟩,⟨Z2364,(R Z6430 u108 108),Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z7199,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5069,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1762 u100 100),Z5662,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6612 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3555,(R Z7425 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7696,(R u65 Z64 65)⟩,⟨Z1076,(R Z5227 u90 90),Z1076,Z1076⟩,⟨(R u36 Z2036 36),Z6034,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2926 49),Z6894,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4298,(R Z7847 u108 108),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1300,Z5326,Z1300,Z1300⟩,⟨(R Z2188 u108 108),(R Z6214 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7102 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4544 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5462,Z1516,Z1516⟩,⟨Z2390,(R Z6480 u92 92),Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R Z7237 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z912 u90 90),Z5091,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1823 36),(R Z5744 u120 120),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2577 113),Z6672,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3613,Z7471,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,Z7731,(R u65 Z128 65)⟩,⟨(R u118 Z1112 118),Z5253,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2109,Z6078,Z2109,Z2109⟩,⟨Z2986,Z6939,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),Z4342,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u92 92),Z5347,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨(R Z3199 u54 54),Z7131,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z704,(R Z4664 u120 120),Z704,Z704⟩,⟨(R Z1547 u90 90),(R Z5540 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2465,Z6532,Z2465,Z2465⟩,⟨Z3376,(R Z7260 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z966,Z5143,Z966,Z966⟩,⟨(R u36 Z1843 36),Z5838,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3665,Z7584,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,Z7631,(R u1 Z15 1)⟩,⟨Z999,Z5188,Z999,Z999⟩,⟨(R u102 Z1959 102),Z5864,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6788 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4192,Z7765,(R u65 Z227 65)⟩,⟨(R u24 Z1193 24),Z5296,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z7022 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4404 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,Z5401,Z1452,Z1452⟩,⟨Z2344,(R Z6332 u108 108),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7181,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4728 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,(R Z5586 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6578,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R Z7340 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R Z7668 u92 92) u108 108),Z35⟩,⟨Z1052,Z5207,Z1052,Z1052⟩,⟨Z1989,Z5994,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z6849,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4242 u120 120),(R Z7809 u108 108),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1287,Z5312,Z1287,Z1287⟩,⟨Z2170,(R Z6186 u92 92),Z2170,Z2170⟩,⟨Z3095,Z7062,Z3095,Z3095⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4488,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1503,(R Z5420 u90 90),Z1503,Z1503⟩,⟨(R u102 Z2376 102),Z6440,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3263 127),Z7218,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z864,Z5073,Z864,Z864⟩,⟨(R u36 Z1773 36),Z5728,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2549 49),Z6632,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,Z7435,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7702,(R u65 Z68 65)⟩,⟨Z1081,(R Z5231 u90 90),Z1081,Z1081⟩,⟨(R u102 (R u72 Z2060 72) 102),Z6042,(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,⟨(R u113 Z2946 113),Z6906,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4306,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R Z5332 u90 90),Z1304,Z1304⟩,⟨Z2193,Z6222,Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R (R Z7113 u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,(R Z5503 u120 120),Z1520,Z1520⟩,⟨(R u102 Z2394 102),(R Z6492 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3297 127),(R Z7243 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z917,(R Z5108 u90 90),Z917,Z917⟩,⟨(R u36 Z1827 36),Z5749,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2606 49),(R Z6680 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3617,Z7485,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z4128,Z7737,Z141⟩,⟨(R u118 Z1122 118),Z5261,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2115,Z6088,Z2115,Z2115⟩,⟨Z2994,Z6962,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5356,Z1393,Z1393⟩,⟨Z2248,Z6266,Z2248,Z2248⟩,⟨(R u118 Z3208 118),(R Z7140 u108 108),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z717,Z4678,Z717,Z717⟩,⟨(R Z1552 u90 90),(R (R Z5563 u90 90) u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2478,Z6540,Z2478,Z2478⟩,⟨Z3415,(R Z7267 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u24 Z971 24),Z5168,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1892 u38 38),(R Z5844 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2666 36),Z6748,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3683,Z7590,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7639 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5193,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u102 Z1963 102),(R Z5869 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2745 113),(R Z6813 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4202,Z7775,(R u65 Z239 65)⟩,⟨(R u24 (R Z1203 u8 8) 24),(R Z5300 u120 120),(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨Z2148,Z6148,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R Z7030 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4415 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1478,(R Z5405 u120 120),Z1478,Z1478⟩,⟨Z2349,(R Z6404 u92 92),Z2349,Z2349⟩,⟨(R u127 Z3251 127),Z7187,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5059 u90 90),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5633,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6586,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,(R Z7357 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R (R Z7679 u92 92) u108 108),(R u1 Z40 1)⟩,⟨Z1063,Z5215,Z1063,Z1063⟩,⟨Z2004,Z6008,Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R Z6858 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4252,(R Z7824 u108 108),(R u102 Z293 102)⟩,⟨Z1292,Z5316,Z1292,Z1292⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨Z3108,Z7076,Z3108,Z3108⟩⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4508,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,⟨Z1507,(R Z5430 u90 90),Z1507,Z1507⟩,⟨(R u102 Z2382 102),(R Z6456 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),Z7224,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z885,Z5077,Z885,Z885⟩,⟨(R Z1813 u100 100),Z5734,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),Z6642,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3582,Z7444,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7713 u108 108),Z88⟩,⟨(R u24 Z1088 24),Z5236,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2084,(R Z6056 u92 92),Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6911,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4318,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1308,(R Z5336 u90 90),Z1308,Z1308⟩,⟨Z2211,Z6234,Z2211,Z2211⟩,⟨(R u127 Z3154 127),Z7118,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1530,(R Z5519 u90 90),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6504,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7248,Z3324,Z3324⟩⟩,⟨⟨Z940,(R (R Z5112 u90 90) u120 120),Z940,Z940⟩,⟨(R u36 Z1831 36),Z5818,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2622 113),Z6692,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,(R Z7571 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4140,Z7744,(R u76 Z175 76)⟩,⟨Z1167,Z5266,Z1167,Z1167⟩,⟨Z2131,Z6100,Z2131,Z2131⟩,⟨Z3008,(R Z6981 u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R Z4358 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5368,Z1399,Z1399⟩,⟨(R u36 Z2256 36),(R Z6276 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u118 Z3214 118),(R Z7153 u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z721 u80 80),Z4688,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5571 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u80 80),(R Z6550 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3452,Z7277,Z3452,Z3452⟩⟩,⟨⟨(R u24 Z976 24),(R Z5175 u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1899 102),Z5848,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2688,Z6754,Z2688,Z2688⟩,⟨Z3701,Z7598,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R Z7646 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5197,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5956,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 Z2797 118),Z6830,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4212,Z7784,(R (R Z270 u8 8) u38 38)⟩,⟨Z1260,(R Z5304 u120 120),Z1260,Z1260⟩,⟨Z2152,Z6158,Z2152,Z2152⟩,⟨Z3068,Z7042,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4444,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,Z5411,Z1494,Z1494⟩,⟨Z2355,Z6414,Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7193,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5065,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5643,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6598,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,(R Z7383 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7690,(R u1 Z44 1)⟩,⟨Z1071,Z5221,Z1071,Z1071⟩,⟨Z2028,Z6020,Z2028,Z2028⟩,⟨(R Z2880 u54 54),(R Z6875 u108 108),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z4284,(R Z7836 u108 108),(R u15 Z320 15)⟩,⟨Z1296,Z5322,Z1296,Z1296⟩,⟨(R Z2184 u108 108),Z6202,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7097,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1511,Z5453,Z1511,Z1511⟩,⟨Z2386,(R Z6468 u92 92),Z2386,Z2386⟩,⟨(R u63 Z3271 63),(R Z7231 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z889,Z5083,Z889,Z889⟩,⟨(R u36 Z1819 36),Z5739,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6656 u108 108),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3593,Z7454,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z7722,(R u65 Z117 65)⟩,⟨Z1108,(R Z5244 u120 120),Z1108,Z1108⟩,⟨Z2096,Z6066,Z2096,Z2096⟩,⟨Z2977,(R Z6934 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4326,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1343,Z5341,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6248 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z7124,Z3175,Z3175⟩⟩,⟨⟨Z693,Z4653,Z693,Z693⟩,⟨Z1540,(R Z5530 u90 90),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6518,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z7254,Z3352,Z3352⟩⟩,⟨⟨Z951,Z5133,Z951,Z951⟩,⟨(R u36 Z1835 36),Z5828,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2633 113),Z6714,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3654,(R Z7575 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4164,Z7753,(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1179 u88 88),Z5287,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R Z6987 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨Z1407,Z5372,Z1407,Z1407⟩,⟨Z2301,Z6290,Z2301,Z2301⟩,⟨(R u118 Z3220 118),(R Z7163 u108 108),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4700 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z6556,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7284 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u24 Z981 24),Z5179,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1907 102),Z5853,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2697 u100 100),Z6761,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3718,(R Z7613 u108 108),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7626 u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z987 24),Z5185,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5859,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2717 49),Z6783,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4184,(R Z7760 u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1187 24),Z5293,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2141,Z6130,Z2141,Z2141⟩,⟨(R u63 Z3025 63),(R Z7004 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4392 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1418 u12 12),Z5398,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2327,Z6316,Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z7171,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R Z5582 u90 90),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2525 113),Z6572,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R Z7332 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R (R Z7655 u92 92) u108 108),(R u65 Z31 65)⟩,⟨Z1046,Z5204,Z1046,Z1046⟩,⟨Z1978,(R Z5984 u92 92),Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6841,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4232,(R Z7803 u108 108),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1283 u90 90),Z5309,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2167,Z6172,Z2167,Z2167⟩,⟨Z3091,Z7050,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),Z4468,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R Z5416 u120 120),Z1500,Z1500⟩,⟨Z2367,(R Z6432 u108 108),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7215 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5070 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3560,(R (R Z7429 u92 92) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,Z7697,(R u65 Z65 65)⟩,⟨(R u24 Z1077 24),(R Z5228 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2038,Z6036,Z2038,Z2038⟩,⟨(R u49 Z2932 49),Z6895,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4300,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1301,(R Z5327 u90 90),Z1301,Z1301⟩,⟨Z2189,(R Z6216 u108 108),Z2189,Z2189⟩,⟨(R u63 Z3126 63),Z7104,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,(R Z5485 u120 120),Z1517,Z1517⟩,⟨(R u102 Z2391 102),(R Z6482 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3293 127),Z7238,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z913,(R Z5099 u120 120),Z913,Z913⟩,⟨(R u36 Z1824 36),Z5746,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,(R Z6674 u108 108),Z2594,Z2594⟩,⟨Z3614,(R Z7474 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,Z7734,(R u65 Z129 65)⟩,⟨Z1119,Z5254,Z1119,Z1119⟩,⟨Z2110,Z6080,Z2110,Z2110⟩,⟨Z2989,Z6943,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4344,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1389 u92 92),Z5348,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2244 36),Z6260,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3200,(R Z7132 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨(R Z1548 u90 90),(R Z5541 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2475,Z6534,Z2475,Z2475⟩,⟨Z3378,Z7262,Z3378,Z3378⟩⟩,⟨⟨Z967,(R Z5145 u120 120),Z967,Z967⟩,⟨(R u36 Z1844 36),Z5839,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2647,(R Z6726 u108 108),Z2647,Z2647⟩,⟨Z3666,Z7585,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7633 u92 92),(R u1 Z18 1)⟩,⟨Z1000,(R Z5190 u120 120),Z1000,Z1000⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5865,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6790,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,Z7770,(R u65 Z232 65)⟩,⟨(R u24 Z1195 24),Z5297,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z7026,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4408 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1469,Z5402,Z1469,Z1469⟩,⟨Z2345,Z6336,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7183 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4732,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6580,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R Z7348 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R (R Z7673 u92 92) u108 108),(R u1 Z36 1)⟩,⟨Z1057,(R Z5208 u90 90),Z1057,Z1057⟩,⟨Z1990,Z5996,Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R Z6851 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4244 u120 120),(R Z7811 u108 108),(R u72 Z287 72)⟩,⟨Z1289,(R Z5313 u90 90),Z1289,Z1289⟩,⟨Z2171,(R Z6188 u92 92),Z2171,Z2171⟩,⟨Z3096,(R Z7063 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4492,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1504,(R Z5424 u90 90),Z1504,Z1504⟩,⟨(R u102 Z2379 102),Z6448,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3264,Z7220,Z3264,Z3264⟩⟩,⟨⟨Z875,(R Z5074 u90 90),Z875,Z875⟩,⟨(R u36 Z1774 36),(R Z5729 u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2550 49),(R Z6633 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7437,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7706,(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5232 u90 90) u120 120),Z1082,Z1082⟩,⟨(R u72 Z2065 72),Z6044,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u113 Z2947 113),Z6907,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4308,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1305,(R Z5333 u90 90),Z1305,Z1305⟩,⟨Z2203,Z6224,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R Z7114 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4632,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,(R Z5506 u120 120),Z1525,Z1525⟩,⟨Z2397,Z6494,Z2397,Z2397⟩,⟨(R u127 Z3300 127),Z7244,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z922,(R Z5109 u90 90),Z922,Z922⟩,⟨(R u36 Z1828 36),(R Z5750 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2608 49),(R Z6686 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3618,(R Z7567 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4130,Z7738,(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1123 u88 88),Z5262,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2116,Z6090,Z2116,Z2116⟩,⟨Z2997,(R Z6973 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5365,Z1395,Z1395⟩,⟨(R u36 Z2250 36),Z6270,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3210,Z7144,Z3210,Z3210⟩⟩,⟨⟨(R Z718 u80 80),Z4680,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5566 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2479,Z6542,Z2479,Z2479⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩,⟨⟨Z972,Z5172,Z972,Z972⟩,⟨(R Z1893 u38 38),Z5845,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2667 36),Z6749,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3684,Z7591,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7640 u92 92),(R u65 Z22 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5194 u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5870 u120 120),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z6824 u92 92) u108 108),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z244,Z4204,(R Z7777 u108 108),Z244⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2149,(R Z6150 u108 108),Z2149,Z2149⟩,⟨(R u127 Z3061 127),Z7037,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4420 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,Z5406,Z1481,Z1481⟩,⟨Z2351,Z6408,Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z7190 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5060,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5634,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6588,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,Z7361,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R (R Z7681 u92 92) u108 108),(R u1 Z41 1)⟩,⟨Z1064,Z5218,Z1064,Z1064⟩,⟨Z2024,(R Z6010 u108 108),Z2024,Z2024⟩,⟨(R Z2855 u120 120),(R Z6864 u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z300,Z4254,(R Z7826 u108 108),Z300⟩,⟨Z1293,Z5319,Z1293,Z1293⟩,⟨Z2181,Z6196,Z2181,Z2181⟩,⟨(R Z3118 u108 108),(R Z7077 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨Z1508,Z5431,Z1508,Z1508⟩,⟨(R u102 Z2383 102),(R Z6458 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),Z7226,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z886,Z5080,Z886,Z886⟩,⟨(R Z1814 u100 100),(R Z5735 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2570 113),Z6644,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3585,Z7446,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7714,(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),Z5240,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2087,Z6058,Z2087,Z2087⟩,⟨(R u113 Z2958 113),(R Z6912 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4320,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1311,(R (R Z5337 u90 90) u120 120),Z1311,Z1311⟩,⟨Z2212,Z6242,Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z7121,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,Z4648,Z690,Z690⟩,⟨Z1534,(R Z5520 u90 90),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6512,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7250,Z3325,Z3325⟩⟩,⟨⟨Z941,(R Z5113 u90 90),Z941,Z941⟩,⟨(R u36 Z1832 36),Z5819,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2623 113),Z6700,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7572 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4144,Z7747,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1168,Z5267,Z1168,Z1168⟩,⟨Z2133,Z6102,Z2133,Z2133⟩,⟨Z3012,Z6982,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z5369,Z1401,Z1401⟩,⟨(R u36 Z2259 36),Z6278,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3216,Z7157,Z3216,Z3216⟩⟩,⟨⟨(R Z723 u80 80),Z4692,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5572 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6552 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3456,(R Z7278 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z977 24),Z5176,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1901 102),Z5849,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6755,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3703,Z7599,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R Z7647 u92 92) u108 108),(R u65 Z26 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5200,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u102 Z1968 102),Z5960,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6832,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4222,(R Z7787 u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨Z1261,Z5305,Z1261,Z1261⟩,⟨Z2153,Z6160,Z2153,Z2153⟩,⟨Z3071,Z7043,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4448,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,(R Z5412 u120 120),Z1495,Z1495⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7195,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6600,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,Z7387,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7691,(R u1 Z45 1)⟩,⟨Z1072,(R Z5222 u90 90),Z1072,Z1072⟩,⟨Z2029,Z6028,Z2029,Z2029⟩,⟨Z2912,(R Z6877 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4288,Z7839,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1297,Z5323,Z1297,Z1297⟩,⟨(R Z2185 u108 108),Z6204,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7098,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4536,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,Z5457,Z1512,Z1512⟩,⟨Z2387,(R Z6472 u92 92),Z2387,Z2387⟩,⟨(R u63 Z3272 63),(R (R Z7233 u92 92) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z902,(R Z5085 u120 120),Z902,Z902⟩,⟨(R u36 Z1820 36),(R Z5740 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6660,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3595,(R Z7456 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R Z7724 u108 108),(R u65 Z118 65)⟩,⟨(R u118 Z1109 118),Z5245,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2102,Z6068,Z2102,Z2102⟩,⟨Z2978,Z6935,Z2978,Z2978⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4328,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1364,Z5344,Z1364,Z1364⟩,⟨(R Z2238 u108 108),Z6250,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z7125,Z3177,Z3177⟩⟩,⟨⟨Z694,Z4656,Z694,Z694⟩,⟨Z1541,(R Z5531 u90 90),Z1541,Z1541⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6520,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,Z7256,Z3372,Z3372⟩⟩,⟨⟨Z952,(R Z5135 u120 120),Z952,Z952⟩,⟨(R u36 Z1836 36),Z5830,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2634 113),Z6716,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3656,(R Z7577 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z4168,(R Z7754 u108 108),Z194⟩,⟨(R Z1180 u88 88),Z5288,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2137,Z6112,Z2137,Z2137⟩,⟨(R Z3016 u90 90),Z6989,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z478,Z4368,Z478,Z478⟩,⟨Z1409,Z5392,Z1409,Z1409⟩,⟨Z2312,Z6292,Z2312,Z2312⟩,⟨(R u118 Z3221 118),(R Z7164 u108 108),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4704,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,(R (R Z5578 u90 90) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6558,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R Z7286 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u24 Z982 24),Z5181,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1923,Z5855,Z1923,Z1923⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6767 u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3719,Z7617,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7627,(R u1 Z9 1)⟩,⟨(R u24 Z988 24),Z5186,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1957 102),Z5862,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2719 49),Z6784,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4188,(R Z7762 u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1189 24),Z5294,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2142,Z6132,Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z7006,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R Z4396 u90 90),Z484,Z484⟩,⟨(R Z1420 u12 12),Z5399,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z7175,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5583 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2526 113),Z6574,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R Z7338 u92 92) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7657 u92 92),(R u65 Z32 65)⟩,⟨Z1048,(R Z5205 u120 120),Z1048,Z1048⟩,⟨Z1980,Z5990,Z1980,Z1980⟩,⟨(R u63 Z2820 63),(R Z6843 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u72 Z284 72),Z4236,Z7807,(R u72 Z284 72)⟩,⟨(R Z1285 u90 90),(R Z5310 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2168,Z6174,Z2168,Z2168⟩,⟨Z3092,Z7052,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),Z4472,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5418 u90 90),Z1501,Z1501⟩,⟨(R Z2373 u38 38),Z6436,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3261 127),Z7216,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5071,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1770 36),Z5689,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2544 49),Z6618,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3561,(R Z7433 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7700 u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z1078 24),(R Z5229 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u36 Z2047 36),Z6038,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2940 113),Z6902,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4302 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1302,(R Z5328 u90 90),Z1302,Z1302⟩,⟨Z2191,Z6218,Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4552,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z5489,Z1518,Z1518⟩,⟨(R u102 Z2392 102),(R Z6484 u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3294 127),Z7239,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z5103 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1825 36),(R Z5747 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2597 49),(R Z6676 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,Z7478,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3958,Z7735,(R u65 Z130 65)⟩,⟨(R u118 Z1120 118),(R Z5255 u120 120),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2112,(R Z6082 u108 108),Z2112,Z2112⟩,⟨Z2990,Z6960,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1390 u92 92),(R Z5349 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2245,Z6262,Z2245,Z2245⟩,⟨(R Z3201 u54 54),Z7136,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z715,Z4672,Z715,Z715⟩,⟨(R Z1549 u90 90),(R Z5560 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2476,Z6536,Z2476,Z2476⟩,⟨Z3380,Z7264,Z3380,Z3380⟩⟩,⟨⟨Z969,Z5147,Z969,Z969⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u36 Z2653 36),Z6728,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3670,Z7587,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7636 u92 92),(R u65 Z19 65)⟩,⟨Z1006,(R Z5191 u120 120),Z1006,Z1006⟩,⟨(R u102 Z1961 102),(R Z5867 u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6808,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4196,(R Z7771 u108 108),(R u65 Z237 65)⟩,⟨(R u24 Z1197 24),Z5298,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2146,Z6144,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z7027 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4412 u90 90) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1470,Z5403,Z1470,Z1470⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7184,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5057,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5605 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6582 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3501,Z7350,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7677 u92 92),(R u1 Z38 1)⟩,⟨Z1058,Z5210,Z1058,Z1058⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6852,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4248,(R Z7818 u108 108),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1290,Z5314,Z1290,Z1290⟩,⟨Z2172,Z6190,Z2172,Z2172⟩,⟨Z3097,Z7067,Z3097,Z3097⟩⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4496,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨Z1505,(R (R Z5428 u90 90) u120 120),Z1505,Z1505⟩,⟨Z2380,(R Z6452 u92 92),Z2380,Z2380⟩,⟨(R u63 Z3265 63),Z7221,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z881,Z5075,Z881,Z881⟩,⟨Z1783,Z5730,Z1783,Z1783⟩,⟨(R u49 Z2551 49),(R Z6636 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,(R Z7439 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7707 u108 108),(R u65 Z70 65)⟩,⟨Z1084,(R Z5233 u90 90),Z1084,Z1084⟩,⟨(R u102 (R u72 Z2071 72) 102),Z6052,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R u113 Z2953 113),Z6908,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4314 u90 90),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1306,(R Z5334 u90 90),Z1306,Z1306⟩,⟨Z2204,Z6230,Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z7115 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨Z1528,(R Z5507 u120 120),Z1528,Z1528⟩,⟨Z2401,Z6496,Z2401,Z2401⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩,⟨⟨Z938,(R Z5110 u90 90),Z938,Z938⟩,⟨(R u36 Z1829 36),(R Z5751 u120 120),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2610 49),(R Z6688 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7568 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4132,Z7740,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨Z2125,Z6092,Z2125,Z2125⟩,⟨Z3002,(R (R Z6977 u92 92) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5366,Z1396,Z1396⟩,⟨(R u36 Z2253 36),Z6272,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u118 Z3212 118),Z7146,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4684 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5567 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6546,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3418,(R Z7273 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z974,Z5173,Z974,Z974⟩,⟨(R Z1894 u38 38),Z5846,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2669,(R Z6752 u92 92),Z2669,Z2669⟩,⟨Z3686,(R Z7592 u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7642 u92 92),(R u65 Z23 65)⟩,⟨(R Z1019 u88 88),Z5195,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u102 Z1965 102),Z5871,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u118 Z2788 118),(R Z6826 u92 92),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z247,Z4206,Z7779,Z247⟩,⟨Z1236,Z5302,Z1236,Z1236⟩,⟨Z2150,(R Z6152 u108 108),Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z7040,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4428,Z512,Z512⟩,⟨Z1483,Z5408,Z1483,Z1483⟩,⟨Z2352,Z6410,Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z7191,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5061,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5636,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6590,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,(R Z7365 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7682 u92 92),(R u1 Z42 1)⟩,⟨Z1065,(R Z5219 u120 120),Z1065,Z1065⟩,⟨Z2025,Z6016,Z2025,Z2025⟩,⟨(R u24 Z2866 24),Z6866,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4260 u90 90),(R Z7833 u108 108),(R u15 Z315 15)⟩,⟨Z1294,Z5320,Z1294,Z1294⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨(R Z3119 u92 92),Z7081,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5443,Z1509,Z1509⟩,⟨Z2384,(R Z6460 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7227 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z887,Z5081,Z887,Z887⟩,⟨(R Z1815 u100 100),Z5736,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2571 113),Z6652,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3589,(R Z7448 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7715,(R u1 Z92 1)⟩,⟨Z1093,Z5241,Z1093,Z1093⟩,⟨Z2090,Z6062,Z2090,Z2090⟩,⟨Z2961,Z6914,Z2961,Z2961⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4322,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1314,(R Z5338 u90 90),Z1314,Z1314⟩,⟨Z2214,Z6244,Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z7122,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,Z4650,Z691,Z691⟩,⟨Z1535,(R Z5521 u90 90),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6514 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z7251,Z3326,Z3326⟩⟩,⟨⟨Z948,(R Z5114 u90 90),Z948,Z948⟩,⟨(R u36 Z1833 36),Z5824,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2624 113),Z6706,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,(R (R Z7573 u92 92) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4148,(R Z7749 u108 108),(R u72 Z179 72)⟩,⟨(R Z1176 u88 88),Z5285,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z6104,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6983,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R Z5370 u120 120),Z1403,Z1403⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨(R u118 Z3218 118),(R Z7158 u108 108),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4694,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6553,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7282,Z3458,Z3458⟩⟩,⟨⟨Z979,Z5177,Z979,Z979⟩,⟨(R u102 Z1905 102),(R Z5850 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2695 u120 120),Z6757,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3706,(R Z7600 u108 108),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7649 u92 92),(R u65 Z27 65)⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5964,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R (R u118 Z2801 118) u120 120),(R Z6834 u108 108),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z4224,(R Z7788 u108 108),(R Z272 u38 38)⟩,⟨Z1273,Z5306,Z1273,Z1273⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨Z3085,Z7044,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4456,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,Z5413,Z1496,Z1496⟩,⟨Z2360,Z6420,Z2360,Z2360⟩,⟨(R u127 Z3257 127),Z7196,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5067,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5648,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3546,(R Z7389 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7692 u108 108),(R u65 Z62 65)⟩,⟨Z1074,(R Z5223 u90 90),Z1074,Z1074⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6878,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4292,(R Z7843 u108 108),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1298,(R Z5324 u120 120),Z1298,Z1298⟩,⟨(R Z2186 u108 108),Z6210,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7100,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,Z5460,Z1513,Z1513⟩,⟨(R u102 Z2388 102),(R (R Z6474 u92 92) u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3273 63),(R Z7234 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z903,(R Z5088 u90 90),Z903,Z903⟩,⟨(R u36 Z1821 36),Z5741,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2575 113),Z6664,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3596,Z7458,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7726 u108 108),(R u65 Z126 65)⟩,⟨Z1110,Z5247,Z1110,Z1110⟩,⟨Z2107,Z6074,Z2107,Z2107⟩,⟨Z2981,Z6936,Z2981,Z2981⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4338,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1366,Z5345,Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z6254,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,Z7127,Z3196,Z3196⟩⟩,⟨⟨Z695,Z4657,Z695,Z695⟩,⟨Z1542,(R Z5536 u90 90),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6522,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,Z7257,Z3373,Z3373⟩⟩,⟨⟨Z964,Z5137,Z964,Z964⟩,⟨(R u36 Z1837 36),Z5833,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3658,Z7581,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4172,Z7755,(R u1 Z200 1)⟩,⟨(R u24 Z1183 24),(R Z5289 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2138,Z6120,Z2138,Z2138⟩,⟨(R Z3017 u90 90),Z6992,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4372 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1412,Z5393,Z1412,Z1412⟩,⟨Z2318,(R Z6304 u92 92),Z2318,Z2318⟩,⟨Z3222,(R Z7166 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z741 15),Z4708,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R Z5579 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2515 49),Z6560,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z983 24),Z5182,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1951 102),Z5856,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6774 u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3722,Z7622,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7629,(R u1 Z12 1)⟩,⟨(R u24 Z989 24),(R Z5187 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5863 u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2724 u54 54),Z6786,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z226 65),Z4190,Z7763,(R u65 Z226 65)⟩,⟨(R u24 Z1191 24),(R Z5295 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2143,Z6134,Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z7008,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4400 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1447,(R Z5400 u120 120),Z1447,Z1447⟩,⟨Z2343,(R Z6330 u108 108),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7176 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R Z5584 u90 90) u120 120),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2527 113),Z6576,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R Z7339 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R (R Z7662 u92 92) u108 108),(R u65 Z34 65)⟩,⟨Z1051,Z5206,Z1051,Z1051⟩,⟨Z1983,Z5992,Z1983,Z1983⟩,⟨(R u63 Z2826 63),Z6845,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u72 Z285 72),Z4238,(R Z7808 u108 108),(R u72 Z285 72)⟩,⟨(R Z1286 u90 90),(R Z5311 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2169,Z6184,Z2169,Z2169⟩,⟨Z3094,Z7058,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z593 76),Z4484,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1502,(R Z5419 u90 90),Z1502,Z1502⟩,⟨Z2375,Z6438,Z2375,Z2375⟩,⟨(R u127 Z3262 127),Z7217,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5072,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1771 36),Z5692,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2545 49),Z6620,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3566,Z7434,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7701,(R u65 Z67 65)⟩,⟨(R u24 Z1079 24),(R Z5230 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2058 102),Z6040,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2943 113),(R Z6905 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4304 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1303,(R Z5329 u90 90),Z1303,Z1303⟩,⟨Z2192,Z6220,Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z7107 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4624,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5491 u120 120),Z1519,Z1519⟩,⟨Z2393,(R Z6490 u92 92),Z2393,Z2393⟩,⟨(R u127 Z3296 127),Z7241,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5104 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1826 36),Z5748,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2598 49),(R Z6678 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R Z7480 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z4122,(R Z7736 u108 108),Z139⟩,⟨(R u118 Z1121 118),Z5260,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2113,(R Z6084 u108 108),Z2113,Z2113⟩,⟨Z2992,Z6961,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1392 u92 92),Z5350,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2247 36),Z6264,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3203 u54 54),Z7137,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨(R Z1551 u90 90),(R Z5562 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2477,Z6538,Z2477,Z2477⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩,⟨⟨Z970,Z5167,Z970,Z970⟩,⟨Z1885,Z5843,Z1885,Z1885⟩,⟨(R u36 Z2664 36),(R Z6743 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3680,Z7588,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7638 u92 92) u108 108),(R u65 Z20 65)⟩,⟨Z1012,Z5192,Z1012,Z1012⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5868,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6809,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4200 u90 90),Z7772,(R u65 Z238 65)⟩,⟨(R u24 Z1200 24),Z5299,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2147,Z6146,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z7028 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4413 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1471,Z5404,Z1471,Z1471⟩,⟨Z2348,(R Z6402 u92 92),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7185,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5058,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6584 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3503,Z7356,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R (R Z7678 u92 92) u108 108),(R u1 Z39 1)⟩,⟨Z1059,Z5211,Z1059,Z1059⟩,⟨Z2002,Z6004,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6853,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4250,(R Z7823 u108 108),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1291,Z5315,Z1291,Z1291⟩,⟨Z2179,Z6192,Z2179,Z2179⟩,⟨Z3099,Z7073,Z3099,Z3099⟩⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4500,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,⟨Z1506,(R Z5429 u90 90),Z1506,Z1506⟩,⟨Z2381,(R Z6454 u92 92),Z2381,Z2381⟩,⟨(R u63 Z3266 63),(R Z7222 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z882,Z5076,Z882,Z882⟩,⟨(R Z1812 u100 100),Z5733,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6640,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3581,Z7441,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7708,(R u65 Z71 65)⟩,⟨(R u24 Z1087 24),(R Z5234 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2083,(R Z6054 u92 92),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6910,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4316 u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1307,(R Z5335 u90 90),Z1307,Z1307⟩,⟨Z2205,Z6232,Z2205,Z2205⟩,⟨(R u127 Z3153 127),(R Z7117 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4640 u120 120),Z688,Z688⟩,⟨Z1529,(R Z5510 u90 90),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6500,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7247,Z3320,Z3320⟩⟩,⟨⟨Z939,(R Z5111 u90 90),Z939,Z939⟩,⟨(R u36 Z1830 36),Z5817,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2621 113),Z6689,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,(R Z7569 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4136 u90 90),(R Z7743 u108 108),(R u72 Z173 72)⟩,⟨(R u24 Z1130 24),(R Z5265 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2130,Z6098,Z2130,Z2130⟩,⟨Z3003,(R Z6979 u92 92),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z5367,Z1398,Z1398⟩,⟨Z2254,(R Z6274 u108 108),Z2254,Z2254⟩,⟨Z3213,(R Z7147 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R Z720 u80 80),Z4686,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5568 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6548,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3420,Z7275,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z975 24),Z5174,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1896 u38 38),(R Z5847 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2682,Z6753,Z2682,Z2682⟩,⟨Z3697,Z7596,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7643 u92 92),(R u65 Z24 65)⟩,⟨(R Z1020 u92 92),Z5196,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5954,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6829,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4210,(R Z7782 u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1259,Z5303,Z1259,Z1259⟩,⟨Z2151,Z6156,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z7041 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4440,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5409 u120 120),Z1490,Z1490⟩,⟨Z2354,Z6412,Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z7192,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5062,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5637,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6592,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z7380,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,Z7688,(R u1 Z43 1)⟩,⟨Z1070,Z5220,Z1070,Z1070⟩,⟨Z2027,Z6018,Z2027,Z2027⟩,⟨(R u24 Z2878 24),(R Z6869 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z318 15),Z4272,(R Z7834 u108 108),(R u15 Z318 15)⟩,⟨Z1295,Z5321,Z1295,Z1295⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7096,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4528,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z5451 u120 120),Z1510,Z1510⟩,⟨(R u102 Z2385 102),(R Z6464 u92 92),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3270 63),(R Z7229 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z888,Z5082,Z888,Z888⟩,⟨Z1817,Z5737,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6654 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3591,Z7450,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7718 u108 108),(R u1 Z104 1)⟩,⟨Z1107,Z5243,Z1107,Z1107⟩,⟨Z2095,Z6064,Z2095,Z2095⟩,⟨Z2965,(R Z6927 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4324,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1341,(R Z5339 u90 90),Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z6246 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7123 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4652,Z692,Z692⟩,⟨Z1536,(R (R Z5529 u90 90) u120 120),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6516 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7252 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z949,Z5127,Z949,Z949⟩,⟨(R u36 Z1834 36),(R Z5825 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2632 113),Z6708,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,(R Z7574 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4160,Z7751,(R u76 Z181 76)⟩,⟨(R Z1177 u88 88),Z5286,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6106,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z6985,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,Z5371,Z1405,Z1405⟩,⟨Z2300,Z6282,Z2300,Z2300⟩,⟨Z3219,Z7162,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5574 u90 90) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z6554,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z7283 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z980,Z5178,Z980,Z980⟩,⟨(R u102 Z1906 102),Z5852,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z6759 u108 108),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7651 u92 92),(R u65 Z28 65)⟩,⟨Z1025,Z5202,Z1025,Z1025⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5968,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2806,Z6836,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4228,(R Z7790 u108 108),(R (R Z273 u8 8) u38 38)⟩,⟨Z1274,(R Z5307 u120 120),Z1274,Z1274⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨Z3086,Z7046,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4460 u120 120),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,Z5414,Z1497,Z1497⟩,⟨Z2361,Z6428,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7197 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5068,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1755 102),(R Z5660 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2539 113),(R Z6610 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,(R Z7391 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7694,(R u65 Z63 65)⟩,⟨Z1075,(R Z5224 u90 90),Z1075,Z1075⟩,⟨(R u36 Z2035 36),Z6032,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2921 49),Z6892,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4296,(R Z7845 u108 108),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1299,Z5325,Z1299,Z1299⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3124,Z7101,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4542 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z5461 u120 120),Z1514,Z1514⟩,⟨(R u102 Z2389 102),(R (R Z6476 u92 92) u108 108),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),(R Z7235 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z911 u90 90),Z5090,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1822 36),Z5743,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2576 113),Z6670,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3602,Z7460,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,Z7729,(R u65 Z127 65)⟩,⟨(R u118 Z1111 118),Z5252,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2108,Z6076,Z2108,Z2108⟩,⟨Z2984,Z6937,Z2984,Z2984⟩⟩,⟨⟨Z406,Z4340,Z406,Z406⟩,⟨Z1381,Z5346,Z1381,Z1381⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨(R Z3198 u54 54),Z7128,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z703,Z4660,Z703,Z703⟩,⟨Z1546,(R (R Z5539 u90 90) u120 120),Z1546,Z1546⟩,⟨Z2454,Z6524,Z2454,Z2454⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨Z965,Z5141,Z965,Z965⟩,⟨(R u36 Z1838 36),(R Z5835 u120 120),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,(R Z7583 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4176,Z7758,(R u1 Z201 1)⟩,⟨(R u24 Z1184 24),Z5291,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2139,(R Z6124 u92 92),Z2139,Z2139⟩,⟨Z3018,(R Z6996 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u12 12),(R Z4376 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1415 u12 12),(R Z5394 u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨(R u118 Z3223 118),Z7167,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u24 Z1624 24),(R Z5580 u90 90),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2518 49),Z6566,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z7291,Z3489,Z3489⟩⟩,⟨⟨Z985,Z5183,Z985,Z985⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5857 u120 120),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2700,Z6776,Z2700,Z2700⟩,⟨Z3733,(R Z7623 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26453 ok26453)
