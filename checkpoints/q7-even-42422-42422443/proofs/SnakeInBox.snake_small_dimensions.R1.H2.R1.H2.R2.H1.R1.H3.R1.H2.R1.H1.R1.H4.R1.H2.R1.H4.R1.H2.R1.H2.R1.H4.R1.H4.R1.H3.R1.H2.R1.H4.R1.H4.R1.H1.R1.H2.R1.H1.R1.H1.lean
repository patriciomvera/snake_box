import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 9002902928456405270596) (lf 57349)) (node (lf 778273) (lf 1135030259721961488) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 1117005965339525198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484331) (lf 7231970428395444469768) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205143286557491204) (lf 3424599) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 819740901605031964) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 1044940126306500620) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028021) (lf 93468420816916) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570224147) (lf 3506557) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 16376127604) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 134152364916786) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301641) (lf 123156241842248) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 16913105020) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 111057050501194) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 6936804527508742930474) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3178809) (lf 9003056051943247773766) (lf 1597575)) (node (lf 1564823) (lf 810731503327019032) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 122609103093823) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407344877774) (lf 8560199052099731406856) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 85769423749148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 1004417076045676564) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 828743701471100948) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465171) (lf 10200834072) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1008905280094470196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067548) (lf 1004418177033715754) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658419804) (lf 12617220156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458905) (lf 85766739034128) (lf 12416458905) (lf 12416458905)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3408135) (lf 7305757431078695960632) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 319523) (lf 963853888912949272) (lf 319523) (lf 319523)) (node (lf 1062963875027648652) (lf 891817738707189768) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8255332435) (lf 91268860657676) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246853) (lf 3178861) (lf 10537246853) (lf 10537246853)) (node (lf 133602945163411) (lf 1008892085954936860) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007189) (lf 12819300408) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515496) (lf 103365233573926) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516339658901) (lf 98963563118627) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 963870381587365942) (lf 12416622745) (lf 12416622745)) (node (lf 17248821457) (lf 1099000916973879352) (lf 17248821457) (lf 17248821457)) (node (lf 1056891) (lf 127556637229126) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 1116992771199516688) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 1117005965339246664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044900) (lf 7231790284410349322248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 7674755362948341383224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 819740897712652316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 14966423564) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867109) (lf 7674674273965792755724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 113259295359110) (lf 3195253) (lf 113259295359110) (lf 113259295359110)) (node (lf 64325524299797) (lf 16643981358) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761433) (lf 14966980688) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 114360618450986) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838659603) (lf 13826023502) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109979) (lf 981886979388538938) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1044942872669577284) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 129756465823826) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 136347495497744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 1008923977966157910) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 8707746011679214305340) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 8560226106682844512324) (lf 90119)) (node (lf 778263) (lf 6641530511643681980440) (lf 778263) (lf 778263)) (node (lf 120410416455883) (lf 9298140915524447191126) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980484301) (lf 8560136001704948105224) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 1400973) (lf 13691486236) (lf 1400973) (lf 1400973)) (node (lf 123709085573325) (lf 1098983321835044876) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1008905279020531764) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 1004413778718703654) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 111063023042616) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598996) (lf 1008919579315667022) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1135011022429913244) (lf 136353267253326) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 1099000918181838922) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634784) (lf 882798991627550762) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1335443) (lf 3391803) (lf 9002956978249003581520) (lf 1335443)) (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 1004379691844468744) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 945830694713180168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 981896879422521372) (lf 32439150206995) (lf 32439150206995)) (node (lf 16309248211) (lf 1044916484390510612) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 7674728321559367811092) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 83567715835928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 837769593765707830) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 945860937054306354) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 108864805060676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378259) (lf 1008892084880637968) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259681833026) (lf 138555109113976) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257831) (lf 134155384815708) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 8560136028093227171896) (lf 3227913) (lf 3227913)))) (node (node (node (lf 882786900221427845) (lf 3260743) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400995) (lf 8043708241229526974488) (lf 1400995) (lf 1400995)) (node (lf 100948774286038799349235726) (lf 945830694914506760) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 103363488743436) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095354028164) (lf 3309933) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929061900174174208146) (lf 9298275991627431346204) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426781003847) (lf 14966816828) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 114360350015526) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12147957909) (lf 100066497790006) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 8265069186607118663734) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 1004417078730031164) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 115462277578826) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 13825064976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 1008926169741606984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 8559955857719852957704) (lf 16712016101) (lf 16712016101)) (node (lf 3227925) (lf 9002947957855609290808) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125265038) (lf 1004403881369075724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936103172250681396) (lf 8560136003903971360780) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 18143082815497) (lf 3252619) (lf 18143082815497) (lf 18143082815497)) (node (lf 103915996995733) (lf 6863008549512073887796) (lf 103915996995733) (lf 103915996995733)) (node (lf 2039961) (lf 14966997074) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 129753781469226) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 14631329882) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 14362001480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 945864786217418822) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 16375513180) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 13691125776) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874309) (lf 119860458553434) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 7231889363602151653384) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 7748569363040101335100) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1098986069003305028) (lf 1106053)) (node (lf 1319055) (lf 8264843990133075312664) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 9298167939321234718810) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 8560172030501967134728) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885804043) (lf 3244381) (lf 2885804043) (lf 2885804043)) (node (lf 1941693) (lf 123155772080156) (lf 1941693) (lf 1941693)) (node (lf 15034097870) (lf 747678908379611156) (lf 15034097870) (lf 15034097870)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 963882482523619380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 91265841201190) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019261) (lf 127555697705016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10268893333) (lf 1135043453861691427) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 14362214486) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 1062972121565462608) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 909820589391822890) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8707908152260916215888) (lf 872488965)) (node (lf 2214797329) (lf 113259898847256) (lf 2214797329) (lf 2214797329)) (node (lf 114912724033677) (lf 9127583752) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132323209296) (lf 1098953083654471688) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 1135019266753396764) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728709) (lf 12819152934) (lf 1728709) (lf 1728709)) (node (lf 9150697582724241866934) (lf 8560199058696801173524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931262867980292) (lf 85766739091484) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405154423445291032) (lf 113261912113206) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827031) (lf 1004413779926663224) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 13154091076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959644179) (lf 376848) (lf 3959644179) (lf 3959644179)) (node (lf 1459221259480481796) (lf 123158993305672) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 6936606350433440595976) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 7674728341350577111096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 56628003266567) (lf 9298086838244058185752) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912858300615) (lf 1044909887320743944) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 3375473) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 12482723886) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248573974) (lf 13289119814) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 129753513033766) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147925125) (lf 1335368) (lf 12147925125) (lf 12147925125)) (node (lf 94902964506261946789871642) (lf 12482838586) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 1044940129527726140) (lf 876647) (lf 876647)) (node (lf 974943) (lf 134153975529546) (lf 974943) (lf 974943))) (node (node (lf 18143888187405) (lf 917520) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023044231) (lf 1117015860944044104) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 9003056044246666379320) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3260753) (lf 1122313) (lf 1122313)) (node (lf 1908873) (lf 8264952078723155656732) (lf 1908873) (lf 1908873)) (node (lf 62127843434569) (lf 909832137485139980) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104933028083) (lf 8560172032700990390284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389081661512728588) (lf 3473785) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702859493557) (lf 12080185396) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133398278219) (lf 1826908) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 107764085456946) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159251) (lf 1597552) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 16643981384) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 108858027245638) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 6936804525309719674918) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 1117005965339246608) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12101532530700077023300) (lf 1135030265090900064) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 68727060930667) (lf 801715506637062152) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 9002947960054632546364) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8560226107782356140102) (lf 1597573)) (node (lf 1269903) (lf 981868287690653720) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 9298276029010826690656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 8560181037701221892104) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 112160655605788) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 891794096455729172) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 134150351650836) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 10939334672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1135019268364009524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 1099000915765919782) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 108864268189756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805780629) (lf 83567715745808) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 14630649946) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1044950569250971730) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 7231970451485188653106) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8707908153360427843666) (lf 4630618117)) (node (lf 15100813469) (lf 10201464856) (lf 15100813469) (lf 15100813469)) (node (lf 936861435992506508) (lf 860290892048072712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8255348851) (lf 6789068428839538032652) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206980094371930116) (lf 3228009) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133603213615283) (lf 9150548916650155622428) (lf 133603213615283) (lf 133603213615283)) (node (lf 14161584277) (lf 11409285162) (lf 14161584277) (lf 14161584277)) (node (lf 66528440295481) (lf 1062930883168403476) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876947) (lf 1597486) (lf 10268876947) (lf 10268876947)) (node (lf 101717107974297) (lf 12214730806) (lf 101717107974297) (lf 101717107974297)) (node (lf 12987084341976450695248) (lf 101161445851192) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153060609606975676) (lf 111063962566726) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361547) (lf 112162266054672) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 963883575726948424) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 630578720796672008) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 7674737348549831868472) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 9298140881439586730008) (lf 12282290311) (lf 12282290311)) (node (lf 114912858267791) (lf 666609717040283660) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723143) (lf 3482023) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 14362001454) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 13556768842) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 103365502009386) (lf 16712114409) (lf 16712114409))) (node (node (lf 1677910023) (lf 1671331) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 12483166266) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 909834883244310596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 129756331606096) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 113254932742160) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 1135043453861691464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 111059801817096) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490073) (lf 7674728343549600366652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434513) (lf 945832893937762316) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576181) (lf 9002947933666353479692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925874) (lf 119858847760436) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626072694859) (lf 15838576703) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 115460666966066) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 103916399665309) (lf 14631403610) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315726437) (lf 1099000917913403462) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 7674737338654227218470) (lf 8658067569) (lf 8658067569))) (node (node (lf 846763051944411276) (lf 1135024762163740688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663051) (lf 9298140911126400680014) (lf 1663051) (lf 1663051)) (node (lf 1639371844329750628) (lf 7674674271766769500168) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326247) (lf 9003056046445689634876) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 909834883042984004) (lf 90117)) (node (lf 221207) (lf 136347495825424) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 1135020364117442638) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726093) (lf 7305757404690416893960) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268778631) (lf 3473751) (lf 10268778631) (lf 10268778631)) (node (lf 15771984011) (lf 9150404801462079504412) (lf 15771984011) (lf 15771984011)) (node (lf 12396716473473078771784) (lf 1044912086343999500) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712114405) (lf 97866467393556) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796967) (lf 112162266218548) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 16375513183) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 103366441533496) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 10939662408) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091061) (lf 117661569302606) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 1062960575552520266) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 7674674290458467172394) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3309881) (lf 8560226109981379395658) (lf 1204363)) (node (lf 1826967) (lf 100065759117336) (lf 1826967) (lf 1826967)) (node (lf 114912724082885) (lf 122609640030271) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 7748569334452799012872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1116978477548503068) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 945837291984273428) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 7674692292762348781588) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496389) (lf 10939990040) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 1135006070466281524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1062942977796333610) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 127555966140476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416393353) (lf 112160655245328) (lf 12416393353) (lf 12416393353)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 127556167467100) (lf 16040927463) (lf 16040927463)) (node (lf 3457287) (lf 7674692312553558081592) (lf 3457287) (lf 3457287)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 1008889885857742872) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 1004411577682149384) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 93467883945996) (lf 8255332403) (lf 8255332403))) (node (node (lf 112710479093893) (lf 3195245) (lf 112710479093893) (lf 112710479093893)) (node (lf 6863008549520194945170) (lf 9150593952646429409308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 14966784056) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943288) (lf 107763280150566) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537345173) (lf 98963563241524) (lf 10537345173) (lf 10537345173)) (node (lf 16711622837) (lf 100063074910262) (lf 16711622837) (lf 16711622837)) (node (lf 15101206689) (lf 882808887433527356) (lf 15101206689) (lf 15101206689)) (node (lf 1056887) (lf 129755660517446) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 12482723856) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1135020364117164104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 7305577260705321746440) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 7748569360841078079544) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 1515687) (lf 10469359644) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125297862) (lf 860280996711710732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 828739303424589836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 3228021) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447603) (lf 16912449582) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101255833) (lf 14093533247) (lf 15101255833) (lf 15101255833)) (node (lf 9445854497302812360888) (lf 115460130095146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175943) (lf 14362632278) (lf 3691175943) (lf 3691175943)) (node (lf 7010609527555859234970) (lf 1116994970222919738) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 134154512400466) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 138546787188752) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 117661435297878) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 7674737350748855124028) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 945863680062013508) (lf 155655)) (node (lf 86441664369572614215221262) (lf 85772107743256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 1117010363386036310) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 9002857859474782650376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 1941675) (lf 113260167282716) (lf 1941675) (lf 1941675)) (node (lf 123159329751244) (lf 12819005460) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980549813) (lf 108861583835156) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 98963563282484) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868826) (lf 936839988334166054) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084845) (lf 114361557975096) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598984) (lf 113260637323342) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1004418179583852624) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 8560172049193664806954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3440955) (lf 1044949469739319376) (lf 1597587)) (node (lf 2214830105) (lf 102264782405656) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 666607518017028104) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279995991999184976) (lf 8707809033486695284744) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 63225878437907) (lf 1008918477186793500) (lf 63225878437907) (lf 63225878437907)) (node (lf 14698569875) (lf 1062930883168428052) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 882786896999645204) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 89620399128600) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 9150422830154240180278) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 860290895269298232) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 111063828348996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378251) (lf 85769423388688) (lf 1946378251) (lf 1946378251)) (node (lf 1459205866317692932) (lf 113263388508232) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911047) (lf 1062977062656868447) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 8707709980683172020280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 8265069170114444247064) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1004418174752014344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 837768490630152238) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 13154902084) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125199416) (lf 115459861659686) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339626117) (lf 12483584058) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487979) (lf 963870383332311094) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 945859282216828988) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 13556744266) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 14362001424) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1117012562409111624) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 91268592222216) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277077) (lf 1044936275599786040) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 810733699665920028) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 846753702135431180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 9002857861673805905932) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361882121) (lf 3375481) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460787) (lf 100067638165556) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950489) (lf 753727) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 134151828045866) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 14630469704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 129757942218856) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 981897974504865808) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535120437257) (lf 1135026966556016730) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 7305676339897124077576) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 936852082760745020) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 8707908145663846449220) (lf 1138821)) (node (lf 1564833) (lf 702645112269930520) (lf 1564833) (lf 1564833)) (node (lf 129206375243915) (lf 1135026961187209306) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584210991) (lf 8707745983091911983112) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3277149) (lf 2885902347) (lf 2885902347)) (node (lf 1941645) (lf 10469900316) (lf 1941645) (lf 1941645)) (node (lf 15034097868) (lf 1004396185324437524) (lf 15034097868) (lf 15034097868)) (node (lf 8121147507) (lf 9932865556) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 1335363) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 981896881033134132) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 122606687322150) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558125) (lf 129754720993336) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893321) (lf 1135043453861691459) (lf 10268893321) (lf 10268893321)) (node (lf 1564859) (lf 136353804124246) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1099000918584492112) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 9002947950159027896362) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9003056057440805912656) (lf 1409359877)) (node (lf 6509830169) (lf 117657945423896) (lf 6509830169) (lf 6509830169)) (node (lf 130306155323533) (lf 14966390792) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577380161132188991568) (lf 8707908112678497615880) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1206973497100812292) (lf 3342691) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 100617462112403) (lf 8043708243428550230044) (lf 100617462112403) (lf 100617462112403)) (node (lf 2007251) (lf 11140849702) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 936830092528189460) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331460) (lf 376867) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1405189058262908980) (lf 117659958689846) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827023) (lf 1004417078461595704) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 127556503011396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3959644171) (lf 136347495284752) (lf 3959644171) (lf 3959644171)) (node (lf 15369609413) (lf 13691125832) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 8560172056890246201400) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 9150548914451132366872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405666967755) (lf 1062972116733624328) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 115458116829196) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 3408241) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 589870) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 13288333382) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 134151559610406) (lf 16712130745) (lf 16712130745))) (node (node (lf 6641530511650192507012) (lf 589891) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 13691732026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1098983325056270396) (lf 942183) (lf 942183)) (node (lf 909407) (lf 115462680232016) (lf 909407) (lf 909407))) (node (node (lf 51129505521677) (lf 16643981328) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575865442498) (lf 1135030259721961544) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 103363220307976) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 9003074058645175894072) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637880969) (lf 810733702350274588) (lf 15637880969) (lf 15637880969)) (node (lf 44535523123217) (lf 909804096918732812) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114419) (lf 8560181039900245147660) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512728584) (lf 3506553) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 134702591025301) (lf 13691682868) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278171) (lf 15570821224) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 108863597101106) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 16643981347) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 16912449608) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 122608834805830) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 7231970444888118886438) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720662262378037388) (lf 1135020364117164048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101424440460528091144) (lf 1135043459230433400) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68727060930661) (lf 6936804508817045258248) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 1044938474623041596) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8707809067571555745862) (lf 1138823)) (node (lf 1564827) (lf 1134990677302951960) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1135043453861691504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 8707754990291166740488) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 927827290380369948) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 1004411578487455764) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896951) (lf 8560054943508725055508) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 113260637044752) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8265069185507607035956) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567305453124927516) (lf 1004403883382341674) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366077) (lf 111063291478076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268876937) (lf 810733698323546128) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 882803389674061874) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 9003074072938827055186) (lf 4630683653)) (node (lf 15100813465) (lf 136349643374616) (lf 15100813465) (lf 15100813465)) (node (lf 8707800064226900869260) (lf 846751503112175624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679251) (lf 7231790286609372577804) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3309929) (lf 10537246859) (lf 10537246859)) (node (lf 133602810945683) (lf 8265123215508996046876) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443400341) (lf 14966669354) (lf 16443400341) (lf 16443400341)) (node (lf 70926621122665) (lf 93469628776486) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312403) (lf 12080021539) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 122607895281720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606910140) (lf 114362497499206) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550643867) (lf 927840484519739408) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 981897974504865864) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 8559919828922833928200) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375377) (lf 891813887463702584) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3260747) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503646887) (lf 9298167903037351002136) (lf 15503646887) (lf 15503646887)) (node (lf 131405666967695) (lf 1004384090159480844) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 3506545) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 14630469678) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 14966931530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 107763548586026) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691192343) (lf 1671235) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 136351925076026) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 945863680263340100) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 134154378182736) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 119852807815184) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 981897982155374670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 114358336749576) (lf 16040960235) (lf 16040960235)) (node (lf 3522841) (lf 7748515319844572790844) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 819740898920677404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192777) (lf 1004418175020449804) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662517) (lf 1044912086343974924) (lf 16443662517) (lf 16443662517))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 123157382692916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626072694811) (lf 15839256684) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 11946131506) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 16912769148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 15034056800) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1004417079669555274) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 891803991859052582) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413179532) (lf 1008926169741606928) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979639883) (lf 1008919573745631310) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868458) (lf 828737104401334280) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162411) (lf 7674737355146901635140) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 9002920942854914785348) (lf 155653)) (node (lf 221199) (lf 138546787516432) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 8265123247394833252438) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484325) (lf 7674692286165279014920) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268778629) (lf 3490135) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578863022218) (lf 102265050841116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396644407632502259728) (lf 1062954524816015372) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641205941) (lf 101165002326036) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570453523) (lf 3359103) (lf 5570453523) (lf 5570453523)) (node (lf 31339772698647) (lf 927840484519903284) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407790235) (lf 16376389748) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 107764488110136) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 123158993854560) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100905971869) (lf 123159127523406) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906709733) (lf 1062960569982378058) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 7231970447087142141994) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3326265) (lf 9002947967751213940810) (lf 1335435)) (node (lf 1564815) (lf 819738699897421848) (lf 1564815) (lf 1564815)) (node (lf 130306155323595) (lf 860264503768612872) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913489) (lf 936823495458422792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 1134992876326420508) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309215443) (lf 1004418175557320724) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 8560136008302017871892) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 10201096216) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1004403883919212594) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 129754989428796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6789122479188201341064) (lf 927827290380009488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1728707) (lf 16643981424) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 127550328922204) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 7748479288848530505784) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 1134990677303164952) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 1004413776705437704) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 97865930522636) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472325) (lf 3244397) (lf 13758472325) (lf 13758472325)) (node (lf 8929061901273753084066) (lf 1116978477548830748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134154513055892) (lf 12819333180) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259515448) (lf 108862791794726) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622809) (lf 1008918478931623990) (lf 16711622809) (lf 16711622809)) (node (lf 17248821409) (lf 891817742196850748) (lf 17248821409) (lf 17248821409)) (node (lf 1056879) (lf 134153707094086) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 589840) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 981902372551442504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 7674512142180183867400) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178773) (lf 936849883737489464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 85766739181596) (lf 1368201) (lf 1368201)) (node (lf 8191291231262545068174) (lf 765688908842614796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329300533) (lf 7231970430594467725324) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 113254932742190) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040033) (lf 14094426194) (lf 2040033) (lf 2040033)) (node (lf 2056315) (lf 11409260586) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150620029098) (lf 1671240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 15570108508) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186389) (lf 113263388508176) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453641) (lf 1135024767532761174) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 8560181066288524214332) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 9002956971651933814852) (lf 155659)) (node (lf 1319067) (lf 918820096091324440) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 1008926170815397978) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 15906349227) (lf 117658213859356) (lf 15906349227) (lf 15906349227)) (node (lf 123159329751244) (lf 9932890132) (lf 123159329751244) (lf 123159329751244)) (node (lf 16443547829) (lf 111060607123476) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1135006070465953844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 945847187588923430) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084797) (lf 115461069619256) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428900450345582600) (lf 123156241973344) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 119861129461846) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 122609505894480) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 9002893906963499352106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 1062963868517236816) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 10201137176) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871693) (lf 9127321608) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510992464) (lf 1044909887320719368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15944059559947) (lf 3228003) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 112160655933468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 1062972117538930708) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 8560172037099036901396) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331474) (lf 10940022812) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136281) (lf 12214403126) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1004410481391730744) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 114362363281476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 1116978477548142608) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 117661435084872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 9002857885863061717048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 927825093638864920) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 74773166784520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973579) (lf 3211631) (lf 1140973579) (lf 1140973579)) (node (lf 1482805) (lf 12080021550) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 13154115652) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554793) (lf 11140825126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312389) (lf 13087752250) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 8265123229802647207990) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 105015977672764) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 127556905664586) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 14630469648) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 1135026961187029064) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 93467615510536) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 1062950674377703480) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 1515657) (lf 918833290499489820) (lf 1515657) (lf 1515657)) (node (lf 1712209) (lf 891817738975625228) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798452) (lf 7305793435686459179020) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134702322573461) (lf 102266661453876) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354475983000) (lf 1564764) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255332443) (lf 101167015591986) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 15033172040) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 134155988795496) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 1008919572671741968) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259970569) (lf 123158993436768) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 765686709618032648) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 8560226102284798001212) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 9003056050843736145988) (lf 1204357)) (node (lf 1826977) (lf 9297861658262689251352) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 9298276025712291807322) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 9002893888271801679880) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3293533) (lf 5033517067) (lf 5033517067)) (node (lf 15906349197) (lf 136349911810076) (lf 15906349197) (lf 15906349197)) (node (lf 1728595) (lf 801722103908155412) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1335312) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1008918478797406260) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1044926379995160614) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 134152767569976) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416393367) (lf 702645106632753168) (lf 12416393367) (lf 12416393367)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 115455097012306) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 6936804531906789441586) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 9003074071839315427408) (lf 4630585349)) (node (lf 6509830161) (lf 119856968712216) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 747672311309844488) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 9003056017858387312648) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094371930122) (lf 3178857) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133602945179827) (lf 927827292662120476) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728661) (lf 14966636582) (lf 1728661) (lf 1728661)) (node (lf 66528440393833) (lf 8560226080294565445652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657363) (lf 1335342) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511308765289750364184) (lf 119858981978166) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843297) (lf 945857083193573432) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 129755526299716) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107389979) (lf 12080021520) (lf 6107389979) (lf 6107389979)) (node (lf 13758931077) (lf 136353133035592) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 7305541231908302716936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 8707746009480191049784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 9298122867041077215256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300559) (lf 1099000913752653832) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 9395994636) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723147) (lf 3441009) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834773) (lf 1671214) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650887) (lf 14966898758) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283625) (lf 97867943788586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1597512) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 113262180548666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 13959397456) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 16912449552) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 136347495825480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 107761266884616) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 7305793462074738245692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338247) (lf 3195219) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555698213000) (lf 9297969746852769595420) (lf 127555698213000) (lf 127555698213000)) (node (lf 62128917192783) (lf 1004417075508805644) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641320629) (lf 936825694481678348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389081661512712200) (lf 3539321) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134702859460757) (lf 113261777895476) (lf 134702859460757) (lf 134702859460757)) (node (lf 67626206978123) (lf 15570108511) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 111062620389426) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 16644333688) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 13826097230) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1044943972181205062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 7305757421183091310630) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 981902372551442448) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12101532530700077023240) (lf 8265105228598277226574) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429788193594314408036) (lf 7231952413996934955016) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227943) (lf 1098981670956793916) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1044943972181180486) (lf 1204359)) (node (lf 1826971) (lf 98966247473176) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 1826879) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 9002902895471056437256) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 981870486714122268) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470404365078690807826) (lf 909808494965243924) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 6936804515414115024916) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 123156241842192) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 927840486801653812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 846770194809847850) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329235005) (lf 114361826410556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416393365) (lf 819740897712504848) (lf 12416393365) (lf 12416393365)) (node (lf 680003) (lf 138553095848026) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1062972121699680338) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 9002893911361545863218) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 1062977062656868444) (lf 9463472261)) (node (lf 123156108116120) (lf 138548666662936) (lf 123156108116120) (lf 123156108116120)) (node (lf 1062963875027697804) (lf 882810539452432392) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7852679219) (lf 7674512144379207122956) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816619585683) (lf 981870488190664732) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007237) (lf 12819251250) (lf 2007237) (lf 2007237)) (node (lf 70926621122617) (lf 97867675353126) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (node (lf 12416639129) (lf 138550679928886) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095471648) (lf 1062972119954849848) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1139548161054703804) (lf 115462009143366) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698127515) (lf 98963563118608) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 1008919572671742024) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642313) (lf 81372987424776) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 8560181064089500958776) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 1116976278525575192) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717255) (lf 12818939916) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 6936804511016068513804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 15033172014) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843415) (lf 13960208464) (lf 1843415) (lf 1843415)) (node (lf 17249018089) (lf 108863060230186) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838675991) (lf 1671363) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 138550948364346) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 107758515617860) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 14093615186) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 123151745351696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120453701) (lf 1008919579919646798) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 115457848393736) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 882808887232200764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 918834390011133980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750363153) (lf 105012756447244) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028069) (lf 9003056020057410568204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319574676) (lf 12080513076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357961242) (lf 15838576735) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 127555295051826) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1671280) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 945866978798223434) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 9002947947960004640806) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 1135026961187029008) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 9150593980134220103758) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441399517284) (lf 8560117987306438590472) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195179) (lf 8560181070686570725444) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 936856480807256132) (lf 286725)) (node (lf 188431) (lf 1135043453861691408) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 981902374027870294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 846751502910849032) (lf 15906676941) (lf 15906676941))) (node (node (lf 83572078723204) (lf 3539287) (lf 83572078723204) (lf 83572078723204)) (node (lf 1548459) (lf 10469572636) (lf 1548459) (lf 1548459)) (node (lf 12396716465226540187664) (lf 1062926485121916940) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712114357) (lf 103364025614356) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 981883680853655604) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967331868874) (lf 1004403883113906214) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 108863999754296) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330320810210796666888) (lf 1008919577168183374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980091037) (lf 13825343566) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 1062972121162809418) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 7305793452179133595690) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3359035) (lf 8560235120479169036368) (lf 1597579)) (node (lf 8191210140627507527822) (lf 7896026202248525037592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912724082829) (lf 630578720997998600) (lf 114912724082829) (lf 114912724082829)) (node (lf 70926084186217) (lf 8560226073697495678984) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 63225610018867) (lf 927853683893977116) (lf 63225610018867) (lf 63225610018867)) (node (lf 14430134419) (lf 81370236551188) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 7305793440084505690132) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465157) (lf 13087473688) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 837769591081353270) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 891817741525762098) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 134153036005436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 981870486713761808) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 16912449648) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 129749620613212) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 846777891189915704) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 1008918476918358040) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 1004417075240370184) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 101164465455116) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758603405) (lf 3260781) (lf 13758603405) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 1134992876326748188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 12617244732) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 111061815083046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (node (lf 1116994424628740248) (lf 1117004869988712502) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1153045214564843680) (lf 891816086688284732) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056863) (lf 114362765934666) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 1671184) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 1008923970718318664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 666607517815701512) (lf 16712016103) (lf 16712016103)) (node (lf 3195157) (lf 8560226100085774745656) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 927827290380156956) (lf 1908903) (lf 1908903)) (node (lf 8781650092566125297806) (lf 860285394758287372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681444) (lf 7674692288364302270476) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 1117005965339246638) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843353) (lf 14093639762) (lf 1843353) (lf 1843353)) (node (lf 8389615731) (lf 127554758180906) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 13825065032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1004417079401119814) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 15838576732) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 123158993305616) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 1008926176989413466) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 6936723444023752441864) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 7674755365147364638780) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 1044942872669552708) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 8043483061248158040088) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 9150593986731289870426) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211047) (lf 7674728314962298044424) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3178845) (lf 5033271307) (lf 5033271307)) (node (lf 1548429) (lf 119857237147676) (lf 1548429) (lf 1548429)) (node (lf 14027440332) (lf 14966489108) (lf 14027440332) (lf 14027440332)) (node (lf 9298276040563618513076) (lf 114359142055956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 927853685504589876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1004418176765280294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 12348784696) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84122774184073) (lf 138549404860528) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 123159664394326) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1044949469739343952) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 8560181056392919564330) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1098992666073071696) (lf 1089541)) (node (lf 6509830173) (lf 13691453464) (lf 6509830173) (lf 6509830173)) (node (lf 130306155323589) (lf 12818907144) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577380161132323242064) (lf 1062924286098636808) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559941) (lf 3260771) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319405306755432466) (lf 1117004868243882012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8560181044298291658772) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 13087506460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 13691699254) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 1004411580903374904) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 115461874925636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107144219) (lf 1134992876326060048) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 119860458373192) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 7305793459875714990136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 9150512885654113337368) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644899552838074382) (lf 122604674056200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 111060070252556) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 3285391) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 12214255662) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672278) (lf 14966882372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 127554489745446) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147990677) (lf 589859) (lf 12147990677) (lf 12147990677)) (node (lf 67623924949035) (lf 1116992771199991862) (lf 67623924949035) (lf 67623924949035)) (node (lf 827459) (lf 103360469106748) (lf 827459) (lf 827459)) (node (lf 974959) (lf 129755928952906) (lf 974959) (lf 974959))) (node (node (lf 33537051025429) (lf 15033171984) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486173319) (lf 123152819290184) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 97865662087176) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 1098979471933538360) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908921) (lf 7600869292068403839004) (lf 1908921) (lf 1908921)) (node (lf 53331750412361) (lf 891789698409218060) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936103172250566708) (lf 882782498953134092) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 837768494254080052) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 778332) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 103366038880306) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429659287) (lf 1335408) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 917576) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 108864469696582) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 134156257230956) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 113257214492688) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874249) (lf 1117015866581385312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 8707800054874742849596) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 936857580318883910) (lf 1335429)) (node (lf 1269911) (lf 10200924184) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 1135030259722092640) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 7674737322161552801800) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3342685) (lf 9597722763) (lf 9597722763)) (node (lf 129754989936780) (lf 138548935098396) (lf 129754989936780) (lf 129754989936780)) (node (lf 50033618214931) (lf 891817739512496148) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 129752305074196) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1597456) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 112162266546228) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 1062940778773078054) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 107764756545596) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88520954912905) (lf 10200743952) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 123159932829786) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1044950575089516626) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 7674674294856513683506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1062964968028864594) (lf 1409392645)) (node (lf 10805813401) (lf 123155503644696) (lf 10805813401) (lf 10805813401)) (node (lf 1062963875027697860) (lf 1004396184519131144) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986913395) (lf 81373255860236) (lf 7986913395) (lf 7986913395))) (node (node (lf 1206980094170578948) (lf 3211625) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 102816485367955) (lf 963856089681149980) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 12819185706) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393785) (lf 1044916484390486036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99516071190675) (lf 548910) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 53332555735073) (lf 1004418177973239864) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 134153572876356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361555) (lf 98960878764048) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 138552156323912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7674476113383164837896) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 9002893914660080746552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 8265123213309972791320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967751) (lf 860268902083624972) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 127552744914956) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 3457393) (lf 3154239495) (lf 3154239495)) (node (lf 64325524299827) (lf 13825065006) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430036119) (lf 13557555274) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 101166478721066) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 1671203) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 123157785346106) (lf 103916399648939) (lf 103916399648939)) (node (lf 876579) (lf 891820484734795844) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 127557308317776) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 13690798096) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 138546787516488) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 108860778528776) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 7453367414664683094076) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271621) (lf 3227987) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 6863008536317934354460) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 945860934504169484) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549875) (lf 8560226075896518934540) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 846777897163571348) (lf 117659824472116) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 51133398212635) (lf 15571083368) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 114361155321906) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 16643981379) (lf 14429642887) (lf 14429642887)) (node (lf 12685107381) (lf 14362968150) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 1062958370959122502) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 7674692302657953431590) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413228684) (lf 1117010363385823248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12101532530700077006856) (lf 8265123242996786741326) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13429788193594314408036) (lf 7305739390291907379208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 8707908141265799938108) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 8707908146763358076998) (lf 1335431)) (node (lf 1237135) (lf 918833290231054360) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 1564767) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 909801897694150664) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1008892084880998428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 1004413777510744084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 7674674278363839266836) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 10939662352) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 963869283820683316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716380) (lf 891817740988891178) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 115461338054716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805780617) (lf 10469212176) (lf 10805780617) (lf 10805780617)) (node (lf 1614019) (lf 15033303136) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1098993770618060882) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 1099005860212703324) (lf 10000343173)) (node (lf 1335331) (lf 112160387170328) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 882780300131205128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 8559955859918876213260) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758472331) (lf 3506539) (lf 13758472331) (lf 13758472331)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 1613973) (lf 14966734898) (lf 1613973) (lf 1613973)) (node (lf 66528306077753) (lf 101166210285606) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622839) (lf 112162400436278) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 1098979471933300792) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1153060609204256956) (lf 13288308806) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12550627475) (lf 12214255632) (lf 12550627475) (lf 12550627475)) (node (lf 56630687883271) (lf 113257214492744) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487820872) (lf 6936642379230459625480) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 9002902921859335503928) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 1134990677303492632) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813078204559) (lf 9396019212) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415221) (lf 7231952416195958210572) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 917550) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 13959422032) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 111062083518506) (lf 17249018041) (lf 17249018041))) (node (node (lf 3691175955) (lf 13825761358) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 112162668871738) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 122608700588100) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 127557442535506) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 7516782608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 981902380201885782) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 9127559176) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 8560172059089269456956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 8264961085922410414108) (lf 12550758539) (lf 12550758539)) (node (lf 62127843385361) (lf 76972190040076) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980582645) (lf 91269397528596) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675520925844) (lf 136351522422836) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357895706) (lf 15839518828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 129754318340146) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 113260637044808) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 16644669560) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1004418179181199434) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 1098969576328888358) (lf 8658034785) (lf 8658034785))) (node (node (lf 270351) (lf 123152819290128) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 9298167932724164952142) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 9002839845076273135624) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244331) (lf 8707755023276515573828) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p35922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d487a51018bae4402870c3a321c1438e1d190e2a1d7195c87550c987464322850c3972141427e125909ea1870e3486150cf8746433a85ec399217943061cf90c0a12b0e7c84a50c78a5e431a39fc3930e7d11ae299846a876f0e7c1db45078a5e141a210c3a30841106e1d1841a88330e8c20c505984964162232c53308c9118e299846288d314cc234431f872a0c7a191c39506450c961ca832486d70e4c1b5436587260d921b1c39306c5098612382608587092c16142c784960b1a257c3a5095d0f661d083d889b714c426d431d872a0c72190c39506410b2e12582ca858b092c16242c984960b22142c24905090f5e1d083d687a70e841e943d587420f5220ec3a30839107e1d1841e8a1f14bc287450b8a5e142a284c52f0a111436297850ca0a70e8c82945478a5a151a1edc3a107b507ee12581faa1470e54851485d808a21728abc5870d1d43ce07e82ad21e604c28aac18922a7227c3eac8ef0fa91f9e3f3820aa2a300ec1d7514f807603fc8a6c13121f60eba8a5c0ff225945262b3868e910b2294442481b91de206a8a3d1430cd5451633583af228720fc473514181fa44b289fc7cd11cd0f6e03685b307b544f612586fb0dea0b2a1d7c397075d44ee0d681dca27308bc45381dd0fc720d43f151378df60d9229fc5250a7d44d61ca816d063944ce3609131913e23b647788ec9b8f44c46dccdb903b2076c6d64db99b8e07546dc51319b7e36c40eb8e06a25f1d643b08734a25b0e5c01d812f21f60eba895c1b9017607c21b3c39306cd44a610682170349200e2e9808d0ab209ec45988331005449e8928237042e07d22d8c5b10b5a1dca156c2450559449611b81a4a2471bec1b351218ba6090c858511f8b32014c2e28081210f22ec3d5c8990f5520168438804a23b0344150459f8b3e18fc185855904ae1e7c459436987260da288dc3930df60da288cc1bb03ed445e3bb86630e4944562be85c4a227090c046827ca2230fb42be83aea21f023483a510d883e10842298440a217415c8858aeb065a2bfa885d057143944263bc8724a20f0e4c324864d06d541d61cd85d720ea4402882c0390761440e1c986490c9a0d92880c243012a09f21d8c58107611e362c085d3072e090c04680390f1920fe44c883e8f9b22643e650ff8b161ccc34750fd872e075c85090bf21f721043e7c8330f9d1ffe2b285670e0d1fd62c285a921a51efe24082350f021494309839101a20d2444d88a1120e23643f28805120a1efc46b90f9054203c4079862f0c6209dc2cd8051011a00c42e9857904fa20043ff889911d21e6445687f5001e156412b815f0d36082c3aa81a70dca0da287cc6130722034414f50f78c5e23f447f88d2a1eb14943c084810a790eb61cb8581075942de04690b6a16715fc85950f3901a1f12878d0d30f061dca877c09504f5203647b880ca1db3cd42bf8f36a1d7045c257430f871e0c3a874c7a71071439e01a83aca1cb00b483082c10641438e04e841aa1c306f40dc841aa1bf120423a89e4a1bb241c40250db913a436647f87dca1af18c486ad08710c1434e37b86f50ae943462f18620a19f027420e50cd8df21cea865c6130c61432604e841ea18f1bf4254850aa18b0e1c39e48a3914a228a861c6f3036a0d4a860c047076d07ee32b8117058d07e60fc820d03f542c62ac90b10bf942fe16c80fd026142f62d08059078d1e9e47c87a6a17700f406450b990fe241c3e850b7806203ac05950b5908620da1d4c397075142ce38d85fca163230447b88a8a15f1c6433650ad8ba217e2855c397076142a62e985f8a14f0eb42fe90a59076231647488c48ff71c6c33647978f2e2394336478d84fa1fec3c688370761428e35781790641215642a88f7106d42862c1803b0761427e32a87050591427607f8130a13708bc105853b0fca241c44d5099873a18ec07f84a08f97233c3e55097816e1b5642a88f70f5d1b3636686d50ee5425602283b6a127075c05c509182ba1a540c5908f8d9242363ec88a511e517fe37c850a8bf71b4436e87728a9717fc2a585fa8ff317442fe473f8e060d92084c007000a1fe2083c109020e089a39ec73d0eae1cfa3fcc63d0559119e29984668f3f1e7c3fc484b9132212a845c7191ca942263aa8631120a421e48388d0a10b23dc42a48438f1a210a841c43508623d6276fc5d30ba23b7a840c8f70ff541fe38c85fca0ef174c83b48258f3e209243cc79710f141f62cc83c4916f17143c8c791116d21762c4885c90271e5c40948458f22211283dc2891dc141e642c88e910ed41de46085fca0eb100c839c79b100141c62fe906f90aa23dc46047f391f21fca836c28f1e3921761cf8431076d1e6e3cd885ca0d71fcc47c87fca0d3392c2c48e568fe323dc3f848119022419e47487fea0cb2284831c8d90f7d05ce0b98177005941860ba81710059417e0b581690059417606880f2a0b7209c48388faa0b30b9408582c6a0af415c197832b1445415e59d832914754156107821703ed414e0dc81bd083d41462bd86bf0ccd413e108821903ed41361898346a093091c2b382bf04c1411e8229049208d412e7858f1d059e3bda824d0491e4d411682282dd059e3c02824c2d31ddd411e78190459e2a0b5c7764fa99f5218a47d543ab872e0eaa821d043208a00c471b50459b7a410e01980371b5d) (ReplayFast.packedGroup 6 0x2fbc28b8aaea473195428552378ec2427c1905235807e021a919c865114148c6063837b223148be0db813b03e548b606381f0a4570a94861522582ce4892914c10b0585489e88e8724a44b14a41c6869f054a207e187881f117d488e06980d115cd488625784c4a3271dec8c9521f874a0e8c28450a7837607d20b4c21702d605a48bf91ab214d487634f830ea3fb11f48fe521b882207142865219803a054a8d9c4092425218e8d98862a42f1f94434521582ce1a7c85f52138eae1d6c28692118432119a3efc0f30fbe0772907c7e1105d240e0d686eb1206077a906c7d50f45482e028859b21c91f7628b87dca4130e3441387a106a60554151832091531e4445451c1889a112c2cc91c10809481e0d88352a40b02cc901c7b91081480613e805123ff1e64400469d82421a728fec329235d47ee42c8792a3f317148fbc791107147d6381828106d147ce01f90e7005947c688e853aa3df16bc1ec51ed837a07da8f5c7850a8d47a6440889e9117222c44e51e781a603c28f2c785231d204e0ac8157055a204c3ca413f835a04fa8f1c1b7037200b209fc373027d47860ad818aa3bf418c3f450d5a1aa112a8eec8d10c5d476e8d380f2a3b306ec88d51d7836e04ec0fa51d58a7e454c0c651d38eb21d8439d51d18bfa473e3dc88caa39b0a1414b51cb8d4e1dca8e4c6190895471e3288772a38b186414f51c3a2b610fa8e0c79b0fd546fe01c80b6a37b018c04351bb8e060da230bc3730c2d46e628b91b78ef614f28dac6fb0f0a1cea09fc6eb06a904d609f8135005946ce44084d0a36301ec079516da2da18ba8d7c23500f646b629f9153031546ae061814d03e5447e3c0911f21e946a63c888c2a34f1f543de51a5a0ca14fa8d1d0dd0f75468610f81a4a33f4184191490f81b61132287c7050a1d1a760d481dc8c2f1bac0d6838d0a2e1dec11785251136227441390d9119e0d541a981dd03be1c9c392890f011a174c31e80fd0bf22304840880d0fde09ec156869d0c2e22b28cec16d064145ce3089172a337010c06447e7a1b21f9a481c7270fc71f8c4815199836a1bcc1aa519782da0c8a8cac4090a11464e88f853ca32305740c5518f8472151a8c6c5a708c51f4e3e98186a31706f428651898946141a8c3c611089546162d983d8a30706bc28a91818dd213fa8bcc22f22f145fe11b814303e545f620680a8a2f7236c3184745881218ce0e387050a1918b631987450c5945e687a90db03bd45de3c587c5025d45d64518808a2e7034c225517185220a3c220516fa0c603ca3e9d0d90fa545b68b3853ea2d70eec1fa51698a7a459e45188da91bb2374079516590c21eea8b1c4dd07b11f7e83187dea2c321e441e515f8dd213f28aec00d016d447e393911d919e2272888d0f5221b419407950fd907e1faa877c8ad1135439e02e805f044d43963cc87eaa17f082c45848dd8f862372857c5832289429e05e802ca137034c07950938a2e14ea83fc15d121141f60d5878aa0eb20c44534911822e195c164490f8e4a15fc39347bf87261efa401c243100524361d1910c92170e5487249098a4a426a483c397214d167e120859e920b0f9c88f48ff806e424a47ec57f215d23e62bf907e91ef00d488848ef812a41d2474c39122391fd612387f487630e5c1d848e5872e439a46cc03b21f922962eb90ee91330e6483e488d807642fa14fc391053d09f6121827c84f7090c13d44078736101a29ec5250a790f061cc83c0878f0e641e34311871e0c4212bc24104ad0956120825484a7090412942a187220a82201c39b08050abe12282ae906b00ec1d5449f873a127a1e1c39907850f161cc83c487930e641e4449b873a126a24ec39d093913fe29384fe889714ac22547e5906a1f92418c8351061207e41a881e901720d440547db906a1f6a3e1c8350f85082e452820a8fc322943f04867914a219a429c8a511191f0645287c09067229442947d9914a1f62007c833001d1ee641987b88f5b20cc3d648179066205a3ccc8990f31225644c88948f6f22643db487b913221ea3cec8d90f39235e46c88d690cb2364432485191b22142403c8d9100d22064778880909f23bc42748cf91fe23f2445c8ff111520a647f8828915b241c45647a1920e1e82444c907111121fe483887e90c3241c4304827920e209a40cc9071031233646788e49127233c449489191d22242437c8e910dd216647488588f6723a43d9461b91f2186a436c8f910d91fbe47b87ee8f1723dc3c5487391ee21ca3aac90d0ea922fe4888754916724243aa48b1921e1d52457c90b0ea922b648287548c37233430d45d9917e17622acc8af0ab122ae4568558915322ac2ac47ef915215623f6c8b30ab11fae458855884171fb410547e98fd6082a3f2c7ef04151e8e3f4820a8f431f94105405b8f42016a3cec7a300b5003e3ce800e8f331e6400747958f2a003a3c9c793001d1e3e3c7800e8f171e2c00747dd845e149429e889d11fe1f740d681dd11fa1bac392889b120e209c16c8352a2b7108420f915988a211021a8c38d06a10d4e1c6835286ab0e341aa44fd8a4e13f2267c529099d134629484d0889314ac224444f8a56113a226c52b089910061cd8400880b0e6c20243ff87360ffa250c39d094114ee292853a8a73149429c5137872644da2ffc52f0bfd448e1c99122a1eb)) (q (ReplayFast.packedGroup 6 0xcb45b853078ada0a12982c6d90b95367e07f8393072a4ad4165864d1b3d4c0e07e80ff197a4ad46725301806a0ebc874807ea5ff212c3f551458d66451297ec7971091325e196911498830f7c1f68c40987b325c61e92fb99e615f46654c3d992e30f465847a390361e8a441c5650c1521964328882a5f30bfc97882f8a5ef1e442e052f584ca32c2979c1050f154bc61c9839525df042c16552ed807e4bae0cd8086a5d3057492b92e5a11a0622694d283100a23a261ecd29187a332c67992cd19a20f7c1ca92e5185e018413482611982156c2b292e9117722ec41f83a8a5d34a2c35f8d010d16182a972c59900a60f7c1cb88f7106e210c1e2844310721e4442087ad006a01fc2e18479091e3372694cc3d1a52332c9668cd119e60f7c57852e18982322a96fc053010143f635f8afe9aab15b43474d2999960b346aa92cd072a33cc6688cbd07be43f46608269185e00d402992df1a0218f416c82d7191633146948709075e210441e87ad119a0204333929382fa4a4a694c3930712072c0f7828d18ba34a465b52dfa59a33441668d55197a33cc1ef90fd19824a6464582d50522331225dc4bb19c943f6166839305a60b441678d01191633143998389039607bc1468c5d196e00e4694c3af24064a7261ecccb187a4b346948cd121fa33ea96cc791251543f6679863d04ca30bc60f8599048a0e5c1c592d919ae4b7465b85d325be1faa694cc3d19e64b346688cbd19f64ad41ef8599072e0e4c1ca8ce50c7634a413085650ace0b2c011810b050a322c65b803b0486174c87e83ae9a530f7c1cb8393072a012c00d801d00c20b2c617856d11ee0a1441b8cb7048634a261ec393072a4b846798c3d197a4b9400e82cb0c9a3402972d2e5197a332c1c9839504c2159c165810b01ee0b346808c8b05ce44b4660818525c54b9665e8d5587260e5416282c30ace00741304c3da59a4b946aa83e718794b9696683df07da4b92970d2e119e5026e04d8284a5cf02340594c3d84ca30f2972c26518814b8697092e384ca30ba970d2cd19a20e2c6658c1f19f64b649708cd6a5b300d42cc83e700a60e6412285d1075e20dc420883910861fbc3d692d8a5c300d460f859907ce014c1cc824507164b7465b85d325be22ec3f585c30b8a1914321863f0efa188c4588885075e20dc42088430f5a0f1c2678080a5bf00d41f3883f075d4b761c992db8bd6029c14252d98f2222641e386450c8618fc04085c30b8a1844267877d1b0722144584d298b320e646c14c9799624b3464b85770b12163c2c683950ab609841c9855d0036157c00e82cb19e633441c98285196e16641cc82431a0233ec65e8d29097e174c3f78c8b19da237c16c88fc9b07210c3f788990bae174c221841d1b0534a631e863b096234a2454c8a90b894b5e2e987eea5ab099c65852d380220eda64bcc97076e01046174d978bae100a5a3d2d5168d35be16682c49ad3159420e4c97a5a632c49668771044a0e548609095076e004400984b125a209842b285a9083e11ac66b8c971b2e2d9264bc213043607cc6b78d69192e368e2788aa89b2f0eec1f38bdb1b2e13c46d152d5865a2dfa969ccb1259a08843b684b109b62dda64bcc6d192e075c6b752d18ece086c967c4b10a154b361ca92cb8b664b260368260a58f177c86452c5810e4b0e00d80c8878316641e052c189a64afe03183d8a57b02542eb8404a577023c05b52b98c6a128295bcacf065a285a95ac393072a4ace08b865705954ac62ef860aa55f01041db52ad851e0bfa955c58921294aa621a83b6a54f1c2430552a5974a0cb459c52a3825e44fc33552a18c9a0b1294fd1cf016d4a7604680b6a537174c8895299872a067494bc6db068d4a560eb8130a5271acc1a3529187ce166402983c6a51f1d7c3b6928d897a1b8a945c3df0b324452944c83f21554a1e2d383d8a50b233433552838c2618ba940c38d0dd622b2916c211043248b293fcaf106e22d425dfcbbf24fe2ef423c89dca4ff120423a89d8977f277c5df8477179d471e32a91c6a4fb1bac393527b8b1e425293cc6950d81472606d91c8a44f1444374877b045e46e41ba9226a4ef014401a808121d20eaa93ac1c70e0a142a8eac23300f611f48ea5273847647aa938c1ad24df1bac1a9526d8f0a18241be873aa4d71ab419252698ef6144429e51e7846a11dc8f35267846a11f429f44cf82ba1a5426752658546196c17e4729a23a1ca2481c3731205498e44f88a111da235c364874f0c554986830802d05660c82594c2b706cd2c9e59385bd16510c46196815b0d2e0c4292fcff31d4b39a40eb8ea4a4bb05e426d525b8a22285292cc6e92325495e34a86c4822304540888226a35b08cc8d65255872606ec113525383760da25e0d25324aa2f5423c8bc0a4ab11cc23f8c00a4a7280c4f8847113c149460de840f0a19478603d91e0a35746ac917802ca49f06e48bec0dd22f948760b3921ca49b02f42068438a3f30b349149046a3b347e41d7437f86fe4762925c19d033609d28eec8ad23b94926069822d08ee46e4923d06501e120760b3869f0416207418752458272051c01651dfa3be03c28edc235234a03ca0c6c22d024a01ec8ed818ca47348e40e082c2a487162c347524180a2095a91fc07b031548e60fd9239058948f6092822b03b9483e90781dca477) (q (ReplayFast.packedGroup 6 0x441ce85df0bd61e741518dbd1bc6373407f857f048602349449355222609ec06b805b0fdd035e02088c10f91016e1ce88730f16128424f816501ae09441df90c31052016a3cec011002a00bc023804126ae17ac2ef85cd0c7630c46de8c2d1bc637346e780ff0afe090c046935b069a4d5413d879d118a1f2647c8dde8f3b03fc31d839d10ee1f244558793093e42740b280d704a20efc0e8879ca6ab15942e6839d1002419c43d87991156127c26383bf26a94d6e157881125354d5e9ab93599b9e0b646de5357859a17ac2ef856d0aca18ec1ce82c9058e0d246de8de31b9a03fc16f8243011a4a6c6e88801062621ec3cc8dcb093e0164263935587b2375a9a9c0411bc94d461a4929aa69f023c07f81d709e204c43e2908510e610149a6c55509414d2e2d383d68f3b1e743f4534981fe075c278929d094221cc3d7534781fe376c6ec8ddf011e075c27884a110fa21dc3dc8859112202c420084770a35205643d8814a68b127c00583c6a6870b840ea909ca6831be4283533f8bbe107299ec5eb083d4cee0d08195044d4ce638c8518a657023c98553298b320f9c02983c4a6171744201528985c21fec0ea88e70f9a42728a2c59b248142ce1f786290b8541c63e7812e95d31abc92e4acb8aba156c22883d700361072471c08f0ba241c420145e184fe070c1b1454f919a0abc44683730cd912ee17892968213041432284a08137153c65e8ccb18ba042466090b3013612ec6458cc505aa03f46658397116a0e4c1ca85e1196e0d2c5658ae9049e09bc13692fb19e630bc1f688f7225a20e40be8791068e1acc2e245e1998a0b5407e93288977153c6658c5d021242cc04d8cc1197a12ec66282d72532340225dc54f197a178431e8645097634022f0d0b30a9e332c62e81091982026c1ca826f19e609b461783ed26164bec0ce9299068e4514680409b998a330465e82cd2656322c1798d010b0618f49448cb70bc2026c67d85cd11c54cde46688c6a51333041798d010c7a160c1668cc52672001499b866d2512239a99cc34b0c7a0abc40688df0cda4cde38e8ceca65732f407e82cd2656153499b532b998a0b3407e9329196e0d2c01d82af102a1f3499553298bc233ec2c09328a1670a3c62e4109997a31740848581216633ea99ac4f1094142ce2f08cb7116a0c0c1c98395164a0d2c14a8cc4821332f48598c5d02120b3c99a4109991604240829331896a3392084cc8b26624c2c2608d01116a0c0c31e8109101a237c33586bf04e233ca998c8b5060612d46728645055a4a2440a50b3997a03f401d82d1216604bc996c7cb107a42aa859c03b116a0c0c62e8185185e00f499888b50096018c66885a104e233cc1ef83af04ae367e3cf88408a9f153c6658c5d265a0b348598d0105da0bac6458d9f19164cde9948cc4a66305f40c28087185d4ca601d90ab10821f3c99550b398ba4cc495a8ce50a9e317499682cd199642cc9788c8b26521fec99a5329a652239a859d0b326614cbe944932ea16715b404d8cb70ba64ad4672863b059a4cdc64582e9198a238e38d866d11c623148595337a56a339431d82cd2652239c336871b266b0a3c662532d99960e4c1ca82c324520b140118c8b0ada19341428d01196e4cb414a933519da1c6467d5335852a33ec2e99333a6524cbe46485fca65b34046458cc5265e4cb4998c29319f54cbe3b3875f05261cda996c2e10e362c022a7c54f0b06332a2a7d2b507260e546658d010c9a0b2c16282ed01ee3394645803b0afa16042a6854f116a09041c983950c9a0b2c162801d059a0bac6628cf318ba33ec2f08cb726561f14439849f0942131c27792c719ae02543c58059250e3342995c13103b233b2994c83f21414c9e2b3855f0b954b1601e92c4a64b42ac85285f8a647193417582c49b3f03dc6cf53218a52127a98fc5850b954c76028818500f91fee31d87faa637174c2fb409b8726026a98cc3ed11c94c4e03192eca61f1afc33552f5802a007404352e3802a008c06452c7885a4b1a2f0c3930bc2026a96ec5d311f14b5604784f10809421e1f392de9963166431483e30b85310603f90870b8530f60478402916b32c41328c3d116a30bc0188c5c987b4bd462088b525aa30f465892cd0ee208946798cd12616332c218842b08d2337466b8629088a2e1a620c8b5187a32c4620930f04ca4c2a620c8b51962317401892e2916b30f462088b525ba4c3e665843519f54b7645a8c4125aa30f465892cd19e6334466584310856337466b85d1262522d69878c5d19f630f46208ccb25aa33cc65892cd19a24b7465b85d3262633742118cd704361d9c2868ced011a090c2bc8599072a09941318c2f1982014c1f393190f4a1ebc45a88c125be4a742e287f9065a145459a53198732210c3f7878b078e18d424c80f7098e12bc67252dda5aa33cc2bc92dd19ae023c6768287198a076c38f9317816e473c3fc531580c24bb2989c5790b320f8c31485c3235217e2987d30f051632da988c7af210a100a987cc4125aa30f465892cd19e633446658c5d085e10a40468cdd19ae0f8c22285d70806215c422889900a64b8a970c8010f6e4a72620d2d519e615f465892cd04ca31041d788390f2221043d6826319a230bc660928b25be1afc0c292e11a014c3607f812e987b32c41338c3ca61700d46175309965a) (ReplayFast.packedGroup 6 0x1f7a12ac59b00a20952227c57d089d125e01c8cce889f0ebc1f683df07d2359c5248c46888f166c2cc83bd996a0f6c66a41d3a4060eba0b0c1a309d9035606a8c8e82072a8c2898bd081ab12fc6279391199e035466d803919ee15f41cb84b50a62148c299808f089e308c6d083bd07da23dc0818837108220e442187f1210a1eb43dc8791080a100c0e984f502c235b41ed8d0f0b3601448a2825524ee17142e186970c26056c35d8d3a82c31664029844702c20f1a227c03925aa215485543bd99ee15f425a852d0a62312c0cd8a49215635b441c879109da1acc94540d5896a03546bf85d10bae36741458d2082c3171404086b50d76360c2674103807215f485588410f72132a06ac555189e4e44667803919ee15f429190ab106e210443987b91ae630846c48161188a0fb406a84a1001a040408183bd0c2a113c0e984970997038c0594497a42e112a0e9c03903a603a4058444f815611b4075843913ad0ef62978533177503561f68c21007215f485588390f2220dc3f888430aa214c429185330de213cc06a93291aca0f6c6848051228a095493b85c52602170c34b861302b61aec07180e9217d035637883ed184200e42be90ab106e21042ab83970a4603542658497077a0364046844e899714b42988bc6877b14c42998497077a003c6b2805107b63422227c0ab0a5a17645d840d58c2a13cc37880390afa42ac41e88cd10821ee441b88731086155428886670d6a1aec45688b11136219c06a844f0a6e132c9a240d583fe03549ca853e8a6f219c1058537089505869c88d731b12313c667803919ee15f4855883d119a20dc43988430aae15541cb80ab0a5a14c40cd81610de229246b283df26fe4d1424b83bd01b202342ec93990a22363433345d98c2a10fc21c85ef08da17629cdc86708954e662968bb0a68b15542a89344877b125c1de878aa72b00e42899398a6ff29246b2937f1a12066c3ae852d0a621dac27682690dc529262988533235905860cd8071007215f4855883d1126233442087b9106e21cc055852d0a5e14cc24d84a1001a03dc0b0939517b62fdc52484390466061c23687d10faa2eec43f889f07be14fc3a184d0a72b066c01f80710a5a14c46c69394a73311dc0584d73a72235cc682539787da02029cac6670cd61c541668153039602c428d8da988ee034c8ed4d738aaa313c667803919ee15f4855883710e613c425081030936058407b9085011e100441e8893119a21043dc85231ae600fc0cd8da90cce19ac38a82cd02a6072c058851b08ee034c11a853f113630743d04da9833614b42988d8d8d6613b26b9cccf007233dc2be90ab10721e44296853118660fb46c686b30d7e35cc2764d8d8aa217126b9c19d1985238645b88e09abf0e6c9c781050f2934ee27b84f5217d346629885331a320f6c6bc410d8a6214bc0864d1382160b22627d39119ee36a46b984bf1abe15ec85588390f22313c3598d5f015614b42998d13092210e2689cd130a5a14cc69d848d1b1934ee296853307d216fc5d584751761313e9c88cf71b5235cc25f8d5f0af642ac41c87910a5a14c462786bf1a7606742764c4f99ee357c6278d130af61712627c52d0a620fb4276819b189d35ce01c84bf1abd344e29885330b36166468983db1ae54e4e8b3862e8bb3112c43385d8a7231304647538f89e204229c6c64d02160bb4164538b83b602da9c4c8410f7202da9c3d29d24060ec29c2c03d010d4e0e360938191da22ba9bfc0590b420f129bec63b227e4272559c52f0a6611142788ab28f2b21e43ca47938f262164995537ba2621b229bcc85507614dde2c987eea12f425c20253758ba213c41ff47978f2e20f29b9c56d095d41c68388840a6e314bc299936f814e17ac210536d8c9a0b2206cc0d501b21e2a9b5c5310a5e43aa89fd13f0cd94da61908323056a4d9e12d8574883b10749b38a570a2e29629b3c5130a2a296a8e2c0db23894d9687584c4a6c70c8c1625361845e4d7e9a3853ca6bb43ec095535b81fe18ec87253578f661ea29aac4770a7d4d4e1c3873aa69f1e0424090f5268f459c31853438f661e4a086c10d095d153e31e80fd075e20dc420883d101a1f3c2a750eb874a43aa992c52f0a66496e2ef8418a35b018c1ea51858e0a071c1b44c2d86e628aa508c58126491f2603691848f3b44c4362441d941e496c5084165867a0c8a06bd1f70b85016e0208047005e00540098495076a4d4c31d805b1b7a30cc61780ff01ae0b349ac82e105be374c6e88ddf03ae1e7416182c9062619546e581651bb2107420f84ef0a161284829887d10ee1f3c448812b02fa1f24228845315d2471c36f854109d91f266ed89a3153211f428d4165848201040238dbd1bbe075c07f863b005e0e741fc808f09e205949a3887d10ee11b43e7800f112204ac02b851f0a361c548d6479d9bbe12541ab92751b9a107c6ec84f10bae128483c92d481af01040238dbd005e035c3e6909d077f075c6ef40d78082035c6f1863b11ce23f46ef40d78082011c6de80ff0c760ed4017801301ae376420f84ef094221f43e783be81af01040238dbd005e035a1dfd3430522374a128c3e31131016e020804700b603fc6de405ba6a6010402d85cd0c7637640b2887710b24b546ef4165808212842788dde81af4d3c6ef405b8b9a18ec0208047005e)))) (q (q (ReplayFast.packedGroup 6 0x404e2398b1c81db11f43bf80ec9c6738cc80983e1203d03b611a853f20ca03b29f6cfb11bf20f847dc53eb82264f4a88ac20303b9078628b91b921b607823eec77b0fb922ee45d9114a7d326fc19589b4a7cf28e41978ba4a7cb3dac6f183ed1e694f8e16c8e80a7c33d1474582d91de54f7e0208086a7bb017c26d53db8efe4dea8d7c1c706d5423e34b908f235d4d669ac8de4a2d7376c8b58f2ca7b305740ad8b4a8f3b198c3ce853ea7af198c92b4e1d9c3a38d41ef8e14a7ab01ac26b83d8a7a70d6416453d184664f428fec15b23f94f4634b815b0efe14fc44f87d5103623b4954818905b21b129e7c7770cc61b129e6c69702b642fa9e5c77f279308cc29f53c79eb60b4c77b53bb9e0a4eec6e853c59ed63d0c1ef8f34a7870b6475e53c19b3e170a3d5c7ab100142f685283b090971fdc42590bca77f115c03683d6a7674ecc6f1539d80264e729decde507c23d128b5c3e11e7521361dd916b09a221fc42653bb87c23c1a9dcc4b115d14ede3ad87690d0a1724371462b8efa18aa9dac0331ba94ece1f38f42a76304948aad1550a7d4ebe1dd84d0a75b042c16353ab820e054a7ffc3e707da3ffa9d4c4e509214e9e0289300a74b044425753a382920bfa9bdd37b0a7d02e634b86c8816b02e400180b4a697018c9a550e9a1d22392898d1310a7d18ae34b862b0d924e8647688d4a73f228446b862aa73b006c0435399821e0b1a9cac06307ad4e2631e80fd055d035e06b83aea6ff367c1d74d0781fa341a6afc8eb0d8924361228d5e903b14a440e490b8bc624322b8c5711215241e2c08906a61f15ec9875289811a4e2a333c57f0ccd42ce2bc90b28ff70b843fd52598afe4a228f0c51124b134a63098d28a35f08c48f04169841e05a27fec47d235d1f761b887dc9c33168c70c4e179ffa385a90bc113242d43fe11790fe9aff08d46bf45c38afa170a9a7c0392155383e0ba8e0ea3ef1abc8fb416582da0592938c37324e14a661799298a4db1bec93651ed847247b28dcc22f237144161cb9104914b090c4524d878912361a9a6c5990b363de29a2c3e307d23ca298cc57d26314cd604685d304f54c9620680dd08c94b5e2d185a50ee54ae62c492aea5531a5c1874bbb8a7a48cc22649eb89464a2a4edc9eb1792276c23b8bba977f27bc5df528b837a142a4f5c9eb08fa11cc5fb49eb93f611bc4f5456985be37922b0c5690ac2172a92ec06b07a927fe10b820f03e527be4f789ff08e611fc5fd49ff93de27b423889fe9ff7178c2104e198bb616142ba49ef88fa11ec23789ee9c2316ac1eb4bed80ce089a4f4cbed08fa11ec4f44bed93ce11fc5f64e0f84b20c8a224c0d308ee1122706ce0d1c1e3ff41f38e189c1f383470b8e0f07c63842706ce0d1ffa3fec70c4e0d9c2e38327fdcffd07de3fea804cf5707ca3d0270cce1920113ff61f58ffca0330f7c1f48f3a9ffb0fb41f090189c330fbc1f28ffc9c2f386471383df1c2d38661f483dd1c31485e10e821b2407471c16451f78966497287fc5130a75438e44888769b1b18742ba4d87881246cc6c1c547041a0844286876308cd35fe0688481248e43d26b9c0d308f218442264d678eb61d8c39a4d658c224d3a690c22f03b9343e3bf92569a0f18f41564c1d8a5a14bc5e48a9d0a2e2f32320c2d9197d170e1ef91508a4703fc99a44fb85ce0b1a1e3c64d0d1d0a5614a84bd199d0a569c883c71a0e0a541de83df0afa111c01d80ff075e210441c87cf0f221714264812b065e04c2264cc6103ae33c21e3c29518c2330c1de83df088e15f42db80d5006e0ebc41c87910b8a170c3be88410f5a20dc43988431a0e03fc32d8cb50a4630741348c3300a64ca496f83c7260218440bf81830992495c06988eb11ea1f9445684fb0c821282683c4b319d132c643f88ea852b12cc67493911a1e32c401d83bd07be15f41d788390f2220f444988410f9e20dc43984470a5e17143598cff258e162c69082951a0e1934347870919b633c468484f10a3d348629792c701fe04c466d8cf11a1213c495c90fe9a1f32c41de83df0afa14bc1669391007603fc1d78837108221cc3e7813119fe4b1c66d8cf11a124e3c1758cbe9a1333c40ec8cc89a0f32fc16a8cc899630ef41ef857d0a5a14cc2608c8f00760ebc41c87911962325e2488ce0989f13c49a692d498470b8461143bd8a6214cc1de4c2383b21c749be431180760ebc41b880d01fa0ab4188912c8f8f1e9c3e34c218a6214cc69783db1a0d111e2988533088d304e18982c4978f163402292a891ef14bc299842b21c51856121857925ad125e6c384f11b39113e30a8ac681ab03549b888f7264a10a4647849719764c942128ce1178e4c94214842519ee333c227884110721ee43c892e707d215f4111852d0ed614cc619819b04ca09b46098cb50646330c23c84810b362d2464b8a4a982709942e1859b19692f1e9928429084a33dc5e387b91082113c6674bc7a64a109497380eb19c123de6478cff01aa33dc9b88cbb19e223dc25f8cce91ef174c0468579072e00e43ef8d05096a33a4882878d106e210441d834910e61ee4462938d016e17f465f8515021121568fb91148ccf1c6433347df872e4b7485291048de318ec33546bb8046054a35ac8410f724b9a30acc130a26305a2ecc10b02a5155e08282ae8a6f4e2485544cb845a) (ReplayFast.packedGroup 6 0x520e3be9482a87b1aa4a1e5411865a5042a21c6af2885243e30c890ea8771aa4a1d54458dfa51129f7c6af27dd494638092509a77149c69d481382b6204a9eec06327b953f634582fea9af535ca054e1188ae3842a7dc4db09d953e685283a88d6b1ad41d751538466454aa7bc8911075534ea698a98a9eb070ca5854f380763a3a9c9c77d25d114e63c093930a7145a63c091690c5d53c634594ef87064e8aa76c5ad0c4136ee2d584570c4136d66da83df1b7553aea758ddea0430fb41f090209b2f02546cb54eb9bca37546d78dbd11b2373aa74c05921c9539e04681d7016153960ea937ca9c7160c7b64ec580a2014c76254e18b0215f47b5535f806a42ba7e3c8cd0c7619b27d8c78126bd37e67d88df907da3f1aa6fcead07d63722a6ed4dd1c1238041f48e04a9bb53741f783ed1fb153767ef83eb1fd9536e04a890ca1a3117486851d1807642ba059c5d3011a474405954d98b0243b27bcc05300a23de2a6bc781268d53565be8b7b08f62d92a69caad08e22a9aa68c14922512cc61968b3096c306bc0d68b60a8ff3ee41f483e31f5d50b6196942ca8db51fca3654cfa81616f49a354cd8b7a18c2690c1af0a2634828b3c53922ce18b2739c3e11ce5532e0a782fea6d31e048b65367866e512c9b4521d866e512c0bc93ef287a4d9a55cca83243a2ae2a64c4a709d941d616582fc827f46e483a813ea83f507c17f54c78b160f1aa62c38721991e763bf879ca2631dfc8988d0ea553270c4ea4203a552080c1a954c3837a45fa88ec37116a5445e88e9116a98327541ba89b4a97f20a493854bd80b2095a846c15d211a495aa5dc14f03f1424e3bb9092909b01ec23f85bd0d2a057442649c3933e0dcc4e15115865e445282dd05b027d52e61b78371152d52de1b88b5a8fc70dd43f154b58456267aa59c5db0c1552c61bb8368951f144454754af95c62b341b88ad0a95b18142ba537b8efe1a549bd5497a92e28b2a55c9b52953274c1978996a7d34fa44e954a782824492a52c11b05f5507e1bb941ea8bf0ac4a2f8366a7eb01649fa54a393a6265c19689bea9431dec5dd549f846a1dfc23e937aa93b08342a3549b879a01ba9d8c7812761526623789f2a58700449615497865e2bc2a4ac5d3120d4fee24089e28aaf18f42ab53d38eee2e8a3b7c7710ede1da4192822727f64f4aa49c36f16a147c628b91f0a7f71dc43b7810f27f54d4e3b1875b26a5524613f80a886a30d541a8874905a61b02134c32104d20c92a47ca9116ae0dcc5d1548d8a262de291dd23b17e5522e3f89144a9133a5c16c8efea90f1934163548595fa2d641b78a92a9071dfc5cf54818a262e6a5a5c6950d2e2d2aa3fc22f0466282a586ce0f24c12c1e5868b090a222c1aa3ec375175151ee2c49448a8f34f9c57e54778b560f4aa3ac01f0036004412c906100dd51ce5d38a9306e62d62a38ca1d14160dd451e546f8ec61d6c33b8736973b2a5c2898b9c968305740ad8b408ae3383c2b8546d946e08ac54850df96fa437c5bd546b8b0a5122a30c5812601403e3b887630ede1d6ca304e2d8b7a38b480e83e1201d242e485843ea8d3026404b8226a8cf004400980e0a8cb044c1ac82c2a8c70a9490e54618b620982a2fc2170641441e883868ea8bb09241258967235e252aa2dd44b1289416e82d927c8fc71ba428a81af0fc52c4e2888b129213144c0d78908a8b34e8436352e5a5ca1b22a2bc24b06494efe2d593bea8ab007c1eb53e1a8424d641f293e0a8770ce4a1d5355846a4d52a29c5670ada18823f1c1dd0fc6445aa16c15b0d2e50b2a28c68f208d44563bd81250a2e4452a1bc777045e50daa27c4a90812141aa26c04302a5512e123824b063d50de1ba9436a22b08ac29d889f113a1f5486c9115031150de28b8663286e14ea47dd2810dd60dcc47d8724a41f49c41b981ad241d51262d185ca9b1b187c6c6544785720d9a8a9d153030d510e0bc944315d15116254928aa887195c19253b182b608cc19493b0a8831d6c3b483430cea1b8aa1fc24b074a195c2ba543d856a0c82a1dc2b523391d0e7a083e11e651b2e23980d310c51b1e36587430d8d50e6117899e81731a5c05c82a526f623ac0fe8819255150de44f889d11da233c3628749222d50d606d886382ce218aa19c6e9035e1c943f181dca3e347c493e486387761a7c4315431a86213b27dccfc71f720f7c7d8543189462ba2a17c15d030d4ede1a193b6a84f0cdca135343a68602daa16d2e50d89078609281e0a8571dfc29f54298046007407054278562428aa12c179064907861ba81e08e531dfc3318728a84750649f083e726b11ca628b91b906ea1ca289cd1390a79506674a94191ed950867ad8e8f05b23bdaa0fc2cb05f5507673b86bf1cf118ae2de862aa837018c232541985b23bf2a0bc3dd1e65502623d940890c7218c2265415a0323d5a85cd0b903154e7e119939ea0334064796541382ba503aa08c15b25511e3e3d3878ea81f0eeca06c69509a1502e3c0853e8a731e0429c54098b7a4e7aa03c3ed07ce3ca2a02cddb1e5a0fb47ab54038d2e0cb4364539f8f024e7c29f54018d1a1642906d20d03114ffe34693fd876616429fdc113044d4236846818aa7f31c7c38d8fcea7ef128c27653f58b420f229f9c0ff093d4fc60c5908d0d894fbe0bc8322906720cc46d501f937a)) (q (ReplayFast.packedGroup 6 0x2ffc25185ff042e547426d49ed8a4a10242958bbd0746103c4c384830e8e198c58d84e1149648745a4832d211e27b2436c89509ba21b25e2c751040208243a392e4975b0a3468190e32ac236ac43c8429085a20f46b08c8313eb160c9a7486d8a4e1494436486b90d6303244ac5270a52301c2948527178a11fc4fa4871a892172c2d3846890db30345e4886b88fe27ea22ec76908ba136a423cd030b060a34017803f2aca12161f58c50890716943538574851b1214677828d0c52340c295852509060fbc43844839a0615ec14686290e32438c24193391126225446388e70bea155482895730082018c04384b1034634d2242c4831a060a3424286290af614a46ae90e30e32356c83784d31ab2211c1f78c3f18b22f8a423cd0322c20a32241cd03051a1214314852b0a4a21b44358d570782211c241486b90da0a343148d030a561494258957710d521b6681828d090a0f8c6ab8d7121c655d2242c57b07d254fa146ccfd05262eb4236828d08722eb4681857b0a4e149463283e9075220dc41e884311260f042428d7118de146c0ed8d46890b340c1f4857b075220dc4399561107221b461d848518b2365261dc3e90a4a340c2bd83a9107a224c29385190e3a30ec1488c6a98770fa42bd83a9106e21ccab0956301d630ec1488c591a9530ee1488c3a98cb0a346664c5980c6149c294852509a64b048d685670812301425784e7002a021a146cbad190e10d4214828c890b31fc2428c4c851b0a3468144858a561494242428d8a4e149425f84b1051a21dcab08c791b2a35f4651955903ae216c449851a851b149c29288591122327463f8c7318b2146cabc81d918ca0a346354c9d9122216429385252ab23604aa88c9c990f340c29385251a46321c6d384bf096232ac6cd81d72aa65582242c3ef0909348e6818d2310b621e4aaf4d23975a10ac6c295791a4555de4218873078255846b54badaaee2eb2abfc5dd0bbe141a437c5df0ae9211e4378846975b14945d684dd176112160758484aafb1be4abdc7850e7121ee43d88e6aaf314ac29380950bae101aabbc3e917720fbc6138cccaae30b7c9874c27876e42549578c2700b655ca5dccd0317721634ab88cfca0df17441ff906f0be9552e1ff954b267155d62588d6aaae712c46245571896233bc8718ce6aadf0114064556d90da215aab5c5530b7d557eab084b11b355576449956890d721ac24152eba10a23043fc4bb9977233328b0c52b0a4a18a4438c48310e2224c99c4bb99a064bac2bb955d22c20ea441b955f177154fea9f956a977311b441b8839108621b41e0956b1b3635dc2698bc5175a10dc2048bb8aad714ac2928629090545869758577075220dc421908507824584aac9566978b149c2948bc4aacf0a4c62f5161a2c2334a6a3c2911a8d45862bb92eb19b2559c673956122c20ea2ab3c5270a52134c5d68bb908122f125dcc52b0a522ee25d6c5291759556629585272ab1557668192eb2ace5574ab54d238512348aab5c57711ca30c2aaec83d11265574ab4d33919dd559eaae85ef04e21642aaed55d19e955961d791612ac1558e2958525090a54fea9f83a8aac318ec29385290935438e29385290c764ce4871849aa673149c2929338a5d74bac666555f8c76149c294887309354bae1f583dd1862334c2ad92bf09a6339c03185770a4e14a431d849b10f220f485590a1005e4bac646555d8b0a33f2aadc0eb00fd0ffe29585270ba20ffa1e0c52b0a520f02aacc08f0801555e8b0954eaaab137c2e55553a1c6146aaa8c1d70a35553e293852901fe1272aa6c4012a97421444752a78a4e149443b8891254e1462049d081012609f40d8878aaa93163421783b6855b191415655478ba2101203fc03100fd47a6a0591e909a1548e06d95228cfb19c433e8d8caa8b0e543528772a67b029c99e4f8b80da551a7c3c3850e7937a67c38f8b07ce37a2a03c1d726f91d0eaa294070e85551e2d983d6aa8b37846ea83df1bad550e74482d91de155068e382c48c9f194c3278772aa7f21bc41d553d8c92191c3b9544f8dfa513a350c6a30d4215d2a56c601295954ee34a86c8a81b0574a06523f846248faa9ac7812a6954e63c18734aa6f1df42409535113e228447688d70d821d3c3185535846a120429f55339c6e0b6472253e3a7c63b52a98c5df084151de1e994772a5f16bc3b9552da5ae172a93fd27f16e52b96308861315c9407e80f952b136e11c44dd552b88fe11e4582501fa03e2c2aa86c2632a1951662de9459299954a630994ccaa4f0e040a081f8aa4b16f4309951724f153363be94ccaa4718648e48295054153d62de94f4aa4305b40d2551f84e209bc0d2551d8b4e172aa8dc5bd0d9151562b59454aa33193416554f5a9ea18c2a8bd3a10c611b2e30886caaa2b0f4c1ec806708cd544e304873caa2319fc371550f8cfe1cf2a67c77d08f6533aa86c2650349542e345873caa13098c19255078d0254161c1873caa0747148e4829590ce2022099c29519ed04b6099800502594d863c093609653029c96d8b2900592d565458b5506e62e2aa80c7810ef62e9aa7fca91174614545cb4c17981a305c28a8ac0a9eb4e843604fb99f7251fc7d983dd1f794c76019931c8ff715fc3fd5259806e4962a76c27f29e917962f294eca9b317bca6c53d38efe4f4aa5ac2312969) (q (ReplayFast.packedGroup 6 0xe941d1894d082e25a428a81af2aca13344bc87772aee24e41c889090a4e22c442991810eaa201c4b8891711de43e2ab2c3a3074a1bacab2507f921213344bc87772aee24e41c883a3074a149411785170a76226c45188b125025592484d5871271133690f84e512da1dec28b907f12d21ba40d784df12ca08bc2928939072214ec484889b111213f426688ad2b0f184c4b8521f9272034448b507f89be2594272896d0a2e1dec49c839107420e8c1d28417129a141c90f81ad0ec60864235896101b613a483f8926a47b0e7c1d1843f12b91f9e0ad838f0fce48f292bc77d24ad56167b48efb05a63c3aac1ce5309e2393a9a0c3a3074a4d02ac0c61126d155de1d083a50d2e1a544a38ae912c955d615882f8aae7557c4b4556f86e649f2ab2c94d0dd2105c4b45563842e083c0fa555f837a487a87fd1e723464712861d36d1222044c2ff41dd835a08bc3bf90ff113e226c44e88ed104e436486181dd05a20b6492b5553aaa63a6416b8e82aaa70b541708f00aa870dcc82d533f88a24cfaa9fd51b064554c626984c4aa3716bc35792bea923070ca485511845e144c89c51938a2e08bc8c954e98f065442a71c0a508412b2e2118acaa88f11bc5905435aa863cdaa15c5db0bba1dca88ac3752229509630386030ae94f3e1c081f8a7171d5c32c52e58d0a16426aac55d1aa94b8659c8a3906522bf2594d2db06ee2ca2953d4e11e6a15e479947dd89021f72951ca3d06e228aa5aec37516b9484e3ab8368a42300e41d7520583de51328e5d105007248128c4ce9505aa3bf28bbc03922c315f42cd80d6a0e7073c07d8130914b365c83988a4a29b395c0eb8e94a1c700ec8a650b982ba42e4a06508fa46654d2837c22f0a2614f26d5c23528553616357942490ab0fb442a93189b074b8494d40b98b7a02e224cc053073a210c3c58499252135862d98263214609826aec4511f15106e050845508352b2e5658451076e00440098d6907ad356e3e6812c9ab31a54a8d47a382b61e8ca0841df835a0dcc0ef4a8594d252e45424d578ece1d7c39c4d4b811e4e2a6a3c5850c1534d642090aa9a4714c48e54ca3a38e0b2a445c55f0c1512ae3ee8afe838318ec07f92a281eb0704255850881df03bc0ff80f481731e0423d80b88e430e3c0ad87e48cc319842f9872086cf085c1b344ff8a7a222c27f4c9d8dfe511a643c0510afa0fb4980420386e2080a641c29303ed31fe30987812a6a12049a34c7992ba256401642ad820a0ab2639c5df083d31be5178b2f06522bca431c4710c22218a632c5c70b9215d262cc249052d30fe21c9531088130ee2be94e2984f15bc2b1860a980f156c1ec4bfb8aca15742e54bef8d4a0c825f1c2b306392f7e8f181f0978b0904028818522ed2ef601b81d5016d2ee61b98b5297631864a1a4bad8ba617f25c6c243011a1e2a5a4c24129d12ad690288e4949718ec25049e98b1a4ac24f3c42b2add20660e0811884070cac15286970dd6080c47593ce840720644138202931306f411c81f48dfb03448ef46838d0619cc2ba450f88fe2ad2100c2010a1e1bf2242c5a707a50a360e289888403279c5c685290a4a14ac2878bf5051a196c3a8820104121d1c5de8f8b13d2138426f8a4b17fa5474242807127e20c9c19693ef169127a625e828c93cf1494287852b0a522fd427085250a1e14ac5de852917ea0a3432d8751040208243a38a4b175a2ff425e91f713d2279c5a44bad8a4a143c295852909be2fd25c7c4a30a112e36146858b19fa0a342c38b8d0c5233d25c6c50f0a5614945fd4b8388fe280259acac108fe26a2523ca35065a2cd2521c70108d1261e1449184930b0494521450f948e14942938b97130e11b44c284a30a1d261652384091309261e5238986968b162c30549878a4e14942948c05130e149c2928529180a0a3423684b30a1d291e26e85270a522e342948d8716ed27b60e3870506cd27a61f583e51aad12164f484851ac127a61f483ef187d279e19693f090df0e8c2c5886e93130704016498788122f824c2c52513d22ec244ac76908d121b6196908e90d714a42938bde908f118c23287690e03087c26d450f8a0e14243b19210882f071c287428d8e02149c292828d17921494293886a851b2ee420b8701108e0a34295852510da261c4c484a30a12141c10b87610906136c2d38cf490db11b420b884710da119c231821909a61422436c417108e1d8c8c44847971e1c0626e8895082e11b437e92131b051bf626e8b8289071bf43808574882f27b426e89ed10da0e8c1468bb90a56149c292848313ce35844c28be717ba105420b84e109be128c2628a4717de2ec46cc811b108e2f141ee8173065a0cbc6ba8b45162a13549b349e7851a120c4f384b11b31279e295852510da0a342418da517ba149c5f384151772340c8718dab254e5582241c9ed10da2ee42928483184e2ec42708a4700f6279a241cbb9074627b44368525130a14ac5ee852717ce1054241828d175a138426f84c5148e2fbc08d8bc5065a0cbc5a2921d16292eb6292886d0a4e2f9c25189ec971f14a42928b8e93db21b42948b7690db21b420489ed170714a42958b8293db13744f6886d081214ac29284df17f927b6436828d13da369414684a3175a36624f6cbb9074621b420785250a56102426e898709061acc1468d0313da) (ReplayFast.packedGroup 6 0x78611581e092b34d1480c481d871e2072475c32f27a10e8e4ac88eb18b20e8aa28d3cb065a1b1444f48eb925a23ac48a516d8052005c2738152a19b0494743423b8476151a687c785219923ae116893501a20e8c47587850496092489b959112de343c149873d0e76474c32d86e50df2259c293916d128a514433f8974a8a3259c29389350c260e443be93cd24af139c491516d8496091c6c2916d297a0c7c4b188f312ea0c9c92b4d0f87460924687829691d723ac496824b04920e8c89b894b06de24f4687950aa23f44d449148eb91d625141258249074644dc4a59451223e25acacc824b1dde24d414c829b0a4a0e441a6959506115666117892cab2b1e044b748eb91d625aa8b6c3a3126a0e441258247041605548b648eb849609241d1913711d656464a581ad125923ae49a911f11d60a64a28c2471d8123ae1d188eb1a1f18244ac48eba97a149412582471b0a0e8c49a839123a61cf4192831f02ca196c0aa83272b2a1e8447589631a1e25d28b6d1d30649447e4b5893504922454496896f01a208b43c090f90902202486e87c111a203c4ac8928290db130c21c43a392f60e8c49a824b049224544b786130ef2514443681a706c6252c0d681b5125a259cacd829723da17bc4b5848122d921b61d1945112de1de449a8613122a0344a2e83910496091c43689451b0a52f419e896312ea248c294869502ba42fa436c3a312de1de448a911f127a0d041a1892312ea21b44a8511f874651444b78935122a0344a2e959d125a0dd4acc894b275e259c29385150fce447cacfc92309ce25aaaced41112960dc4acc5451922a503c118892d1246504419e8341068a252c4a2893d040625d21d1c9350722092c123959d2b3e25ec48a896f127a258c06886130ef2411ca288529122e251434f81672b42517485f8235074625aaa2ec6e50dd21baca2e55a18ef224d4309824b0492069c1b1894b0dd606b4912892d0652566c8bf8922ab3f567449e84df28a1567612582f909820bda186c30d0415566e063895884f30d4c13c8354ab33092c1528eeea8a315cc1258563059a5142a5ec24b048e52f2acbc4b10a0d56564b582331245564e01c929ca23f24d4124911f1afe56462f7958f81560a5a13cc2790b3d563674b82d11dfd3e1e3458f8686130d3c184830b217d562e77b8f0b05a23a3a4c5c47308fe262a1d1c5730ac60e8aac4c24b04920df489b54bd867e245aa08c24b04920dec2b04c598c12031c62c53af838e52f2932c23903e5424e11790929c4308ac9388517105e228c710444d8776218443f844d0e9e4eba362c69702b61f5440d88ed03125044362811b24c94dfe9bf8020aa77134c3e44cb1aa7632c4a0655878d9e1b5c3b9519b813a466aac0cbd3153e14545e45577aa36465a9aec03b26b91a8e35185b4a6bb4d741d75573806a241aab2c3731601557e7338feb03ae3a8aa92c22f045a273aa5ec24b04921c141b5540f845a24529a3d3471c020f9c7ef534787c20f7c70453418b060eba97ec4e9010d3ebe1f38faea48f37dc1ef8dfca47b0f841f68fbca43f18c412685b704e9460621f848ea2d311ac248507f8c2641fa8aac0d308ee44349aa513b84ce1d0a874c7630e713e3e1f68f8ea0ff09341504fc78d4a0c8a710c77b0a7507f601a81fc9a771d8439c478f8f1e0202690c77d10d925f63b484da92f304946904971846645524b6c4752b0107761b7851303b922662bd92fd113125a626081f892cb0e1c14981f892c31df4a92495d846a44324aac37705620bda279c4f3099d25361bc90a690db16f4436494786e644ea49cc0c7279d0abe32282ae925f0eec4874927843a1dca48bc6a5063d203e181880f055920463f88020901f203c3f98020855f04141a582af10224402484d085106e4d3a463cfc7118d15860dd8362899b1ebc84292d48747139434743a1a13e141a1cfc44309210d9e158831f063a1d841b341fda1d20202015c7812a6a18449a3402789e24af2010c5a129790066013801912da13344b88021073e0e8427384e5270a25e42b08e2d12a9009e0fe897d003225b49a08969099a24e44b88613122e03441c880210746139427384dd12f215844aa8927270a2594abb877d0b7a01ec118815d1a76388200cc1fd12fa4d044b484cd015625c449c89170056008401380191afe144c63c80c7125d133691e81fd12fa18244ae43a5846a03c20fec909099a0e944b681fd125e1444ab94909874a25b448b848112e1133626685ef074a25b43bd8939247a02ac4848916899b13344b8490981a214f611a92470a7913361d2896d03fa24bcaaf89690a2224e43098917082f08d42409168874b07f44978939073e0e8c1d2895d09ce487c49389710ef2105c2f780c7087211b448b928311b61f048d88954882f07f4497895d018e48f21d2c4e7124e08c448b41fd83fa08b448b41fd92720e4426689792aee1ddcab2895d121241fc4b683a5117e07f40d68946874b149c29589691b0e25820fed07f12da561c115892703fa138c4b241fdab0e07f48c084cd12f21ddc484893907225594abb83a50746253420b89690a4e22bc440940f12a9561eab283a50746253420b8969035e13344bc87772aee24e41c889090a4e22fc83f896d128f487c3f2894712ca05742738926928f0e841d28ae909c6251c0ad8926a303))))) (q (q (q (ReplayFast.packedGroup 6 0x252cac890ef24e20c244a240298496091c19e9134804b0f64706401f92de167416683a3049613dc00f87810ef225ac4a2897b054a0e1c496916d024e3a0a00fc4f7074624d414886130ade16742b9891507f60484014801f004a005c4a28c79054a0d241d181b5070e1e0cac8892d279a08b44b386f3041106d6152897b0dd648944b186650412069c0da896708122e3a104c93501a20e8c1b6839106a620ac417882d1062206c40388e9061a08243a8830e861b0c3445f4665846a08c4acf44f7874613dc1be894a89ef25ec4a5859d275e50444a284f712ce06bc49644f7926a50449d7856f122a03441d1836d12ce24b4293822d0a2a1f9c27b456f8ade25d232fc7af253916762b794bd12e915ce2b7824b048e0c9c2b9891712e915ce2b98329128915ce491856f09d225d22b7c56f064e0cac197911e8adf24541fd83a30ae609b4137828f0b3a15ba30cc791228a0c0430c456f92de24d4309877d0ade39f471a86c701d6545a2cec57304de1acc1fd824b0cc6167432f94188b3b0b341d18029002e06740a9838712f515ce2ce85730746092c148828f1dda3c4c72382d91d0a1994464883f220a12fc7824665a5ba3c3a2cec3fb1e2915ce1248ed687fb031c8bf43fb859a0e8c2b9856307fa1a3c1c383fa81730cac05c43fb859a158c2b983fd0d1e0fec49a897512a225bc48a892d0c261674a0794cf12d5197e4ba856f92a216f44b744fd8b7a54da1fec67f07fa52f44b584fd123e263c4a489830ef647f4274892a89fb0ff44b58781297a25444a2891523fa13de274892289eb00a400f8025002e31e224cc0d122210ff600f8247002e1b6c27586d9010e09d21fdc3fd09ca0fea1fec46d059a04841d18573003e158c012856f0ad61a3c1fe83fb87f6260c4c6847d123d0ff639691eb09ba12cc25e820d04220f64285846522e2107a1fdc3fb123a11ec48c43fb88fe12044c04279845a1f8a090c3fb04f204844c5898287f7247c13cc12104f2246c238891884f311fc23c897e824325bc32f8915211e25bc090891512be197c11a89350c2645cc6b9866526d224d438783fb07fa0e6c068823f04f243d48888d7f1aca226c01880530af2166444485fd216223043768093093213f213cc9350e1e08d428984f509ee09e48f390631142502a13cc39b046a24d406887810a4a184c1d1836d072231fca0591550af2226c018805321ba209c4568d8304f20a82387c3fd046a03443c0861321f243fc40490dd11461f04468906f01e64a0c31880310af24c5a332c91512de04844af91730cbe24d43c086130cca202446d90f9250618c42bc8699a57a421483b4121922a25bc32f89350c2608d49b4895f126a034434c85172222184c8dc889b21ba0a840288827046a1e0445185f30a4a0e8c1b6839117760e64a2e88b1024206b413c4699926a184c068878112be2d248bd893501a2184c11a8b4910120a8487c85f10be61e04292869910d21f0c07980f100a2244c84b4699926a03443098b4910120a8487c85f10be61e042928391047e45cc6b9839b012a01648f083e7212e479c6bf87bb0a221c3c45691c10d361a6442551e1846a1e048aa5097905e0e8c1b68935072208fc0188d83253a1bac3d788b1012609e25a4c5f1046a228c3e0886724d203cc078803122e6023c84b4665914654d232fc96b09ce24d448a80d112de184c4a889232b4a13944ba46198b8a4a4c040459d926a034430984e70cfe248cad28974824f049492b4121846a149449a80d107460db41c8891312be252c30c93af2b120ddc4b3897b127a06bc28991b90ef651748f094a1244e226c97f95110ba222b4332865f27860ff409381210b3a2d22877c9350722092c1238d85297a258c4ba869521de36aa5f6c06b17d956e68f981f2ab6f478c0f952c7a58e107c2f3873aab6b08dc89481f0a1cb014c87255b39e4e0b6477755b181be00b2ad7c3832a154bfe0d7822f09fd4446240823522210006000800b025d0f1697f83c4ab5b03fc25055ab8ad616a42d3806f005956a65668af115ea2bac5d88af69517298c53c8a8b17622a32ad3c7690eb61b8aad2c23100f6237646e94ccaa5f0e1c0fc484b90960082594c5ab2a5d006600c8b28a84b0064a1254ad803252b2632c01918c91a0e00c868289070064241428d80320a325efc01917bd478e00c91e28d430064350519f8032467a33ec0190cf94d9e00c9366a43b006490e5475803251d2586c0191619363600c8d8c9c33006470c52618032498209ac0190269491600c9244a35700648d54169803205a28f9c01923e51fd600c87f4a1e3006487850d38032434a830c01920c1417e00c905e82e700640b9402d803200b22bac0190ae9568e2de9278aa6754cc72d48ff8e32152a3dac8ff0e321ed43dc88cd119619b42aa88f8ab434b7499b8666a787092c12393c2a23f092c123911f128940268048de0ab3b0a441d1559b8496091c19d8916ab330fa490855978bfe0e22acac24b048e0ce489a547fab2e10e2a19c0391ca94f4634382fa924f086c49351f1845e47c26b0c06d1ac135663be8d58a79b1be439a45718ae615c24f3c09d13cd2f8e0b88be293d310a44f44d8f8402363a685c2011a15337e1008cdea68b0e3c9e65139845e44e28f8c77b23e1406628a9432902709144094c598b6e51fa2b8c6a90ae1) (ReplayFast.packedGroup 6 0x10d40f9842f08521684138884b18863114614846f188d13260b084bf09160ef421784290b42212c64d8c9f0992328224bc21d02c212fc10a848b077a10d40f9842f08521684425810d030a34bc6988c691a6611be0eb8ab2877b09c40b084bf021a0ef424b846f18a5125e2d0810d02c212f425f8271077a1d9431d84970a5a122c29882150446069427686b309ee199c47387b7122623f464f937111ee108c6498c5b216e3282489c5a10c7614b40b08531042a088c25f810d04e2069427686b3188a4dc4ad08c3691fb043424581851a624dc447b84231a3631a485b8d328ecb35044af8cae892f0ef41388161097e12f4086892d08de1c646a08185195d11be65681851a790ef60b084bd0eba1d9439a85a1042a088c25f810d04e20694258848b0a5a08742978533083a07cc218842b08de0ef438c849713b63642237c1610916087425f82150a5a088c0868271034a14bc20e81f3085610c42d0853314a2296c52c8a4508de248a2d0c2150446058425f810d04e2069425884bd10961d943ae85310a6635b46528d37189606142d088fd0e6a294452a83bb148923f60b084bf096232940868d3704e2312c0c2821504460694245821d086a10bc0f98c7b1b16075c07589948b43058425f84b1194a043469b82711896061425e8da1042a088c0d2848b0a5a087429787090e3210746ce843503e513de0b084bd0eba1d942f78735097e212c08685310a5e14cc2788bf9179a30241dd8d2f1af2326c16f863b0a4621ec47e44c9843a058425f8215091610d40f984c915650ef60b0848b085610c425e852d0a5e14cc6c989131b1108268428873189d0586667816104d60ef432081611296205c2c1852d033614c427686b3127a32d4104866b0cce0b7467f8291199108262d08241102e160c1cc848b11be239c3f7883f09ee27d41d48cff18c20f742198ce082c30ef42608d05041224f429685310b06254412688171866058401a88e5215e210435987ad25be05f42764951996a160c1048641127a205c61983e1006a239493b90af106e0cb4408420992a230cc32082d305ba160c16683bd127a14b4299805307c200d4472930110821eb496f817d197e33241048c6101d6325a4a8c3bd129713046824641821a330a1dec93d021a122c4a584c526d6333c647803b0c8225446a08d250b0618f446c83bd02c631a41ee8d3d086634ca4a8cc8f1a0a4dac65f90a1106e203407e895092bf061462a49518c7a341c2c190a10b3a20f4196928492971b64111852d0a6208544a4d51f09d92516674930d191d24f64258cd4906b00ec8388834926b0ca459b4153807e054a496cc550e32314a48dc1d721c515ce9b98420821b098c08643bd875220f446688410f9e0b6431e888d0cda072c384891a82c30ef461983e1199d04362968531021a15cc36d81608ae730cc65a810d0a5a14c425e86db09da333c0be892d0ae633da496cccf196a30cc4258cd507c249da495c1d7141d248e2788d7a8207040c5e548bb8afa22ea48fc0ff123b00ec09890fb0755246e296852f2b0230742898511154924660758ab4922b0a4c21c491389e2276a434d547001a292a425c5310a66121240bc63b0c7a212c67444f78ba2174c66d9371197504361378cf7102e214c4348c8f09ee111c6828913021a333c1cb8289052632ec8908cfe821b18d431d810d19d1244e38e828f199121a66678d0502361314416936b108232fc3e7888d051e3422429c48b0a5a14cc2188868902f33dc10a821d10a6318406a81d7023607cc24587650eba14b42978533102e2a7454f8511154a1cd42178869977e338240bcd0509161d943ae852f04da30cc1f78ce1096210bc21188170e6a33fc38c8abe90a734146678c6101aa046c46c84c510974dac65f4831935e269c28889a8905b15f401d90aa8b3b428401d90708ae70fb493b44c98992323a2b7c04f0f1d122e425876510621d7439d852f0a66496c39c882d0a5a214c2b7859d098212cc2458ca11a9235ec2b98d8a90a7212c3b288310eba1cec10a821d1905212e297870f105920c6416852f0fce20b429783870e1d20b62968b7a902f336c2788ce88fcf523454447e196fe28bc1978af28f871c649be470f96f214445c046ed8cca2fc45f38515155519963328ab10a222aa2332c5130a2e2faa090c121163119063208d048b3b11d4556851317d115ce0ec8da28adf14b4297853317b62f742898aa689ef15ec68244f5872614b43c286fb1651133606381f887f71dec7fe430f985a282a186c6850cea15d2185c5d7099a352a11fc0dd01be4912104c10b240906d616f81850381058e2c187190f2e0ec2093c2cb058e0bac8c2412196262c5200fc121024e007c49e412787460e0c4bd4121922a25bc1d1801f127a0ddc4a583a30242007c49e83770702110c0938779126a03441d1836d0722092c11f8247122624b4ac88967045a149c28a81b50fc2214c10581df128e460c8af80f9015a02bc104885f102e003c02b8163055a3af2104cd972656416a0dac6eb0ef224d43098391101220bc45888e924e21a441858945066e516a093c12709ea0e8c090840905220a3c21e412789ea11b40908489122a19944b78779024e228c29f896a824f25ac49a80d10c26202415090f9105e1de400f893d0a4a24d4068839107460e041bb892d28ba)) (q (ReplayFast.packedGroup 6 0x39b473883e71b65362657d8935926a28da6bdc5dd0dfe15d2691cd230d5615d26bcc51714d9358e6b189b697d72fac5d0479d8d2e0cac3ce4ce9a83250d41f49420994332845d44b37966e33a45d04d6d8d7e14b26b1c9a113c6266488a89e09ab72db403d8a369a9308cc4cb4d418e0615d269ece3f1b5a0fb471d4d37865a2cba699cd331d5a37241f08eae9a6734cc1f683df1b8534ce6e083e71d4d34c635686a90ae934be241828d0a19289e34b8a269a5b179c2994d25a2a64f2268dc77d0efe2f3a68ccf051e2234261ef8f069a0f50d49ac83ed28313416011817a99ff166429646d38da61b7c2994cf78caa1c1a627cc4f19ee380c1ee8e0099ef0f941f58fd499e32cb41958b7098b739a462d8e6499d30cb451b4ce19be63e7c1f08fa0832f01ac0cb47e78fce2dea65dccbb1ccd30e66658c3907da354266dc2392a6213b266ad13f0261333e0b9925c999338cc7ff8e1307be386a661cde919863e3c6f54cc387be0f846f74cbf89a60f5265ad4c929f532b66568e09196a3812656ccad1fca0f947f64cad996a32b265dcfeb1fce3a8c52d8fe8996b0f8c1f78e02995f1a843714c61a68e31847ea4cad87ce3f8a652d41d1cc1328e2da90d299432cf41968a3c983b30747344c9f849a22d43b2831b123a15d264dc7830e6d325e26f87c89927378c7ac83ef1ed5323e10c8c7b842207d263cc7610eae1b8a63ad40518ea37541f78f3298eb0fa41f58de097772eec7474c698b363dd2630cfe507da380a62dc3ed1b61315633d82fe98a7163421792ae989f3f8c70283e11fb1185e350861698970ae417c4c478866123a013ced91e423c6c7778f1f004e41e49c74c458066308a621c4d707a9035e2be80d698833c8c1f68dd2986f10c484a4c3380a2166c6204c2d88fa2bea614c193033e089a610c2df1e4d307635f8e6a9813395c35f8e5a97ff478c1134bf980ba506a5bcce590af2395a54ecee71e9a395c7af8a9d1ec905c69b682c502e22de25f8d0d30e692fb61c982b710a600b25f5c32b166d2fa6052822697bb0a342854bdb850217b25e9c4830a0d2eee16f8f5a971f4a9451c4b799f8e0c8c2d285ca96931c7c38e903496531d9c2864b1da53a1b546cb4b1b859a0b1a589d27525b52c362728bbe95f30d641ae8296957f1d9416349a7934e2afc2389446957f269c58e847b16352ace2828aab8bce1082554cf591eaa1c7c78e4aa7954e2aa45ff847314012aa623e9498954f278c5e1847717a52a7601b934894b703fc0eb803704121f140984a598c76148a52ac03726f922ae488863321d521a62bf85d1073613c431d88ab0ab2216443c886894a314cc39a8393071129267aa81d71ca129167238f0f03ae3a12507c4110a11269e5858b0508ea2c224cac5170a222a720e1c1c3131f06fc01644d98aa619742e0419789b247ba09ac043031e065c42981350192078c320498d82e204624c5c2112341260e06e8490930356cc7434135803e214c0218135019125fe29980d51c2101a60348065044d25ee10c90e120a618742344919806a24624bac03703ae42724b7c58322a125ae16c8d06911b223487d934092cf4b2c19f90a292c705cc0a689fe92bf028c1134951866e2c324a5c22723c6248a06ac0d517d9251606a8b28927b0354adc492d81aa561a495c0d52a81248e06a93aa923b0354a1545fb81aa17ea489c0d5267523f606a8ca291ef035490148e181aa54b2429c0d528d1193e06a864e90970354a9e481781aa51da3b9c0d52a891dae06a92d68ecb03548e3475d81aa4952088c0d502211b3606a91f28c83035487345b181aa16c230bc0d521e1168606a86cc820f0354083453381aa1dca113c0d5044d14c606a864f274914be06a81e327550f5e06a8bed07ad14b62bd88e10cd513de01b8e84899300cc07594e681f703ec0e6813081ab035467844978aaa100a245c1af2a2111be2c1848a888f18ec30a422381fa247210ec617212508569e0802082c31c6c483410d8022486206ac10d08de03540be8222821b03540be821d01aa323c3208185097a04341968c331492333c0b08cf7105a20e496c8cd482672be457d85111601043625e864102c233dc09980d5191e0614667882d106e1fc40108cd5149230ca06ac21502c233dc0868cc3199e12f46828853102e318406a81d72ae20b7c6ad88e6842b08540b08cf70afa111c01d8c332722292466a83df0752450c24b444782c233dc2be8215215620f44668c33149233541ef8497026613042234497821a330c0b08cf70eba14b43b5852f0dc6341435f881717962f44288905089170b648a04447821a330c10a8c3302c233dc2be90ab10721e4442087cf106e1fc422385c50d7e29246828cd5096600841958944842b058410a8c8f19ee043425f84971a5a0fb498c803524ee21042458c20892f058410a8c8f097e33dc22384970d7e2154667449782c2085464784bf098233dc6b183ed263200d493b88411a32122e3d692de88df0584086875d0ed6130437142238a5a14c42764215823608541118071021a069410e810d02c204cc1dec24d04e908760b0810d0eba14b4298876b0dc613b20b0c10d0916088c2968215043a14bc2998161097e09c40d285a1077a10d4214842f03e613242378497177e35ec63a84f1125511be264821d02c212fc10a848b077a) (q (ReplayFast.packedGroup 6 0xf62886c07b046a44349e44c698b3231a27e9c42723353f369fc8fd30e3a3f320bbc177293539ce73992eea937037ca4d54c1a982267aa4bd2d915e13ece53c8a0b065a2a527d7d49716e137d67d98faf1be9536601c94c98ba62842852d0a5075d416e10f905aa97b2bec51b832f174152e61ce80ff17895076170941ca94304ec0f180d50059526625a84b305fe07eaa48c515181d523601a8dd0a8fb53b41b282b706d200b410b821900dd4b8e971944ca8ef19dc3448574a8d3030405d9154a8bb214c064545b9de20b4c79b544b9bca0b4c6e75447850252c2141c283019150ae1408574a5df0be497782fea2671dfc8998daa8507027414185eca83b1c6c9be430f861e28f2a08cf8b2821506e8a982c6a82f14cc3b58620a82b34c41915411a7de0f4c92e85af0645065e18f81970639503e29989450d615036698831e906b03f441a5405a2a60b2a337c1c901a919a6337854d0cd11f1e3e3812c9c67054471953e38a2a27ea9e8c61326d14f2e8a982c8a787363423149ad958626b42408ac4a78339640ea8e96a23b44745c053af952a2d6c1b98ba8a5b32dcc1ba8a86951b49d496c4a15942a2a546588a8ca6d74dac1ec53ab96e62db42888b6a9bdf37bc14389ec96af2d5c1b88ba2a74b0b8c14b5395923a351a4e1d48f28e612044e15391aa72359c651538fa92200b2533c6130c22299a9b8d37115e54e1e18a8359044d4dee3148f32a6e73b6c1578f2a9303554c4c0537197020dd45444eab8c523c72737cf6d0e323d9271dceab1cde076471d4eab83b6075475542239c923bbc7438f1704463c829b5c7ff12894d26397872b1b4107b63c4891c83cf07b40f382269c071da470151498ab645229a3c2c928a623da8a9c10f22a54cee38f8f68a66f10dc23494e2a5bf076496f53178eda1d7c371530da7c63baa111c1d704454c267468f5105b23bd269ac7b91a694c1e3198910a5ff521c3268fe38226043c7f182c4a3c347849e552df8e3e147a96cd28b07114066a5a9018a5af1e0c3714d2da8a6212a2f1c5e31a594b3e967841ea5a735545a252a58d06569a16bc2d71ded406609290189107156c44152938f0632ba6b4c4511ad24e52942c7830e7136861ca8da09ceb3fac73a81d51d654a0e1ae9269a60e0b2a7ffc0391ffd498e93192da8cb31da43b186591b19498e4f6936e895312a45e9490d811a2432930c9c313e5495e10981f0a4ab363423452258b1a10a4957521d9a624552445c56d111548667788e8905aa3c5a55ec535157948560cd8e1a89b315ec26c491987d62462902c51325fd2f7e1d18bdea40711fca944ccfa8aa333a446c03b111903ee01b80fa824f193409351f38efa568a8f8c039270d4506357921ca1cf1bfc8a04a0f8caa439a27dc64d09f507160e28a0ea2e711e48b950518caa41428f7c01f005916c612685b0a3cf14a490a4bc580662f1255ac035156947863be92628f470e3c3d140938486024a330c77d0cc1471ea259260900718f440151c1a30a43aa19cc339232d28fe5dd8f0a8fc72c0c5db8bb5153228fc5d7822b0fc545b68b68ba2a35f0b5c77d51a195b24dec570519f8642512c8304e719ce2091c18e519d945a049454350fb945e2bcc5b290fb151117de99b85f6a2f751f454a516d95f60dd45484db59b6a2e8a8afc31d0646092c6985155a896467a597caf316fe0cac59744a78b4a169c276817309b6129cad551538226089a8a0c2b906c944fe5bf866317012d7e5488afb06de2d5a59fcb03176a2d7c5db8203167d448615b8362a23f0d0c1c451119be60bf2576d56515d92d76a5c8b5c96c708cc51744ab97b22a8c2558b62a1ff028c14250fb824a34ca803ce25200e0fb481550f19c4a06147594d239a4614ca877c37323e1439e1ad82c4a1c313b425a8ae8a13b0d6c17188f6828b1d8c39d4137828a04dc0164e0585ea0bac7028beea12f0f9479450938b0253e42fc45b1916a16c2847c9ff029a416a838c9451b612f362bd8c32954b0f9c6ed4995ab0226545528513179941be14685089653086c594505b842e02a4830505186c2044c1655035872a4184016822702260c92682cd05044d3ffe01d8e369ffb1aac2da4fe58b1a4aba7f1c393044d37e66fc8fe307de0fac7d94fe39bea0fa46fe4fd985d60f1a7eac3ef1bad3f0e1f183e51bc13f0621e83b6836b00cc0da4f8f88564aaa7bac84121413d062228487a65655b42434c4381aa310c1134ebd9f160f4c92e926a9d5b0f4c1ea855b25a53a9e25f82fe942b0c3c50a4ea389a612ba74fc06f23c539f69848a2c9ce7195417c4d37945e2dfca068b76968f28bc69b8b469ce334c41904e6d9a6246726b1cd6313b939ae69883248d931df43644e658b0653647b74e618b0e1cb44704abd889e145c2888abc9c7f1bfc3818c649c6704f4016436b8dfe0daa701c7611c05155e7e18f971f823f247e28557102a4e3a70dc10d25d9384e614939c9c233a7c7e18e611f82296c7e24a8f8a2e2a3a702c31927a1380e2f68d309be74acc2624def8e0a46ba6f5c959282a505c7a04de99096490a682c01b1a091f8e09287e29b8710342334db595f6198c5d04db396e62bc43318b708ccb199460b4db181aa0f626d6c02301c1368669885329b3b3c5477682d91d09362e6c58db507da39ca6c9c16b00dd364619c919c9b17) (ReplayFast.packedGroup 6 0x2d5c951950112e247545914aed843a0cfc1a1826f0d6634dc136828b05224ea42498aed292e49fc80684cc95db0e8c542cf21150a164ca12944f27552a167918f1710aa374a298c53116ba2a124e1cb6f27a22b4a323c10d0ace0f643a1453195da2a1210ecd3704da0a441458293043a09bc29894bb04c60d0463a946d0bde321c5b695010c8e19248c289950a762b4c5b78953129e1efc4e2464996da51cc4e193fa8c8f2a1c72881db0a7114c6148853104de191c1a38653043a34dc136829318ea525c78e8bbf08721024ae546478a62181c69b8263067a191c1e38d8509d9191e69b833d04c60c04298821d04da0a4414582930bde13b463a83a30c8e07e40a6813b2b922efc0bb924d0059191ea4b8d631c923c740758de716d914e65698b6f0a722db2298c26f2ba608762988491043a0a4c1488493297610943038d3704da0e8c14585ef04c609bc1a08647284a36347fe84ec8c8f0b34193867b21ce513c888811b05ca12d43238e29083a570ca47950123aa55c2323ca8716da3e345b94531866e0872146c4ed096a0f3426d421d9a6e1e2424986030c0e0a441d18491043a0d1c698826304de0a3430f85b5079613b2146c3a3284a0a3427644fd821a0f62146c3951b0a510c22b8764843b124469b8789092611b4136829105160a4c2f78653043a09bc8a4861f09fa0a348b694c1046a067427081a116be13141c991852b8d0a3630f83a318c230e40ca819d09c206841e7845900921314113828d0a6113f6a4b8db31e4d087614884930ca60a2c1d1833d092234dc3c4826d04de5094a2795cb043a196c3248647220657648b69485275e13f4a6055d998c230e4aea46538286133210ed5cb033a13140fd865313020d9457f821d0b7a04cc7b255cba92e265479045398c2614e2ae4cf552b92072c7288ee11e5a0234ae555c99e3a51b4ae4916d230a2af454793690c262b8aaebc4b51156012482d832494cf2a4c533936898374f4c3bd8781183556c606e95b09d3f3a7c0a681f8abab24746dd85329a6f34dc272826f0c12124cae9c26d2b9957465798a8906de2d4aae0c1432a5d268eae089a2ab9f1824a6a55c9ab923c7269bc26f1a6e09b430495cd98ea2d92ae5cc3b075220dc42087f10f7246fc72b8daf228a3902ae4d46d16bd571615f9136a9f30b949b242d7ab0e344c16b50e988d203746394d378c0218243028291074634dc34586770926139c1a393491b1a123a69dc75b21d134de304826d052209bca4e8d3b0a86150426e87390ec61d9c37d86f92b8a123cae384c529f234ec149829104da09bca4e85430a82137439c87630ece182427395c5068e1bec7ee8c0b0bde097c23682630b6a0ee4ae1948516fe16f431688d5110234daae3c53108b21d0aae2c2911a76150439c86f90ec63f7460584dd09ce5274137860904da0a2c14982cd29764d9425a82e504c60cdc2da848f08a2268c71495c12b87310478b55c196fe2df40ed85bd1cad56fe8a988fc84bf0e8c0fc9055209e0534935825f1295522ea45883696bf52145af93690c262b34568836f14c552763048b64a6cb4d9417e4d3b8c12124a605c7591a752d3e0ea8e9496972d2c5a7869f1815485e2448d2c9ffb0f2c7fe50ef8b6252b282cd4971e4d379e2408de6a01b3e242b05005936e120458442d785ae3c727cec77d1961321e6e98e071d823c8c6438f169f1b43bc5a842afa01a40147ce82af1f19402e0758c2ea00715046dd92169fbb0e8c3028f9ba1a61ce27c4d22920b239ee32a925297870e8c3028bc29c5337c46f6cded1eca0fb47c44e1f8c262b52651c22706c24f2a5ebd06106492f0e39c876319452abe0ea8e7a955b0d941b18757293929f65d485bd174d2836a3985bd275d278e4f18bd708f22f0a4d1ca99155e283455689a31a4229f269ec1d903b634f2703ce4901d63c726f8ce071fba0fb47f94ded9c5237c47038ded055e387a7c4cf9b1f12402c1579002a2d3427c9454b5796ae2bea591c15b137d2c860de850895df10948b4494383f2446468949418f0234a210ecb2114e6250c5918aef1282087237ec3910df956f674a82e11ed956ee16294531255484661d9210ab7319dc3958945295956ce72792bd1c85562617e84c52382444271dce3b1ffe0eac42087b92b123a3471b8d4b1d25568e01c8e5085af0b5c7ad51afa35e3da2acfc7610ed21db46914fe39fc60b1aac8cf211d0e075c724558983aa076472a55879e3a3d6c1708e8eab03029c1af8284aa23050c8925183959a2b841978a16a14b42942fc5021859e32f2800c1432a2256d270ece1d204240041f39014a2ef086411290709c13460c5cb466fa6d6006c00e866e9bcf38246f391771c0155c64ea8517133d55b6260873caa8b2fac57d552daa8a54b2ab2c1d71b0536fe01d80351b7d0f5e06a822707ae0374016552d870254b2aa9d05f00dd55160a09510aa8334c48cb553d843256aaa96c1412b6954a611f898aa17b42f42a55517a2da11f4a605511818202eca7dd05f224933c66788af092bf027c4af5097a9f6425c6ea54fb87ba0fac6eb54f9821623daa76c6bf0af606d2923c32d164948f61ec8db1003607226facdf5247a491aa73c09d086d3a7e82a81f7209e3a7aa71d37119c130b661689b4a93700740709152a7f32bc451683291659466e23393c301be)))) (q (q (ReplayFast.packedGroup 6 0x371c1f78ea4855f26a44d641ed86863f5c148802711fa27a47cc8293096232ec13782fd0f1207b43328337055d199630182cd003e0aec07a82b7284a1c1c6d8861f0b62119c2318ffd0a7308448bb42af804e0a441458f991fae23f40f683b513d20a4c2588cbb003e16342f78327055e0d04a3689c121ce461473b8f5514fe107454a8a67135107b63c484b104de0bf42c685ef064e182c441888b255e0edcabf8f9b002a0b2c1c981ed0d221ac426a85392476199436489948a733894815853907ce405a47ecfd7004e09bc2588291004e1c247cc8293059a39aa324c78911fa4ebc3249473291e1834a044fdb837202a27ebc4bf004d3e6e1ca83171239195e23384650c3e0f6208bc657022e39da585cc2d200a2c2a7ccc42f092532eeac38cba9f1b2fe40434f89991e03227c2d517292d26ee4dd952b202539dead88d8d08cd26ee4dd84711379143e239850e9b632bb49d794731b6216f48138eb5205639dc52d902280cb118c2328065201d3dcea0c942107de4d620f6c1ed0c1539ae7358f5b0af63d5a735ce6b1d53394401b8e8e9cd73c747288e8f1ea653947ad4e3d8f0a3e6a53fcc5b2abd26a653f89a89c7708fc2344e358b7a51ca716c787231d38a657191c9171538760f581e50c8138562a08788987730ec79b857b1e65380667681d7191522ee2cd88ba9be30c5c1ad85329bdb56c42344de988f62af2560c99f08fe2a4a53fcac11a4229fa6f3c3930585371627684892359370e01695b11b8536ee2d592be93ef1cbcadc49c1a75e51cc187948f0b7a47824d9c9b3138227c45d889f69b6311fc238926092e325c41f483eb1c69367e26284dd11552f0e30086051a624d245e14d8b9d523ad41f68dc49ac71f3c0964d3d89ba488269bc2110a8d321e0f494a098f7413c82a806e80cf019c0704c5b83b2076c71e4c398e561cbc470497b88d225ec63d4bf3aaa600b23e3c7c701012d76a488c1896af08cca284a85847248c253ec2e513d9285611c81f7223243fa4e1c035007636f2157c34129762db45b7946d055e270a4a5c2cd24fd24369e88afc8cf302ec315c0c1005913f6395872f0cf243ba157c481138908766aa8e6b068d009e1498291043a13f4145826d1a6e09bc013890d2b860cdc63a94bb059a139c26e84e50bde0c9c236842509120abc26082e70e860ee41e983d50ace00743159185095e37b469e8a8a855f0b34ac484b505ca37b41578e5703b62a2a157ca7d0e3a0abc1f68de48c574ebca39830f0b7a1df4542862b19622cca486c2930522087427e94bb059a139c272828b04da34dc13780270746220c4458263066e243450a84b305ce21bc4a54a1585260a44145826d1a6e0874137802709fa098c19b890d09ba1394a5d82cd09ce0c9cac484b505ca252c2ef8b5d275e51cc5ab85bd0efa38341dc8a151cae076c7b24b578bbe2d7424784511b162d5c70e4b5da30a178420f4b57a8e638b44d1c1db0e3a2a5a4a5c9a31bd9243644584dd09ca220c35894dd18c230e42a08543091e36c448e95d508a22d14828890d096a562227ec4fd043a08e4149829103ee06e40fc904f09ce0e8c82a84e5068e0e540a6894b096a1d74145826d1a6e09bc013832704c651d45ab86070c0634c4192900318e92d5e827905504721d748f685ef111631cc4a183250d221d642a3846d121a2d5c57f86c915f92d5e5be86c9296e2fca364c5bd0c5a4e84364490d98b637c4620890d1c0113f610e84e509ce0d1c145826d1a6e09bc013829107460a4c13184fd0c0e180c6988b570a622d745afd10324852d7627384dd0e8631d421284892bae2d741ea4b57872a139c26e84e5074653746308541084a12246dd95d707aa37a45ae44fd89ca13f457f937118823f7c2de8b1689fb139444592431106139c26e8b570a621d0c8c284fd07b243ac5aec10d09892d5e1ca94dd18c215042a1848f27aa116427e8ca3062e57625aac315062e328c493822689fb341c6c284fc804f009c10e8d3705220a4c5aa94bb04722d5a5aacb55043a13740138d3705160a44576949716ba0b9c5564b5da30a53e45564b55843a009c69b82910526150c5aa94bb16af413c82a875d24fd2d560138d3705220a2c1498aed292e2d5426082e70e7e2d142128e3b150d2d561488027043a34dca4b828b15da46145b784e709ba13949b282e506ca0d8c37281a7066e2dc43be8ad3138a2cb45b48a2d07220344309823123cd2bb65b98aed16a12c8e1c9853095db0dcc5434a858c222d52013c26f05260a441368263004e321a323c4e7044713941a3402784de0a44662821d1a6e0a4c2728541004e13043239243059a0b9c1114647a42e222a013c29104da087427384dd09ca0a2c14982630c8e0c041a39589096a0b945b28425004d24360188f731f0a3e647eb8fdb00a22432323ce491e463b0478b8dd3228a367c908421d84da09bc3238c75043925c670a83ef2029087610e833f068634dc1458291052625c4a4b927f0ac23e240fc4971843a09b413786470d6634dc14883a31e3a2efc54294d48c8f08741a2833f068609bc69b826d05160a44193846d15da124cae186db09be25c40fd84c51f12191c9d6497192e2046c26684c50a6246141b283630dfe06fc257497192e22beca8089b523aa28724b8d1af12e246142b0916d29821074a8091d492e3) (ReplayFast.packedGroup 6 0x47b625f843ea3cf0e8c5e151e19c060c923a7c74f27b546ee2c483b6980f301c1db51af886a1cd28c4cbc7004d43462d590d082f701ac0bd4c338c5230ca8bbc1d71d2d20ce1198a1c87e316f4a66883307e13ab626e8eaca2073d941f38f3e968309044344a41848621a2512d103087d059e5a08a4102ce2892888c59b04ad440e9e68aab0e6943fe37d87850e6d43f654e8e94a1df25141ec50ed9af22bc284fc56727d649aa84ec2cd0711141623580a50a0a249a64dc6fb1935423e842808f2a8d2c662e98b18a0eb1cac397940ea0d352247b74e659cca43b281ac24700da00b2814d441276e36327f0c6291fc11416282841e9a6734cc16d8c60a04b0e8c8699284a04726b426d4abfa2a62afa801d457206935e6a498a868e7f1cfc8014b198afe4cca58acb191af22c5255fd41b28a62afa810c2df21f9407607f859c8f2f462479145038b061e5a08ac1150a0515ce10d821922a613ea281c0a50a0615ca80bc14313fe3f2a6c8ce031b21405627091aca02749d4acb4fcb897e06927ddc7c904e937ee7e58dfb07ce3eea806d0051ed615fc7b650058af615e47b75003a1ce15d23dac57f0f693ff60eb85209fbf089c8a980a29fb7520454a4dad9b5a08c44e74de7843e0464ad84dad9a0a28da5cec77b0a7d2a3e5478b9c944f1a545134d498afa0ea25cbc6e9172d341611a8d48957f379c55f476f859236b43b74bf58a4a14a42958bf4982b3f6caa0498fa09e30524c0c98115f51786959825b287d0d8e1b185e1131d027e14290ff013e34127edcc9f1cd93f5e21285089f373c3c79082dd1ed13e667358db1208e0e4c3b24f9181424952757c0271d4b12f402d4e9d8cee1cac39790ee96bf2d7c2984e79811a023c7c84b3196622e22297c21b0a5d39d684b916a9cd747e44e044fd848e13f2730d0211981028e05192829c471d5c71140bd817a493a72ec61f1ff917ae2f59580983714d460d4e058e06511a559c425267d10160528ab2800f00c401a8e4b00e2410c72884c31cb612e4729863b000a00bc83483b70846393c72a84f1094221e400180072a923964434855110b61012253c56b094d0cee19d8e0486130e341844cdb846e336a0b8c64d02e11b1619686c491bb087c84743c588fe2372124c3990789006612480189c7b1cc47304bed84962fb264fc24b193d14be106852e9c7311fcad24e25813a4b1a711c763213937a62b8825b284934c64668668944334c45104db7938217648234db193824eb48234d7ba0b65052697cd7b24a532ee5c181db03b238e25aecb5d152932b659b94a309022e3a62dc0c72975307660e8e5c9843478c0fb46bb80261aea60acfdb1787053409d802c96bb2d7428b8513182929fe53f8e7497073a747d381d71cb92b0608593ad1cf60b0a533c0c50091293603883bc9443416c9b3490d959a243457d49c1938227ec6108e8693f70b7416d8e9893833c0c4decf1505c23a124d6c7592b3d26a614984bf2a5d26960dc81f6930308d44da48fd9e163d6c16e8f1c910f08d4a1c4847968e3c2a287c16d083b34c49b3430b84ce4fba08bc25b0645016e013829100b607b402d82910526009c2c690c103f1016e08b84e5022e139c7eb826f00b6180c013842f08520a2c1488293003e163413683b509620c2c1a382631a62416c192841d0c12007c29894c1292e0afc15e8e770a1e1b2623f86b188e62e1a287d5871eaa316c534430b804e163414982910516016c214842f1fae12c41da826d04de0c2c20eccbb083a1ac4560441dab222a1a185c2fd0c12007c18582bb0d921f6c20e8dc70a1e27443f1c47113911f6e5b789c508f22d9a185d0430c123d5462d8a970e3a40948148e7906163e4a364d0e7056e39da358cdc707de497a287c47f08e601ec526441d8a1e269423889d085772bb4a39847f2551016e08b828b05220a4c013858d21824abc1db801104de137425884e509ce1f6c4f494b30c16220c44585dd2afe0f6402d8347057611b49b88cad0fc50aee1ca85ef064e4dc465d8e151f3624744c0869115fe2c0c3648b1680b71ac419b82fd05460c9c20e91bb034e016ca698dc72b222d941f783e51d5e076480e405b891e2d9442382bb00f636dc02d8e22908f267c4e889b314fe16f481547db822e009c2c684e709ca137413783b7002a4304148801f0bde0c9c3c287391c7a34ec3b386f50df6211c1a388f704c649ac4c08b03178605541078aff077247ac2368af70d2a13443648887137a28843ed923e908f0a440138337083920768bd8afe8e0f54241a346b188d60cdc10c94470839192623184650eb634da20ec015008e41d215dc2bb045a282a15dca311466288c069881c83db12fc26641178526045c1488fd703f1045e0138f9905220a4c7eb811703da535458584290c1226047c28f2104da09bc15789951bd20aec22786630c9213a420e8b351b8e145403d89fa8ccb08943b884668c9352444d6444f9ff20fbc70542bb9bd22e0c22742afa8fe03d484f41ed822e3f5c0138f9905160a4414981ed13d212c4ac38cbb0a6246140998f5483db009c30482911f323f5cac38af3022f3f5c0138f9905160a44149801f0b1a17bc17e81ed29aa2efc2148609076a09b4131826f06820cdc1a1946d022e13b442381770796509469790e70576370c3b886491e4210744ca8de9055e)) (q (ReplayFast.packedGroup 6 0x10e45a243fda746270453440ed8ab6476c14780ed270a15ac922843703ea42ea076d385015601c42b5855b212a49141fe84bd0e7a4e8c4e08aff16162d54a4b916d01da53028edd1db259b01047e051db887653545b28b7d16fe16f47ab5075a69241d2674c61f08c60f3ca298ce923b610da09bc13705fd476e674861f08c60f3ca298914826f04dc91a4ce98c3e119c1088ce923d6220a674c61f08c60f3c976861f08ce084496691db08c616cc2d383cf28ae156ca2985650ace087c2b5826d282a2bcc67482c709ce4bd28edc5670ab647ac3474ce9ab16411c674828719e2476aa2bc61f08c60f3c2739384a59b187c23185a7079e119c2b2826d0ab6087c2b5841d28a6139c5a392cd16c9514e02084e7010d478e5e391e2a8a31c6492751e38ad601048f1917f2379511e78883e31e0d405e11b9016a88700dc1d788410f9e074c006812aa873014401a858126320fb42cd883722c24c040fe88550fe2189c118942d22894b1e1f6857d258d506e0049300a82f03ac4eb469989e21a628e7d1cf21514fee840827ca7c703ac9d352cd9e0a3c441f48f0a979b03ac5e6514da29a3d9264fc219042207ca4b3d0a3193e4fba036c58b00da16cc1ec84d5259a091c36b891d0aea19344b353b782e6408a60bc76325163fea55ecabd182d4bce28b93e29f2f09149794f838c764eda2abcf830aae0d2c7cb53f182ea0c72849c3eb2125186641b884110721fc43d68618a7b7111c41b53b7806a058a903c75f0426151a7e6c4bf1f5b02ac04d4fab9f9a3eb47d387191f551bbe3778b01070e29a2377c38307022a5a155c6ef0556481a4f6c9ed03f214c29d0c575271f096caa04537807214da9c5c0fd265b076494fc03b265a04c261cc58b187142b6856808f253d2d567d18fed0d7e3fc23b2c76516a94e2678886291e154dbe9b689c0a3b74a9ca1a8f131e224c347ff85d323b50c66123915306324e3c9e54be985ee130c17c4319848e454c18c8be90059446e0e1911aa6cb2a3ca7f4681aba21a04517834117721a0451795d106da4e8a5dccbb917021a2cae8468182fa1a049acd1e516c91a065448b5306de2bcc5dc8b8106da1a049428bb917021bd437b8a8916a60dbc579868106da0e8c1a1925b98ca31e25dccbb9151143a6874925a833306640c8945c9a63428416f8d311079416e82d8e03064535866b087c8a6a7169c982c5872609167616f859ca67f0a448235333922e4fe297ed2f51bd94b5e35292d680ff03ac85b935700fd4b1e9808009156930ce0758c328a5f043402e80110a5e07a432052a38082498603192fca32710ac84a5067811a419c3d988c5253602dc1b98baca2eb02947094d239a4643ba62cc6eb06e6464a4b2c96522ea31640638b6498b303040638e9d135219c412f84931bf246f462c51759d3a19c47884e9d9d3a0dfc1c3873d0cfe259406387e092cb0e1c1bf89650e79412ea34905506453e1e8ba90f89d3b3e1c1bfc25f0c12124c149952f24c20a2c1bf8e9d04ca4e7412f860929aa26a401386010c0a0e1c1d1803f243a48a48258af2a4c30a4c1c394ba9d3b0a4c1c383a30ce218244d4802704ea097ca6a84930bde54bc74e88fd029e20ce419890ca4af34a457e49a9935212f4862492785120dfa338c3870ce2249c39e4c8381e20e946d649278cfe249c4b2c4c12a5d249e12f80bb0182161c2e5838704e2249c260956312ca07d2493c211046e129a338c3870746181430092570e5e1cac338931f28d623842d289270426320a338c67118c9495e92b80c1029a54ba92bc3870c1246ec01394cb070e097c30494d52376009c24988fd0c122bca4bdc97b219d479e10d925692cb08640db95aa84bf097c4b2952ea3cb271c56a8b7f16fa24bc5174965a3ca479c00f848912ca097c2a1878524c253141c39353018207d439d8e250432478c37b846b079e51da941c4d520e149864b290c4a3cf097c8f28387099a123a81ad475068d34ee39a92610dee1bd46324ca39ffe42aa4b2c25f12c9302e99e848926dd1fd6a7b90aa8a0b07bc39e425f84be0a4c1c3956c84bf0e1cab695c123ca0e1c30486010a8607dc827878504be1fd42608c0b1a763f7465180630a0a123a651c3a31d3e0f3c24747f583ee06e48f3425f829a18248f284bf070e150c0fb81b70372086c8279055029e4a0c1d18785184240d4260957b00c23f7437a8ca30fea097c6378df516c94a0e1c384bf004e55b2930cc790e69497ea088ae8a49f4a748e78baca49b4afc7dd5239ab6248e48aa4ae78c22184c57352398ed2546c235414b829601225aacb551fc5476e31483e9214938e60fd92752471111e1ce844687f71dec71c83faa2df2284103916e99ab18f407e8cd49c73081c8ed492f81a2184c71c486590ca24ba91fc0d3213611343dd50d58b3621a2865c6132196036c86a523b8bc6505a13ec5d304f9074e01c81d3237d48c6148844096c72d8c5bd5221a7de2d1a0a2c75b028941e69438fba8c2f419407745d58b0a185c98f44f98a660c5c49544078baa13e4ad69079080d470e16c938889af470c376417b89ae05ea53ec2ef14f92eae5d989d708f22eaa90bc71d27e11f1e01987c69bcf08646f35211871e2cb25abc77f16ad4786023954895372a6c06d8a64a38b416c8f04295921e0a548e251f98eb24e2a419c83315f5) (q (ReplayFast.packedGroup 6 0x7c61298cf3064e05841de834b0e2e026c0cd80ab064e084c10d839503e225ac17b8cf1133a16f44818afe933b0e4ca428cc492d7084c10d80ab03e20c9c1c9839512d64a846788e6b15fe33142de948492d7084c10d80ab03e20e4c17f8cc512d618245dc496b87264ebc71a8aec8e2f13a41a5c32704a605841c9821304361c5c1a5809b0156201417b81f112062bcc30485311989240e7308cc4900b130498b434b8e2e0c9c1de8ccb116a0e4c1ca910b05ee39f491a8b8f07be018c2de8d451a4e347c181834b16551c5e19383bd04a6332c1c983950e2e442c73e92f50596193415482fe8e2f0e4c1ca93170c9a4bd416543bd84a60ef445a471383ee4aa21a7c57d2b3105861298cf3069e094c45a824d04ea332c0b0834f013602ac1c9829725b64a646179319108233146458cd70f72023c5de434f998a332c129809b072602ac14b92db069e10fc389434f99f63314679803919ae174415489070e3e33b2154c3df262633420b0c09b04a60e4cac792db055233ec665803919e6335c6628d01185e0fb42e881608553563c67d826d04a633cc1ca83931cd6094c98b80ab0ebe1d9c39b82a905fe0d3c57f8d2b0d7e354a154c03f03360aa4662434f8726084c10d81f105fe14c2154c2a90e363402154cccb07264b6c01c82a9120e174466b42a999960f7c043806319a1094e154826f1982026c1298fad264e331445a82210726084c10d839503ee33b40ed8fb32a3e4bc465e830314f62a0453b899d14c22a0c1a590f9100a480a154c253198a3eb4109821b05521b640fb8d5716450aa613782531996026c01c86d9059a1acc68092f90b0618d48a390aa84f70e4c6ab85311a99094e1388fbd120634d465e8ccb1f5a317401c8c1f0b6e0e5c45a8c2f12d601440758287052232dc67d826f011a16042e98cc10b3e0c0c7ee8ced29b20aa4129827a855322d414d824107260e2c1ca8b25069e0aa4844878b0e2e41da7eec39515d53ef648182f51a02332c7d68c5d050e0a4465b8cfb0fbe33b269ac393072a0ba4914496b850e00e465b896b25ce160c69a496b807222d41c98c2f196e3404028808d25ce4e343d78cbd1f224cc2481c27104de332c45a8c8b185e4c0c6608051030a0a4467d858103fa16741f08d0126a63342417ccb7299233ea415d00b19b920a606384408e270db48f386808c3756c423245cf811a14da2cad15d0255153e2c1854e81b30fb406c4503830605fc85f40918afe18f4019850312de4744389870b106e024441c431187360254905429d88a2433a06cc03b0a050246446846f045620348e181ad12d618f407e824500760e5c06c83550ba61fbc0268fbd0b2a4d12026c04d01221e2a06cc697071e056c07e824500760e5c415882f1052206c476820b11660c44a0180d90b2a188c2e7829d0c3524060d6927d1206550c4808b8d009a082a7eac0eb13413f360568073001d39a67f9903f0e3640f2557caaf03b2075c7344aaf955e3fca7dec72111ea500a281c50326812f361f78bcc9d731c7475c4d8b8afa18f438e8fbc89af362ca6f8d8b07de135a336c17d0a6a13b22fbc57f0bee19b27dec66d22864c62536ce8f0066376a432c865282523962ae841e8543184c15046718526161413386710c1243048dd8015097a355c13794fd138223942e594490b4a3ef43c284e72af61bec47b831f221619945364fbda9aa124c6fbca7f14d1239625e87830b8e3722369c33f141e1b4a0e6c57521a6247439d404f811a160448c83970ba607440e68031120e37dc4728ab50ef220dc0719081266a184c31888db041603e40278b8c826b04d47de4253a0d6094a7ded235258a053c2974cbbab3632ea7cbc3a322353e461ce8f968a5f3f34297450fab2a143a6d6c217213d12a62b384a8826b3f3409a4d058f0a4f322b9c041237906fe0df9120841b08342b941139a0a36b2051c1130145388e3b38e22843b0f1c10e4e9f87463a7a750c3a328f9398e10c9336869b0dd480c4309869a0c226fecd8d2335336e0f48cda82e3161c0b84c878086321a16bc2cd05ad37de2c090a48953157c2544dc99fba1cf26e0d11d15e533a60e38705296132ee3528950994b0e3c3bb86970ea930861d1823718411b0e9c086c28833107c7c8841897b31df43bc8bd8990713748754b83845608b44cb4aa5a0122a947e18fd4954b2a9479d493d927a3ef41f28dfc927b0f8c1f78df6922b1d144ca466fa09215d412d82c68ccb32ec5c18e6303aa3a82310c9ad0d4213b22edc5db0c4114e611b95b689af37241f48dc0895f346c5b843fd846a4694641413996da12045b740ed8c3e118c07692a301da04e401383fd122a220a21dc29105fd0ff630f84630b5e169ca7443cb9eae15f4796413981da187c23183cf027213a49c2413981da13a430f8463079e119c06e826d0272169c07683cb0b5e199491a92f509ca53a42ad92af0aca15ac10882190b4e159c49e83fd18f212cc28484d729aa3d521fec2190a72143425786d7098904e62ad92cd087503b6674861f08ce037410882190196118c1e583cf0b4e199413680ed0ab615ac148828b05263294957804123c61824016808701ea1e2409c866f097a44844e08b0b14fe0ff2652c5a705260a442b2855b0ad6159c276819b03ee41d49d189c115fe2c2c7478b55194a07541fe5075a0ea) (ReplayFast.packedGroup 6 0x66600381989507001c70e4a81800e45d24afc00712bd29ee0038d2294ef001c94145d5800e175227cc00709f1298600390ee8ecb001c3b24a51800e4e1a4fbc007157d27960038df093b3001cadd499d800e3f7a04fc007013d25fe003945c92d7001c6434945800e27da496c0072b7d24ae003923c87af001c1eb4923800e4daa48ec0072729246e003940e9227001c9e54903800e454a47dc007268d079e00381e68bc7001c2f148f9800e34b247bc00720e123960038c4291c3001c71e48cb800e30a2034c00700d122d6003897e81ab001c06a4899800e251242ec00712592156003892a90a7001c491484b800e24722fdc0070bf520be00389129057001c47b4817800e238240ac00710a5193e003864e900b001c42547c3800e205a3b5c0070ed5044600381108d9b001c3664641800e19022d0c0070b41041e00381068a67001c2994227800e089a3c9c517045e46e486d81de8ee3014c0fe476d800e4d1c011949a8ecf08c48d8475f800e1b7491d474f830a3a1a389d4cf0b7a11ec3a7462b847244ac8eb862b03f11a1658a8ff48ce3001c11b8bfe8c8f11fc23889e48c872e3432f463f870252ea2e0c015057a467a2cec34306ee0ef225bc1d7288511d634394ca877b0e8c35283672aea517c12d86850cea35021cac0470bb10b3e16782db1d050e4e04181a4871729e4575837516790cd619793d68623001c022843128b909ee24485468437020c04281c284270e8c14480c506c5026e9b88fea804f1afc74c40078136009c25e84bf04260bfc1c584e725a20c44003838307020cd46808ced16ba1afc6794213804e12fc25e87670ee21d7c109821b0eda0ef4188839515fe0e2c273802725a212fc25e80070ece0e4c3af8213043607d439c827b0a622af458385bd1aa10e5601384bd01360e541c98e6b059a12fc3b387710ebe084c10d876d077b0a4414781f314a10e2e188809b004e12f425f838b1982026c1ca92ad22150e2e01384bf0622084c10d839503e60cd47d98e0118b90cd604d8cc08623026c003928f004d089604785d12415026e04d84bd004d08864e983431369026e1368221004e2f1c67d800719e622d42cd8d01048233b425892d119ca21a466b809d0135088662e8d01000e33cc2bd88b50b36088401382410ece1d7c617822519f60aa466e873519da1c645c0842319ae0e6c2e8886919ca4ad465e863d21610aa6018838a844b31746178031000e33cc01388b50ee208942c69549076e3374415920708520fbc5e6846713b211d44ee4221804e0ed47578311077a0a1c17182a9240e0b342478443004e011c022821b24ca481c017800709624b441108acb066a322c7008ce519da33ec680900d0f8508860138047044238046728ced1b46335a1dec027008e011400a801307260e5417e9269052d0e2e3148bcc866b009c0208045000e22d46128c7d191232046338c8518da014431e871907ce2262188c2a9072a191a156c5d7062108860138047008201140178007116a09046128c891902315c6388c6318ee15ec11085d70c760c42154c027076a53542498cdc84a71394249422181fa03fc63392b518ed001e12980270442084c10d8395000e0aa462e8cdd19f610bc8f082910926322c932951f04de33140ea8cc109ca3eca154c46d000e09c412980270726084c10d8c5d19f620ac1488cc50ce21c4a003c2a9000e11b49034007855209c412980270b1216dc45a824107260e54903826f19823174617800700a20ab41db90c1091e0054645844326060cd466b92db159632dc668808d07322f1416682d1058632f219ac39b011e1e4a156c271240e09bc1098221004e094c7e58c5d19820e542118ced09ca335c25f84b120ae322c52d8ce4855309c415482530b6e009c62e8cdd185e001c24984910846110c6768cd7011e4cac2e8885f210a1ee446080b711f238042618d00855308943b8846d177e119c129839325b631746178cb7216e1ee4465802719da4b7425e8d0084a7009c3b38771044a1d7c5e3885d25563e3c9038b2908ce33ec6768cdd19ae276c2788ce5096e34048d78719154d07c65988a3082c3014403f4129970652d4505409ba32610ac4724057a352170202ac083010a00b2013c25319e6009c1368161185d009e66080270522026c0f883bd004e0a1c0be88b5199615f41cb8393072a00e4154819b183e33ec65b8c8b0c4e188c04685d32606167468082ad197a0c0c1688055066a16f435c8b2703a6246c47d890680ab023445a859b0716208441190810c2a2e343e687b704fa18fc321805500ae04a497381ad045a42fa156c393072a4c8a154c039105d07c601382911996094c0f8809b007222d412682750b360e4c1ca8cfb055a340498b86bf168e0d2c1f483df19ba33441548dc525ea4e7417d8c8b09a649a48508ce527b632da156cccb059a026c01c88b5015615f4013839505ea0bac6458cbd06061a1c5a382ad19a20f7c9bf42ad855a371422042ad898e134c67282ad0c8a20549f941f19996009c04d828703e2380438b808d196d1c5e2be8536869715f48ec41f184a60e54402910a82c3026c665825325f6009c6798071077a22d41f6859b00a200d41cb8241072a0a1c1488cfb196e5184046931910aa07f40e988410d6605f47e6811d068e0bbc645402782c20a2c0f880271981)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc6ca954f10ea21e4422883d078644146b888c31b4d1b561e18c1f189a09ac688463390860f0c60f8c2b04d632421e0c86b0afa317c01c83df07820eba139cc5f0c8a22dc64642018a4e14943198bc90ea22aec3228c5f040209cc0eb8c8c840319141008c8c84e7337c29385250a5618cc5fb845110d6149c2928529180a14748fb8b4d1ae20f7c1f08da5189a137c2708273181e295c1968d388403149c29287510c662aec62f81d503ae14743a687470daa1c8c2f782011a9e234c39988cf0e4e3042391c86b074e10fc29385250c662f9a100c5270a4a18cc10087530e8e18c460646d590d6317c2be86d51b0118ce40f852b0a4a18cc2048b848c671d4443583a70a4a10fc31985ef0c12523c5cf851d0cb608043a9874d0e8e14945d190f70e451d463228b83103e21ac1d3843f0a4e2f9440f8525081230345e48be10a3a196c10087530ea21d1c26f94f5181d2f96292852b17092f8629385290a4a2fd45f08409180922de67788b719b127d60de926490d71fd4666464589821472082c645020a4c82424c5df154e351a3fac4bd0a39170e1ef83c10b85173e2ee85a08a3b212462f87f50962173c68185270a4a339c67e8cef2ac21c64aa5887719b222444f381cb0a391fd64358ccd006a173c68187f519dd21ae6668cef0b9e340c435803b0feb1fd467e486b8b9e340c67e8c8d18624ce49769315111e018c6598843183e334a3fac5830fea4ce21ffd37907fd212666f88491a0627d401c857f2156557441e4849999a12c461289f51a0621246be956110ee224499c8d80909333344fa8d030a5214942118acb109221ac5f28be11852558443b88912ad130a627084df1ad6307c6868c291b3230e62c48c2f8b52172a614c52b0a52166494883c91892012c9ef4be589ba173c68289f51a06108c2948be50e3233ba435c42310d6108c26e8c289093212443c88932ac24ce46ca4c298a4e14945f34c259a0627d4295932b2aba216a60fc52b0a524fd245bc08f0a56149caa688b693eb173c67e490989a611441ea8bf5022a150c06a48b78a4e1494aa846d5921255622a9c583268242bc41c8553116d0f0685a83c08b9f0a4c6818c1f05220a2c1498d0313ea173c2c683b7005e559c65c8cc719de3364abc86d51a9527d614882931a0630942e7ccef05220a2c2e78cc703b6559a2e7c9f51a8631ac68e85830b9d27d629385250e3a1474449883d18be27d46664c2599be16341db801318e6124cabe89e8983f337c148828b085e317c6668cb9198e33bc2c18bff811a2fc60ed853695670f7c1e048c3884a2acc22880a1014a230c2464bcd884e35a25e2c88f0a350eb601c83ac878714ac294805307c20f0a540c0a115012ee64f38427255e04d42ae90c9171b2624249418780f61d9c8d38186903f14a45bb852509ba2dea153c2a70dce207a5c1c29103f12d3e3ae8912967b4ef479b45d58b0a10942ef92b1091e124c22a84530f0a2a042ea8c730df21daa598c45914252ca61c0912a963f007c04280830ce12ade00f845900c619c2509c0d507a9062e03d8231113e22843ea90630316081c3b348e58bd22172461c54311c916d61ea83d3003a4db493541cda3a616d40e6422384da410a0bac4bd09ce088c0ba46ef9e123c342788f0e8caf396c0eb8f688a97122469b925485533d740eb8e9084471824a8241758c1212fc0ba822309ca4fe43c287350e7a283c1a38d9d15e105d60ba82a90a8612243c287350df61db40ba87850766007c5f885a90e6a1bdc137940c85531e141d9801f17e216a48978547041e09bc19141758f0a1cd4180873d04be1bec1d9801f17e2164c37b8d67225e088c38483b502ea0e54488882b0046007497a84dd04b616d41ea848904f6084414286572326152c377900511860aa47b38e591eb203ac8bb89a08553284c7218ee105523aea509cbad11821fc422392411d95230e8218dbd1b5e37346ef81d7249e378a377cf6b1bc215fc3778bad1dcd1bbe46087f124823b3a2a5cde51eda40147b786ef175a152c3148f928ddf230446187f10f2249048598f7c82eb007c143828f04b605d42da42238c12007c11183b5225e1e1439a86fb07662fc46b386f704b61bbc1378a12877f36bc1df8dbc94271e1400f83b3076a44bc6b387350dee1bec5f884e504b61bbc193873d04be0e9c2da83b90ae60a1c1478175072a13745948dbd156e2cc458f8a12956f04a459e8de1169e2b1485c8ab6969f16f454a4b3d8252049457f90b915ed2c7e0948dbd1472049457f90b9163d2ca65948b3100f6274c4e585bd1f392cc650b89971476184c23f83f0965328e403d89d082eb47149358d8517ae05d420683d48ddf487418f80231055088e1d9801f0f0a1824a89873517e20a1c1478a0f044609c42d3826f0dde2cc424493a916512cc625f93e09653442c7898e470e1212fc9868b29165715fc78a46efaa26088c137828f0e12139488586ef097e2912111c7850c121cd437b9513051e0ecc3848b2b097e088c00f8caf221629143774b2baa261e143048735141e0a3c143870909ca0d1c8858f131c8e12fca0c930d200a2ca627b8b27948a493a591c26516451b2e57a8af115fa2bac3658af69647059404346d39cae2d3c7914007800e1b4a0e6c00703992c1e0039404957f001c7094319800e0c62553c0071871) (ReplayFast.packedGroup 6 0x1624a3d918d0b951ede71f85fa8b2b1edc3e681d70b29259e1c7838d1649249e5138a290d3e294a48dc0d101e645948e448d391a6391c2588c531e2610c41448ed704e23c441328ebf0b3649ec78a8e851e1a111c46f87fb051e3c0a484c28f1771234e25884bd11a5240607f845a91a7234c13282711e2a24042118f0d1e1e3c4475f8f0904824352480c8d31e2a15fc74280370156099413892af0aba157c78692591e1e29147888ebf1e061c6454482410b364df443482cd1b3a3c249f58acb15024b3c20f917f24ca31e4a188a0e91a7314c78948c3806e075c22d43c1878219dc445472f8e5e14ca45fc01f0ab615949c748b785222702459c47b281522c601c80351b5d22be31e82d923a115a66e885691b7922b63328a88912f4fbc12d8966911f0cbc5c4486ba48e28aa424d02d0e3640ba418c37f23a5207e12c93f08feb4adc57047e782ba08c403d87e68fd31efca9a47e788e648fa3f2c23512d91e8e5868bc08ee71afc0da476f884611aa3aace9305be3da230bc6171b551cc61bb82b905f90a76213829c8cfb017423544f98182012224ec87314b1118643d852288b708243d792ba883720c497989fd0a2628021e8cf431e6a0f846f14317a7ba4e12125d22109d9080600480130036008c4af8f9726d9043e1e884ec80131d54004833d0e620df439682eb001213e4399864d059208043aa83170db6304c25e801d271a0054137826d021e43ec44c9162821f0b24087801d047a32d448184610edd002632682eb06fa0b2422d92f50c9a0bac1be82c90836240c399801508b608f425e800904020074398872d04961a2433f84dd0fc223845308df91e1649545d5445b88361ccc25e80090c9a0bac10093eb0e621cb446595cd0b0e1b6440b441b8e6612f4004864d05d60df41648201021e4e343aa93eb0e621cb4108841b08b61274357951f11ee37ac5b2445b84221da4a86832288371cc400482110a8e1934175837d0592043c00e80230496106c3b480e108c219f465a441b8e66005439880090422151c175837d0402430c3aa872d0ee61f843f38f0e80130a1c399864d05d60df41648201218600543aa87310e5a092c3d187a11206106c97a845b093a13e42f6831b0d5a002413a445b88b61db23d1c7330402139c24947a18a8608f226ac4d512350806344864d05d60a3c25e843f04961cb43988755040211041be84910a861db23aac2eb06fa4a82100cd8d0816368200ac3870029050658f94a6802b25a4063801481b74194a9a4015924e4e3464780ab028a19fc12f864d0496196c0a082c9058a430c00a801d04023a7406d8e250eea535412f875517422b745cf861328b22db23aacad5138e0ff606883fc81b7124c23390df16fe520c5ba89c715aa2dec06d83fc82831934173814112c91d4e22b83d2870b0e8c4c7437f852657041bf4141828208dc1c291d32ac6323c4a69127102a2c1c01e91c700c20c8a153d1272ac6323c58f4005800a0a9a3a8c0051949140e00285028d8700143614091800a02423a6c0051201013e002804e8dfb001437e4309800a0c223a3c005217d1c8e00291dc8e43001490646d5800a1e8a322c005211118ce00287208c3300149c145d5800a4a022e7c00523bd170e00292088b430014457454d800a1fa2105c0050415152600287a08a5700143f24529800a1d52293c005117d149600288b28a3b001445844fb800a22b224ec7310e5a14ca1ffc23703e627fc10c8b1f22510f263c18d3a862701442cd861884d7017c91a420182da19c2082d27f0ac2525a004c587100a15d2002c009000a4d4c28e4005800a334a004c00519a6041443580090a3a33d4673831309823232082c105001201c4a9d8274820b21ac67a851d098200241358ce706260412004cc3119be00144358cd30012026403183c904024bb42198c8d007633641ff8cfc8627555c98c4201803e080401e8312879302745e64313a0be42ec2738ab7091908060319384820b14742938529263220dc3f88873093a041407b8c9509f60c0418982008787007c92243c187861ccc1e083a31c310f0e613888304e50f06553872b0b4109ce70c8587263e173c2ba4005800a339c135c4b30a39026604b8099157d00163fa8005199908068a28c90800b001441b884310e6553c13540058a4e14a4100849d093600142a690aa840321d4422820104d72acc60f851d04e60f0413584c119210f0665493151a2909ce1e186451855080643a8845183e0f0c28e85c30402314461a85870db230ba100c5c310ea211460f82011a1609ac6c742018076170c43a884519ea307c13582010762345a100c51d0db2002498f8433154e220a004c27319be317c435851d0a4e14942ea80090402075c28d888f112621cc41e954f220a20b41e08425118635d436c8848878309cc66f8d771212366a100c20119be09cc322886b0a3a196c64c84511aba230c3a38c91195630aca1c8ca909ba1212004cc5f10d609cc3228cdf0a3a0f040048ca90db20f2465591050c6620da1e4c4251091002662f886b0a56149c294852503ae146c44788971126210c3dc883d269e15241e48009237d1756139864519be21ac62f8ca70e461d1c6b885c31b4a1b5400f88430baa20dc8828da68e8f337c100827308a21c9e26e91ac8e471914653827319be21ac62f851d189a)) (q (ReplayFast.packedGroup 6 0x3a5479182db1e211a4e1d1922d0ce119b63368b9f08fa2742336c47f08f6273a333c8872a4a2a4232ec9b5127e24ec56687e915f9191e3ac87610ed2494c41545f7a8420bec57f45dd885e147a2dfc0310af20fbc61945978d261b9c32e877709f6357a2bbc4230a3d04260848f0c8ab700ec9da455984da19922abc9b515fa2b3463f8afa8a471ffc3b5452193fe449228fc2530a31146e3c193cc8a33124c27393588a0729745ea807b140513261c886130c89131e2ee85fa894300f45f6449b96fa2d94203c47f138d09a65d5864716f902563ab8546809b0254136804c81933fa47f88fed1fce3fbc9a68868812b0a3c0648045097a0e8c04a84bf009a026413282ff11a6242415392f50926123c2729239221502560268ea7097e101c47e80c9255601140008fe5212a1cf425880952ac60a242ae855f1eaa126c09084e704d1126e9458b210ec625ea134d0c90242139411c854715fe2d3c3ac8b5504d2442c2ab4407851e032402284bd097e0254ab182ff138242542ae8b0b1606101c4dd422f858639ec16340c9808a032404c804c812f14cc1ad882a812b025c7c4404d800212fc84a84b10aba013404a8b2125161d8c117828f12f508be25f828f1719025614784bf009a323c04a90950aba432400084bd1352158c2af92ab045e11947aa90df097e558c64784bd0002139c272862b0472151c037875d0eb2126c13182fe893740d44898f5513820c84500893d160508beab18c8f0ac6126c24984e709ca18ac037826328ea0bfc8858dfa812b425400084bd097e01344d4822f178e4aac14780952ac6323c2b1849309ce1394315806f04c651d44e082ff2216127e7d58b0089370a3cab18c8f09261394315823900de1d74131947505fe2cfa04acaa5012a2edc38f8ff11c162a9c7fc40958e322eda026cbc7097a2acc4f390950ac612c4022804d258641ba026c22f212a15dc25884bf097a4aac000849b009a377c0268e93009a0a240198f5d1ed23d947a58ee51dbe3cfc1ce80ff0c76166404a824321c9126e11790950aee12c45e384bf097a4aac000849b1bba3d7c1f38f3c89370a2424d8ddf1bc237946ec8dcd1bae1664520449b851e2a24144849b2206076478c83e71e45126e74c89fd22063a2c1f38e9b0d323ac2117d0950aee12c45e384bf097a4aac000828f0936406c81c8e2b07ce1cf4792849b206e40ec38e8bb6809b2ebc54c8515176d000625e8001097e01345e390950aee08bc1478abf09350ab612182ac89373dbc7928e971ece31146f1440783ce08e44c4854721922ada117c04d178e12c40008f60809b013414884bf045e07e4203845bab222a22203c4071c6e076c544440783b22a22117c1f91caa3c8474981d51511060e25f8b82809b12c40008f61009a000425e84bf14c2060c3e4855b208639647b58e971bc63dbc768863b048201441178f4f15962c947ac422f81fe0e7404787950a45060e25e8001009a12fc53084c7157e410c8068e591ed63a5c6f18f6f03ae03fc611863b093e3c9443e887510ee1f3c3dc879110b222444ba812b030608bc7a78acb1eb213241438ee8845f023c27892d50162100428f851b0aa201ec331896d0b7d04060eb8a88809b3d9c000cabf157612f425884bf045e116c0008f5b1d323da45658b5b1ea2110c278937510b6224c14792df1e4d0006258822f08b60e7484a857714c212fc55d863b02023d547b28e9319d6377c5a68b5b01fe00cc2e88443051e3c8414482e10e361fec772937d0bee237c4738243012a073c3138623009a1e2c3f787cd080e00042cb8502820312c4117845b212a15dc25f8abb02022b2c147849a820308bc14784b1045e116c84a8577097e2aec1dc849b16b6110c0808dd91d1a311478d449b94da3a3c6118f1c88b742542bb8abb097a3d8c7ae8f530e322b2c5ad8f4908860a2477192eb1b2d0aa61479586845f12fc55d84bd055208bc7aa8e5120863d6c2bf87191d1e292492c8f1d050e493c770422f855212fc8218a61157612f45658b5b08861484117849b1d3203fc0eb845b1ea1126e1dc857f02021c6431d857f073a37647468f4d29da496407f81d71e123c6c9be82cd2612126c26384e109be127c1a3904d10fa0c04763879f2289126e2bf87c91d8e09042cd849b0ab20a1c76f449b83ae1c6446687cb1126199c0958ffd0d6619b2117c5ef07722de47278e5b02031c6431d85d109e24dd442d9085119a21e444988c10cce128424d85190a3e17d434a8101045e47a2290d0431caa0e742f7900d1eca3a4c6ef8f691e9603fc31d85d1011e4cac42d8879093e131c3e48ecd0807090490542a989623d742588abb05523d4c5658f4885532aec2588f53097a12c425f8e53011e17447b182a90e322d6c221840310b6224c290853509252d6e756848c969b3d545658f4a95772aeca6a4b2587de505a55fc57309c2156e957855b257d2aee2f78a6109ce2aec25f84bd0ae6410c55f8b251eca40347b68e57229a51447734b258c522df255fc28703f22a246e3914d154f18a45534abb851e42542ae8045097e11b4a6a84dd1d5a301c00d80df2586262411c841f0a8e2ade3ad846695670a3c39e4aa787de2eca530c5890b4e46ec2e5801109be4a1a52bcc1b0a7d21ae4358b5a944f380c18f4a01a9462e3c23f8e7c93fb3a1c38d8eb8931f) (q (ReplayFast.packedGroup 6 0x271a119c70f097e12f411984e9255e01042af939d25ea32eca0f42338f3e1c3c24d84e909be4abc2b1804100e212f4ad384bf00020e9c1298a3f1622287c5818b17046622cc44f884f07e60eec97e8b0e8f3f13945bd470f897a139402684bf002e13a424d870f16f631e4a9c879f05f60a8c5b18b81173a226c413838106ee2a249388b528e1f139424d84bf097a1c3c5818493147d1c3e25f84bd002e013400084e509d231e4a9c879f15e615a42588a8d16f61c3c881479f93820bfc3cf8a1f160618ae03d89b8876f225c96540178b1a24fc24984e709ca0edc00b8011097a12fc0268ea508761f84148862b115912a60fc84a8927f013425f829103f22a2424d8a7e923b05e4357900291b30b7c74b48b181a222be63f95350b6e226c86e907f04e9223630987bb0f82437446d921f05411e1e89a86a91a251dbe98f82968e9b2b3c566832b15c11bb659c8afd06562e92203c40716f91b2e1438a148cbb14242838217246d00960a381510fc2094c0a381510fc231bc3528327007e011c008802504ea171c2e484c10dba1974148902512390096133825b09be00945b2465d808e010c220803f0022099c9f792870bcf39d45b245598816124a24fc017002600445e1441585a63912140c28106c90ae6ad18f2c8243048413584bf005d09ae4588dd50062392a090c2710ab200bc15c921503364bb4541950f04da4c541358fc7098212fc3a68063096a139400f85912b4e31e433e86a3251604842ba8caf23f248a420a85e7093e00e472482dd1cb5179e7d58d1916e5127e79b82dd1e2d105624f865d1b1104862b6840b1b62048215cc01f0ab209b4365802f25da4c540318271205219f435184bf25ca1d3420a82b90bce102c42e953909ca053c37642b98ab209c401792ed003e40a425f92e500c64c54351826d03364e741868575195e0ae43add1cd05d21d6a15cc2b90eb712d48fc4415803e1054204830d09261e1c657474da8663cc22acc26d0d9600bc2ac8252831f063c1354559884a156433e92ec8ab3007c3b4875b0c3a187c34182710dc500b6ad8802d0ab2119a365c02f09824bb4031805d08d21a1613682712b4d13de06f845f091b03b41ec446389ee391a111ce55006e3a4a017c02f1ffe165c82184bd044613a427286852b4e118c24684e9097a569c21e874d275112367ff859720861b2c246874d8cfa4f7a231c4e508c6124c365c49b1d51118e27284e91ffe165c82184bd04461a14ad384231d522efc2b9846901be4f7a017cfff0b2e410c25e8223005e314c9128ea909ca498413895a708c62efa342c2712085196600f84910ede124a2cbce4b006e3a222aec599069515660528226895329fc544446f8d4a4552115c051006a15f41cb8241011e074c55a931903fa08ac07188370fe21e2c8a2815f023a06a4390441f8b2e1fba0e8c0fd253d024616c809081b318f401c839705b2236407e80d912de2234457846f106e07443bb817f101a1d348e14371873608920c5c47d0316499a1aec67f07910d4e37582a506e20d4a188c173005a56c41e6897d08d50326993915680c309b403084bd097e099406484e909be4f7c02f82ff13823f1c36589b4819312fc25e806104e2156402080c909ce4f7c97a939d00be017417f89c115fe3c0c8858faf15ea52ac2b8881f08e60b245aa85430c822d3c1ae8311052d032625884bf097a0184064857309da2ba417f89c12216269c4698fa28193032403084908193018480a82650ab212f413884b1097e107c5df804d08563fac0648f76883f12445df8e871fe2399c53f8fef1f463fa47f587190afe0b7c52a43c588c6186c085865880c312fc20f83c50ab212a4957858f0e7a24fc0308e8703f2139c27481a32746234c4e090210d09107e254804c878b12a4957855d078a01844bd8135270a4b149ce867d171a107a4bdc55909524abc2ae83c50082021c9ce867d083e12c493a91cc927f12a495c92af0b1e3fe42ac8ff70e7a3fcc38c84bf009a3a1c0fc8aaf156112a625482711e4512a6020806108620f14211867d010e308424485591e4201041d184bd096213a439e906f12750f162ac83a3078a3634a37806108a64abc2548489186e12fc3ad876903f209c4136928d127b3c8c790893b957a26542de8b5c878b01841d985890b1e183403884bf009a07e4136849311a6569c4e082ff09ce52ac7d78aff15fa04a48c180d10789018625e8061008212fc026842b17f2514c04381a311263c72484c0ed257d018603083b31203126c78e406180c212f425f8f1d04da224e4e082ff161501862738041076e139425e84bf11263c74205840d010e09c4030855900820e8c13682ff1382487457e910b1f51224e02083b7087a15666298bc7244a15645fc826d28a612f425f84b105fe270458588928ab309c47f29225178e314c25e84bf09623a1c2668893177e1394273826d13820bfc57e8aff14d22abc2ac85bd1f5d224e7438feb1cce3f9c53f8fe9006e2402448d0150ae5032612080c88c974f0c232864b0c9a379a43ece871e060b44777467d80c619f243ac49109261034235476fab621dba434c61301a241748d1829e874303d41d04225806215e4112482b8b4e4f523fdc6bf0aa51f2ea4593188e5f2bbc23445db8b5a176a395c72b0e5d1e7e0fc8dc715111e560b693988ebb) (ReplayFast.packedGroup 6 0x9bc13885e7289209cc04a84bd0ad6110443a8049094e417c2d48bf32252046445f843f003233822b5c5870db2007c9a984b317f64c142d284c104de09c42f38419289202542db8b0f092215aa2f3c21f1316408c276456b8ad62efc6008bfd13e208d457394d68ad72ac458744198ad61064055827104e6007c04a84b3097a10fc220849108124d4c22a85870db2512443a9305098216a432d85b704de012425394fb20be44a45f9951f023208a445f85e70d8e19944798f0f1522228c55f44198ad610622f3c0950b0e1b64a249353161e103400c456ba60a169425993530db2130400f858728924c9c2368bbf24aa290c108821f1291106620c84b326a61b64260801f0b0e51245fd84bd04e6025421b849108d6084410f90231291106698285a509664d4c36c84c1003e02542c38419081a15ac21384550bce006619393050b4a12cc9a986d9098216a425e8273003e161c2db827100924554253905f17e644a40378119117e2eac14b801914d9179e2c386d9003e4d4c25993050b4a13042f3856b84de15aa2f3c095084e09bc723456ba8924c9c92a8a4304e225f220cd30526a613042d484bd04e61244137827108323c2a2adc66f2861146630890d7230d142e2ad8e8888333cb473a8b9c812b4d4c25e8271012a123c2f340958db209bc13893050982161c25985a30ad62fec2b385a526a6146452193c324aa106410c82111316142c04a84ec975717ac14b45198db214625cecf591bb63a3c2c08f79030a07f25c6c77d0c61230e07f88c2970b01cc3214b79818e54ba5bac23508fa4f248b78d2496c71d043a5863096bf3acc1f78eb695331b6c19f8343177e2a64ad4464b8082162c261801f17f203b4316864b09c20f625aec4b11ea52d6e1f593e286d741241b5494d8dbe1e221a5c59b06950de61bc894c8f2f1d943cb441b92f6106a5a7c4ed00024ee259fc0531f212c9634382fe962f0dd48664a8b8b1254723b5c3270ad22cf416f8e8b07c23a2202dc76b0cfe016c33f801f0f8e0e1c94247c78dee1bd492d416b828608dc0b595b5010a2f7a3b5c67f21891c0623c909a8ceb4c9c4a293c28c5b01047c643c19b1a2bbc92a4273897a09c4592959d04e6171c58b83c109820a4c31f862d0b52169c13782910cea0d9c73a8aed1d0e3c0c6e98185145919d673a87008c5b12f41498271164a567413981490782139c0be85a90b4e168c166826f0522262c2348bbf14fe3a3c6ed8e751d8a1f1a1e0cb252b3a09cc2d485a70b4615941e0826f0b0e10bc219842504e20a2c33a862d09ce05244c58aee8ceb50346bd82ed009118b61e08b17164a567413984330b8e18fc14882710b0e11b42d385a50b46159c13785ef0b6e1c0426084b31c2a19d43b5854b09ba1b9454586651b8e1fd45c794a30722184c316807b11ae249c294877d14751c0673e8f031e1e391c0ed8a868ceb13b43808aee84e74c7c33a8272964b2c5c36c80c8962f18241e04b1183f624449f791c0961f11a4213846a8e43056c3904895a5ea4e7400f808712a256c4031889496070ddc6254af384ca3832574c4e7145d153607990630a990a162b682bf05092afe29f877f1fb52af607f84f104122f12292c6eb232e44d434882a3297e1492541c1ad0dd61d1a0a9d2f5246a2a0c0a9400da2a221043dc81d5177a00348714abb88620132456c1f9115925162d3931e87470e8c4a24ab78b4a4c7a185c26f0615253688c813512992ad69e38f0a934f36744d382d092d723a4900829e8a0b38642fd43ff85d637ca0f7c14307fd07a6870834683c72c4c99e4135826a031c24980c70a0a050c55b84ec826b07a40f791d70746078c05d86cd018e139455a848f051204d2282c4b5017607bc1d1814309be053c4b58ae9068d04d68c4826f03d2151c3ab81e303de0da4260850501762adc0268135003e053c4b58ab51c1a49fc1348f1c956f07a436f854729aa1b840268135098207bc00f80bb231214144b58f551c1a3c745a48b72956b050c0a78bc312d6037c81a4ab3850e0bfa558ca4312f92a9e2cc859b1ef52a661a19587000e50823c3c64d160d0c8e3c3832294ef114421f4a6da7d255143a68c7f0dd929861f4916094071c64a0342258736091407e822493fb0bc447080c88e071afc7ad43938e062f6a0a0c341028105ae0b58392805300a450149fb8ec227f24dec9fb1379165e7ff859685031c0c1404a55847248ba28dc67f0a351d4e2d58752917f00247ec401586fe00522e0c0230b8119be19e88be848f091c337431986323f8a524d12f272127b61b689ec94830db45af4a1f86ee3a821a6c1cb06990fee23e83fa942b56546c849a5934a1aea501c33d274127f63ac8a768e7f0e8c39f49e7874634ba1b1c3a306c526ee1668db08333010c0cc49b98f6e39cc2fd49a9845e191c70749a785a60b7c741410982123bb2168ce991e020b446ce441b8836265423f8abc92fb262c276497b803e11b45df840912f60ecc303843692f7102407a944f1cee0ed40628438927f119c3b1918a8f3f083c10f8912882b391c20a8e5a8e1f0e0462d462b89123e2a2b1d49d2a15157e1bf873c84a712f417f4233897e12f4119851f2572126c2748a3f04a6287c581862b1bb5094e11984e9093616dc27284bd002e0e9ca828b6316f62d945178b81173a227c42783f700f6)))) (q (q (ReplayFast.packedGroup 6 0xf1e25e8f5a877712fc7964285850a50ac164439591be1bc205bc0b703961a02197c6b70d7a1afc32242d1811a47fc99a42afa2e648cc87a42518ef23282105cf6d1e6e0f7c7a242099dfa0f7c77941ef911e2bd2098c4ab17a104b606381ee81f7563478940e585d20e52043c32f078e005c25f84b1085e10a413883f5086a3abc0438f691eb63a647b18657006e296c27880ff157a0b3416882090a6a0abc3e2812b02fa18b44ed4087885e10a413884b1097e03947498e8f1d223a5427880fb10b6215c43c88451496002c0438e8b088a094207dc4bf1d2612c474884f1257a0a2c74040e5811e10bc214827109623abc0728f651e1e3d547ae86bf0af60b7c37888df210a0eec0438f3e81cb00dc04784b1085210bc75781d701ca3c2c78686ef157a03fc84c820910ee1ebc42c80b108ee1002072c1d7006e023c217827109620b7c52d8f5319c63d7c35f83e310be216c42b87cf0f7223343c880fb026204b4058930f0cd203e411880e50c6e18e438a84d90416189428e43e3896210bc21482711ebe3d4c1dd80871e790eee1f183ba87eb10d47578e571c8e38dc6048e551cb6394c2bd82df0de218ec23043c7896212fc00b8429085e3abc1e382711e8e3c247468f391e923d447a6863b05be1afc1f18cfe878f005c214842f010f018c020808711221384246432f802e12fc7578569065e10a46ec8dbd1bbe296c2588ddc8777166422284970a590cbe00b84351b5d0b867ab8f5b1ea63c2ca768e8e8597102c23541ff826a51320facdbd03b30b846f2417194d2282c1978a9481eb285c51d8a3312c228e2064c01f28ed030e1e38d550185031637c921a812b539c220402b95da3c7200cc019260a16a400f86d917f612cc13980950b0e00ac06280c9098203d40ff8337083a503410b821f117e558c9d7817117823c742a088170a4614242138baa82e3122443840f580321b6406284c10b0e4c9c27380c900564c142d4801f097a4d4c139809501ea12242a5887108821d5c06f938516e209bc8b8828905ee20a45338c4f143e252416540f580321b6426e84e7005616dc5e080f502522dc44d9922302e229745278a5310c628a20b8d22300f61d9c3de87d5109e0fd45c99191077607c2062c02b00321b6412f8a950d1600ac36c801904e623848da93050b52130457f80c504de05c4742887d03b23c3a062c019260a1b6427385a917f6007c2c38327221605c4a0640c3a81a442a015c01909ba006400f85870db251245fd84b3097a4d4c1398095005611b42208437013a03142608239231e030c3ab928b1cc610840fa8871117e379a062c02b018a006404fc4e7013e040c238847313a1040e5b78479138903162c386d9264e00649a9801f012a152c3c284e7260a16940648bfb08da21c410f9367140209cc25e844101be4e143ab85a904de45c414480c5143e0aec781402b80324c142d2801f0db24c9c5fd84bd26a609cc04a858701ea00ac244854b088221c43ba8785015609bc13880cb043e03242738f0b26ce04a45c787f52946223407840f58032025436c84c104be24e4064402b803200ac273809f96ce272456b8b87125e28c2015c019013e07fc2738019097a09cc04a86d90b0e196c2db810307f210dc2a088170dca00ac73e8b8f0fea528c3be8611072224bc493864480571b1c47880f511ae00aa0ffd3050b521b649938bfb003e161c0ff940d24d627f419b82172246455a0ffc0190db24c9c1398587117e0ac48da9156813f4c1432d85b7013e19bc07a877d0056235447686c10d2a2da44e58ad9125e28ca07acb9116de2b7c4328a38813f006498285a50b0e1b64a24865b0b6e027c07a87410e921b94360853311e21e1446b8b6328e503d64b380f50efa184430c86970d2a2cca07acb9116de2b7c5d88b38813f006427384bd04e6025436c865b0b6e040c1fc84370b6e196c36c81030982006498285a917f612cc25e93530f42150404f80f511c21a2c94b910b13b23e547b88fa71f3e3e847d28f8104e201646df94da81eb1b6400c85410b6e196c08183f909824c1425984bd012a148c0e2827114ce142407a82172a79040e08186c711e623c443388d7239200ac56f4103971e1fd43be90ca805718445c64019897a1b6400c844304e212449a985b70cb609cc04a843707f24c145fd8441013a10842ad8e7508862efc0158d1b02062f3c4ee811981a61462081c1031686277c34b91328207184428c81ff29ad00ae2218bbf17aa27840158bd080334c1425993530db2130400f858728922fec25e8273012a16dc20c826f04e2179c2b58441087e0124236849110ea0fe425394fb20be1024a8f8229003212bc551810317aa2f445e58fb10e96481200cc6d90b0e4c142d284b326a6130400f8bfb04de09c42f3944904e6025425e856b088221d402484a720be16a45f99129023222fca7d91550832228c4a48aff00322b0c5f5866492931a2c15b93ae80331b642c393050b4a12cc9a984c1003e2fec13782710bce51241398095097a15ac22088750092129c82f85a917e644a408c88bf0546547c11494fb276e45542368419264e455c95086fb0a661dd429f889f103600643328ab880331b6413893530b0e007c2598bfb098209bc2f3944904e6025425e856b088221d400c843e91471b642c3930509664d4c260801f17f6) (ReplayFast.packedGroup 6 0x12f479384351e4a1c642bf842b1e36174455d8f1d0c5217d425888c1093a3c7a005c0611ba602ac22d800f1e4a12fc005400f88b6119479180ab00c2374c00784051e35003e2328f23001e3c740308dd30b7e3b0431483ef0156381c7a08f191f16110c243400f897e116c2178f2508463c6c2e8808f07363c840308dd3006202ac74381f92b2212c42088f1f0f5e1f1407f92d5016204ac42f807b00e624c4007445b897e02ac0fc845a88cb119428f890088cb12fc05580611ba6002c00c8f27097e02ac0308dd31e4a11942bb8e071e4207e4ac8873d0e3226ba232c0191e4e3c942bf84bf1d0e16240308dd300623c6c258839b011e174478f84490b9630e454585931d823b14120935a8893006479386b30dc206d478144118ba2421496a84b11e3d002eac88eaf0822002c78b4411885e019478e400b9d0e3c0c0c2800b00323c9c4e0847880173c0c0c280711e4631042be935d001607f2202c4231e3a381c31483ef13bd013e0468581009e074a1f9c08f01fe47ec96a43c7880a1f0a1d1d36f05a9071e27087c8838b10ac79641bd92362934a914117918221cc52c8b5c821f0a441d140d5a4a2530c224928b0eae1d84232944501aa007c087905503f2136c25f84c109da11047578c650dc5043e224846524a2530c0e2841101aa4a2c3ab8761038e305ca229231003e0ecc1da84bd097e4edc4ff84ed0c7e007c2ba8c65022e128c65740d5837a4944a6181c5082211242ff81c71f1618fca228465182e4a2c3ab897b021e0ed444883b30ab612fc13a8327199e51542ba83a702260ee43b083f90946045c06a83c709722d346da8a57113e226c427886107e638a43318719171225b428144b995fe2bf43898afa89470d1c26f8a98821f51542208eaf0c0e50942ad84d909822f0c657810e88935114251801f0962110475781c50a0211940e394c327ee14142248deb0f9246b413a444988ca12c422084b5037a07cc11485ef09722dbc4b68b6c838b2c84258843881ab12e423294c3037a13b49fb89eb01aa14243b0820f07f2136c1dc8b6d095e27149aa92330891035625181c513d61d840de801f2356258c06a84da8a4f2efc1dd44d99706110225cc1c716cd11968c789f50eae12d494541c788122c8449f84390972327a081cad316de040c73e814319e224e45b241038c262dc43be8b2d0d2e253c4a989c519e248442328a870a4e2d441bb84d916e62d940e38b6b02062db409c87bf2371071e37481af0a41040e67481c70e0a361c13b850d16ce0fe408195028a4f484473e89c5165a2dc434b877d0c26119454381ad0a421bac5b98cf1064e53c2290c0d10a4e1d1c405830511d113662b18cf0895b050c2904465845a2a1a1dbc56704b64eb204fceaf0cde3052032c0652b9e05d400b4065876e1e8c04f8064878b3abc7c5894504e90ede23680650b1a139427389e9003e3abc324862d0cea09ce13a818389ba1f22032cbbf13d211b403280710c96021a032c58d13d2060ca6a8465076a2efc00f846d1d5e0a4403282732786186c33984ad078a224a139c58d13d2060ca6a83b508ca01941488c971d5e09d413984bf11250196148846d177e535400f8eaf0cea09d43c480650f9235841db8bbf003e363496582b50c9a36dc5854065a64a13640324465977e007c2368eaf2a52119c2328d8d09c21f24274932704e9060e5e381828ac312fc1a7c34f0987182400b43a9a14639b4276434f8bba2f1c14881f91d5e12f417d834f1bee2f1c1d48433936a11fc57e43a983f229aca4b959082b301c40ac434f869e3abc167c2cf052221f21a7c4c304110b5643e82cf859e3a1416a8eec84133abc99f40b7841202dc77e8eaf05160a4414982711daa3bbc17c90471c8a373c04682091e020d3c77b80eb13690d3e2ee8ef11df6160c5f84209816e006477e41ed89ca251205bc0b70c1202dc757834f04123bc421a8e4505223bec7808eef05f2411c0ed871d03da29d2104cefb04123bdc1a78f010af602dc1d383e905260ea47228841007215821a7c6b5069e10cc74180ab041221b405b434f84123bdc05b84291de23bec01c834f108215863dc828b22e23b549448eee8867082477b84bd1de20d3c42087b91df6075cac9828b1da9082605b842f1de210cc72284251dea023c2be8efb05222fc477740b79d5e005c77886bd0516007c76a848f0526110c7228039011a0824445888305223bbc2b082f90b162d14437873f0b9a3bd498880b68ac337042b0937084131af41498e450926005c77885b71d5e3bb4384825f293a2a241f682090d8e373c0318f0125da1b02363c7331df6076c77746c18d7e34c474146bd802e3bc477b83e916c91ad61498e4482b312f4043415782ae05643cc466596da2cb45b88b57145919168968e8e873f0e7c9954639874e37ac7ad8f571e163cec35f855c8c4b00e435a4619a7de4e946c2461195f2089a2f3c5670b524d8a2c3cacd142e0494531456b91f219cc3c4455b8b4e55542424117867e045a246c48d0989153e18a92fe8a974674578452d930a2a7a291c37d1935146616a854e89b33abc6f444ab98c24fe478144a7a7de4b5c27644979bea2bc2246c4df21d511e66b18f7488773abc21d4477930602a2230c6f110f6292a222cd6708d5106603d8b7488032d2442443f58b12172a1f1c48317b9)) (q (ReplayFast.packedGroup 6 0x177c75793650ac5177e09994c122da2b34547849915f904ce0998f208ad7044c75785ef05aa2c2c48641278136049c3678293052213dc0ed939d25ea0564757805d00c6383ca4386730b16005c1e084c1177e124461f89ed1e3913de093868703b64e7475784d9052204da26cc1270d0a1acc132827102b2005c02e80630e5e2bbc5df8f2d1bd63b2445d8f56824f076c9ce80171d5e13b414884d9024e0bfc09b84b527ba1a9c35586c6824f13640ac827103b60a441328eaf09da4fbc9ce92f5098219ec14582f7024e005c14986c71cba124461f44d984e20a4404d801709ee136426681f689ef05640ed84ed273a005c97684b5242a0174031852f27ba1d843b489eb15de1cbc61f44d983b60a4475789c1112620ca21dc5bd22cd076e27481da8573116427b41db810a064c0cd808303b619c41488c8e83b70a440ac82710136076c0fb82cd0966066c0be82b9177e124480a8f2d079637ac7a98e8f01fe191215cceaf04e2026c0ed81f70b1612cc14580850326020c13280170c06457c12593651e423c3c7b28103141a06fc0e187af1195092e204884883ef0a2c00b924314820a442b5944f1279076e0418eaf0522026c0cd88b7002e02140c9869305fe155c1328293051609c40ac84e915fe009c2628b1106c614c460e8a6903ae3c82087c48112ba54d204dc609002f3abc04d801704e25354249810f0522180430286f110be076c9d188de83b7005c138809b0c023abca6a8493021e181442f8265094e211a087c15904e2043a00bc293002e0a4424994d50951005e24994d51ca2026c75781f70522136454480171f8a076c7d1401781360a4400c8025002e4c9c37a9284802f026ca4e8eaf05221364300828b04ce005c24986c10d7a169c1258c4f0cde1a0459786fb143d07de1488eaf04ea005c249809b1d5e0a2c26c949d1bd653742d992cb0d025714360409ba9aa0a4c14582910926005c263809b0eae10ec0fb814f1ca23c745448b6503b6401a0fbc09b29aa0a4c14884930eae10ec14584c7002e0ae47968eaf11ba4bb204dd4d505223abc24988831116026c35a88fd03ee2c547aa41f785220a4c04d85df20a607dc11494d51d5e124c441888b0d6a23f42f7890c8137187c149829109265354757875711fa026a30fc49305220a2c14994d51d5e1d5c47e861e8eaf1304254461f898e005c4418eaf0eae22fa263c88b1106351c3b7861f098d22fe45f8deb0e062bfc26f95a72a291d5e757925313ce1d843ab85850dc6237e3818afe81372c5404d48dd80c618e2087c10f1bd6527245fd27f1e39228e23e89aa827304e44e248979e6e0b7c744489187d23c12419c5ef1065027e757809f112e13b2416c4bf1ce9006e00d8023048d1f364da8329932e0ca44df46f19d5e0a4447e44f180163c5a277c01904e90e8698383a088c332747028574838b1c0c51f8e8f1eaa3d6c7a98f570af61bc41ce863b01fe237c47384610f9a20fc27784f112ea3d1c72882651d9209042cd87ef0b9a20b40e290c88e071c0c7ab4027804e3a12381c7031e150b2e2ba863f05952226718901124ee3dfa3eac39101a214aa29dc7d10faa222444f853b1746382454845639d263c3c16d8f20839b05140e6450b9386142a00fc01f0ac5147e00f851e89b3007c26c409f803e027a1d4c01f07510f8e00f83e2850b007c14240c3803e030a447c01f1441015600f80548ceb007c33a43c1803e0f023e3c01f0f8d223600f89b890fb007c5f9435d803e0d72188c01f062100b600f802c90f7007c81447b7803e1eda43cc01f144d19e600f8678839b007c0e64877803e40021e4c01f079119c600f86708437007c10d4621803e18820e1c01f038514e600f8538826f007c09b486f803e4eda436c01f17ad219600f8a7a90c7007c82d485f803e4a4a42dc01f2045216600f8a4890af007c5e1484f803e503220ec01f0839212600f906e908b007c5ee480b803e37b23e1c01f1b851efe00f8e3a8f7b007c73b47af803e56c210ec01f04391e6600f89ac8e97007c7194749803e54b21ebc01f07ad1d1e00f8dfc8e83007c6d04733803e2372390c01f1c051c1600f95b68dd3007c65746d9803e2f4a366c01f12c50c3600f830c847f007c11f46c7803e5092360c01f29591af600f8c648d07007c3414483803e120a35ac01f10dd1a8600f86a08c97007c4a8463f803e363230fc01f1c31186e00f91aa82d3007c0b445ff803e1b322fac01f20c105ce00f81728aeb007c2ba45dd86da261c57645d185e235522e5c3b514cd07fe19f834514f247f45054107820e07fa2c6cb131815158e188840b2045156651d8b890fce2e4a28fc61d0c3e4a92282d3ef1f8e13b2280c01f0aca15b41ec92550ab211aa202d105106e00e42be83970486532458c85b9080913668008964894715e4792449d846a08c45b684e71459121e88b91b688f3050c5bc44659bd6116e21a8016889317bc224952516de2b949b48b6c88933abc4d08a6515422a6c4578a9e886b2a942178742883f3abc13a4411816638da1c7c38f0e41101631180b086e312f439e412b84820dc2058c5f1083d023e3148a60801f1304ac5400b897e3a1c0058e49009a10ac78d8f21086a3c940308dd3097a3c9c2bf800f1e4616242588f1f0892172c61c859316823b02007c00b1c92013479084bf1d0e) (q (ReplayFast.packedGroup 6 0x3abc212842f026204cc0fb827500360044533816b277e403c0a390e082d7049c7578275049a027c7cc92cb02d6125a099c0c3002e181c301829100da1e2475785b7003251ac2ab809f1f31006e00d8eaf001e01b4061812705260a2c14880170c06181c2128131085e07dc61d8120826312b40fc90550c420a341c2401b8186005c21784250c0e180c145829300da1e240438eaf0266159c99384d9049a05ac2b883a9013e11dc00d93bf0372030c148812700da021c0fb853118c22dcc5788f270cc604c20b5c5ef0e9a1bb49f489412a8904ce06180170c0e180c148829300da1e240078eaf0bde1a3c31f809f0e9a1bb488581031f325514309816b15fe221ca0440c389ce030a090ceaf05260a2c1488f051e1e3b5c7238bff1e05030e036800f018612249ac40c380da021c75781210b16006425e84e709ba3c2c0618faf0f922bca090c121010e1bc4273806d095504860438eaf1f921bc458080871d5e0a447d1871d1f8901b627281710522049c043813300da048478e8465292d0486272812702e2325c20f406d80da021c27281331d5e005c0b8800f024e107c1498121052213341dd8c970c7104ce0368eaf09ca005c0b8800f024e107cad38291052604cc8278c970e5d04ce757806d09ca049c148801702e2003c20f8425085e061c63c95a70516325c23582190a1a0da42988132830f31e48238f9b09be22ac64b85070e8626520b8c4e5002e180c148860704ce1af42db86a1051601b40438eaf0aae23f44e09047084a2c4432a8f9b0a0e4d948258ac080db003c75780190a3e1b5c367884b168a0064757880509d212f427284c1024e0a4426684ef00da076c0b8843527f1021e04380e18cda04e2043c4e5030e021c96984c109ce2bc407082910999061e27284e7010e452419a84dd059d021e236800f010e061c1638e2d09ce0d34148832e869b0cd40328eaf11223c4219ad47908fe52aa197c58510e219d45fd860b085a413a163c187010e01940078eaf002e2c2c09382c706da0cbc2c2828b0c0621dc4de9045017a2b043108e0f10ad0cbe2368df905ba25c2163c187010e049c585806508da3abc1458291208e22dca6e8c4f10ee2b04133882b0a09061e043806508da061c5858f85024e0a4416394dd128a313a163c06508da3abc14888b7189e137c83c84e90219061e2728187058e021a167c06508da3abc98f8deb257e37e2163c2c7001e2e945498ba70cc61ddc2038d8717320d342738a38858f003c23f840713a6267c4ea8d870efa198c4e6834d09ce265a0c3c433010f021c09c84e715e203860948b6f16e628b48ce877909ba13945b48faf16e236cc974408782722dbc236800f1d5e38b4273823917b23ebc5788b7316e227146d98a2d09ba127469f8fcf16d2151c5b2833502ba42348d988f311ea039c5b5888509e614aa007c00f177e139c163800f030e2f0480f808700ca3abc3ed86c929560b3c33180e114090b3e7db83dd07d60fa47df8dff26963f42163c00f030e2efc043806508da3abc00c94c72292137427b83d31f721f6a0c3cb0d001d04160708a0508e6300a070c47f08e227ca043c00f0c1209a2007c2910526003c07080870922123c212842f0c12367c9d494c6810f03840078eaf010e049c08288fd0952182427294c6820b021c093827102b22bc43938dea810f038404381f901eb29fc54340879d5e021c47e8019097a31d2043c0e114fe07e47288eaf010e00642778f8b08c9021e4cd8a7314de17bc07a84c5010e01ec0748a0912da139c53840f5801e3abc2589499282203d49f684e70209038625f8eaf01c2130447e80f509ca2bfc0c385850e05061e0708eaf098223f425f80f509ca2bfc381800f097e038475784c111fa03d427284e7096a042c98f9327156e2fec1db82c70592457c8259275041e1aec8f5828b187e131a07ac017024e177c3038e750ab631d2070c00f02163abc14580e1242a26a497640e1801e12fc248848f0c0e4ea42738543134a137430186090a82042c08d8eaf078a23ec542810d0252038412389f704ea457c40b81550dca05c4a3c8faf2956460c1c8861301a2061c2ac832f01e905c67578f032776525a082c4e502e1003e00784e70ac204141678eaf1e1613de757910b1f5e50446f5931f156e16a418f42cf89ca003a104ceaf1e150416247834f001e082426e93a909ce04148d68271059e12ae27b8fae859f3abc68c8af0820b003c1678eaf0a82123c30186090c0e139c9d4834f188e09d41e282910516176c08281db0d520c843a086ff20aa14c46308faf1e050416757910b095637d408242cf9d5e003c10493a909ba2adc133831f2b5108261048eaf09820b3a007ceaf002e124430f834f1e5a003c00c8491024e3abc2ef8e171f1613ba30fc61f0c8a049c75782750b0a156a322c491002e0d3c0938eaf156a39d42ef461f8922005c7578f8b156a0d3c2ef82671bd5177e2f78b6f136e2c243f28b048ad71e84113434f874e01941a7842f07750416a4e810489ef2bfc8c194ab28f224bc50e44d99d5e049c98f827483b7096c36341278522049c0ed84d925d9076e7578017024e0a4c27b809b099a27040ed85312b2229a20edc1271d5e270400b84cd051613dc04d8071230a177a093c4f703b64bd404d8071002e0a440939235099a12cc2b5936d24ea) (ReplayFast.packedGroup 6 0x1e3c3d287a921021fbc83382ab04f905a60d28afd136a2bc407781df02d213ac16841df89ca26d45788a1d00f60d820d2caf115fe2bf44da8acd0c2624bc50e816914d208b4a6784e715f505be2ba82bf109d05a62738af1028608dc4c08afb185a077c061853f06c6227c0388881034a54840b4815502de2bac57b869f09a20f841b4804d09263cb21b4c0c306c601c42564363936a0d8657d8afd06c2043a0b4c0c302d10d860688acc82d305a4a88420789021a548f48207013d0b465668a6915f626d42408b012372228446b90630a2e034424c92030ece01c457f8a1d068a22ba0efc9b50efe1dec57f80ef1601033e28b90f5113a233c86c889b104e229c240877b071a55bc93881ad03be1bac09f80ad0e4a18f440987d5019e1522110c6bb10d9033e06782d0831b047c32140ef89ca0634077807b03fe016c3338221002e0e920c6c0ef06c208840ff8363064e06340688adc86c7005c1ae436188fe2e7a077c0ef09d228da077c47d03fe016c3338221002e0d341b68363070a0da40d695350f02043c44d889d114236a406780cd104e4364831851b01de0d8405785130de613fc8cc869d0736365c12191fa874b0d341b6812508321e0426f851b17222e640ae87d312f10e160ff8221002e19fc1c2812508321e042918b58870b0d34274837d14550d8e03d836306d313a451c43638442005c1a6836d0cfe1e0ca9a889b104e1cd41e486fb0df20cfc1a28a35144648ac515436189d228d20ffc05b0442005c33f8361150e267c549878103fe0f221b0c05b152108861a78af1069e005c33f86b307920d1450e8afd15f61e04110434f87060d361a6867f1d5e1cf21a6c67f0f061f1c39c4221864e062c11041e783ce10fa048c2d901210cbe6ad89ce8623310427842ed86ee11820a5c0c102950a9e0a182a685b300ec28c41998286066205bc0b71dfd0b3e29a83fc800b1a6c00242c79f1616d2146c2890d95097601b85948427135429941f785b233520edc2cd1b6d06ee2bf941c836f512c6e84187851e084a0bbc33f077905ae2c0932c800f0d0c003413180f60fea06fc1430a71030e27381430186037c5bc849281bf030c13781a308f2037c63a412786e25372061c1a30682139c11b8143039613a406184bd04de049c0988431084607e40f9833d28ca12442218327050e410c0b58171a61a4c2458e953282d7260425c41318346030c1378127018e0d040d180c3097a09bc27381311616050c11b81f3037606dc1a08f73067a0b0a098c143046e07cc0fc84e9018609bc1a084bd0346139c00b833d28ca3dcc57f8b0115fa16f481590310e3240ca093c4e70926037e0008aa481b712442188423193e11aa061c26f04c6068c2738017028613e463a84930922031c64f843f0a7211446c9409b91ca0c32043c98310e901b646894cc802f021c098801709be251200bc1311d5e036c00c829105fe021c00b8267024e01b42368bbf02ee4c943a5406d810e137c75781310136021c2c2826727de0a4400c80db264e4bbc0368789102e0d8417f80170c060a4c093828b01be0374a4c886f22fa12440614133966a11ec4514131826212fc06d8eaf0522094a098c133024e0a4c06d841f049a005c3038603010e3abc2f79141026212bc5b781031e0a391c7888dd1258e03ac6948ad28267137c0434131883e181c3019141259610d206fc0db05260a44a5d40bd817a0c4206dc0170c12006a043c09b010e006a04fc48101b60e92043c2911d5e027c00c82ff013601b408580170c060a4c145808729764e8c11e80df128a169c49590e70d79037e1488eaf013e006417f809b00da042c00b812701ba0a4ca5d80df0f5e4e8c2db86070516021c1e0872f21ce1834098882d08da04cc9b28f20826717bca39948f273e0c3a098c99515da3c8206fc127177e124424280c387760e9c73a8448813f049c00b86070c060a44149828b059a026c0438eaf04ea1f24a5d80dd01862efc248809f074e27a41a783bb111e43ac17f8e110d0e10d4081409f89220a4c5df8e5105220b346f58f2d07963c74015800d013e3a3a06ec1510b95030e757812704ea005c303860305220a2c04d80870186087c06e80df0f5e10743a581bf04c20bfc17b8cf70d0e1e242d840c39d5e049c13a87c9002e181c14883c10e5e19eca2093a309d9027e757812704ea0a44145801721ce1b1c2d6825d05220a2c0df8127052609ac00b8eaf06c61f0c1768bbf0c723cb2043c0171d5e0a2c14982910c06181c304801b024e4614043809f04ea1f240618131042e107409985070bc21a1c03641338432005c3b1905115de0d3c21c41318a12178425a82f68187006c8c28017085210242128deb177e52ec015409f802e180c30380870d42182400c85c700da50fc24186d908121d7a043c0170c12006c1458291230a181c3018eaf0f12021c00c93272892027c977408789da0a4c00b860900360a44a5d897b024e3abc13a87c90c0e53440a493a3218e262c25984bd07823f5c6f5844880db3abc14882f9003701b40078eaf0186005c093829305160a443018607003602f443b84ed0c4207e442b86cd0519006e061806d026607dc06181271d5e04cc13a824d00360a4403680870bde1bc457f93d316aa2b3492b94c08037030c00b86070c060a44145829300da1e240938087001e))))) (q (q (q (ReplayFast.packedGroup 6 0x23443e0886721ba1c0448791c9053e0a8403a83990bae440412181a90ffa25ac2a487f302be095a0eccb8f0c26094431741a3968e3ecc0948a0102060d245c787f50c26528c06880f11ca21eec24490dd10c207c414f91c9220220040ac879b035e4af20acc61301a20e442e780f10f761f0486e88db054253341828b3a822f3a5416f8f6c8223075c7b341059e5a3f8479140f7a6f63cd204cc2cd0fc100ae2298ffa801f026407b8111293a0a44007810501320a4c14580f702223abc00b94bb1e1600ac08182b1155904466f5815908b50416272801681ef3abc148800f00320bfc04c8271105a527400c8b731e3a3d6c38e8f54801f026400b82910036003c1a684c30c12181407b8deb003219d4a35957d21d103dea4e801a813302640f6801681330a4404c83a709860eec00d8eaf04a50266757801705220a4c1458099003603dc9ea810505fe4c4c0c1841e820b0a4c1488eaf0eae1b1c62a943d26264b2420f40f787960a442d9841f262639447968a7f0a6e0234770409985263abc00b829106fe02642b385b30b5616bc27a82750e560b5c98982ff1bed026630080c9002e1e141488dc880c309d4022c0450982011400c8f571d1e026408880608133018c9c2817d020a53cc74783a7008a00641e5826d1e1600f404c91ef01ee42ac42087cf025e0b6c83641119d1e09947648105074e011400c83cb1eae09b479d80ed051e3c2c78e82db042a0c04181832d1dee452ca4c8f52820b013479640ed803237aa030c04d1e5a046ca7985b71bd6157479d4045808a3d6c08282711eae15ec0308e8f007a0e9ca79811712b216f404c806323de4e140be81a3033e28fc0e08f53258232fc088845f01d9045e08b827104da1c0a08bc1051d1e3d6c4b7883d119a09c47ab81171eb20aa4334871b20d9045ea798eaf147e154a082c105096a3d4a082c2931eb618ec9898f59020a09c47ab41059e760eec1d3839712b216646a488370c2a41ea030c061008b011479640619eb609c47ab857b1d1e0e9c08b896f107a20e4466879100c208247ad81051eb1045e138803d1bd6018c04c938523de068c27484e1033e1c0c2fb91ad0572240a082ce8f12de20ec46288ff1ea9018616f930f0d7e55aa026c4bd008b01340228abb1eb5013625f80451576013421590831d1e3d547a3857f0e32045c3fc4045851e0dc425e804d08562aec02284bf09ca09bc4c7847c808b01341b88175008a12f42158abb00c2041414480c703b22dcc1b48175080e11ec15d41d985262aec02684bd04e60dc42158105018e0a24324806102ea07642d5846704320844005854724260aea0ecc175097a002c15d81d907de09e4718871b1c5d09e638f871d1edd09ce2418e6883b309e426e83b321ce1d1a082c37109ce12fc026837102ea09cc55d842b097a018414984e509ba1e8c3ed8105018e121419b901f0cc63a6422781d907de3db2242c4851cd20fbc6ef448582521ddc193848307de16f46e98a3916964f6490b44839e461c7438f904084e712f413984bf08fb270417f901e84e72aec026842b097a0dc403082730c9101861368061097e26f417f901f0c9218b407684e3257d0dc655d804d08562efc14780c705260dc4144804500160aec7c2847b837e439c1d987bc88f3030c15343618afe0d8223bc87b0bc911ce938894705465292238c441087e1024248446580321b844d340d7806a424c2a880d688c3506c48c44498c522dba21ccde10c52378a21ac70712c910ce8ac843e820b04144f1443181a208c436a40e9875a20ec46288410f7220dc840857f0fbe189494d929d175a03a4907442f9de23cbc9b984f0885b3a447408e8d0d323a5a214c3272261109611c90a6880f5304a4b847f174d0ff62c0932e87f717d418e43dd897e1d5478742d9847a214a05ad3570169036616c80d887930a1c74043c589e23cdc38d8f34878323647b743bd905e15aa1d4d1031bbd0e962788f1f22963a1a1c6c2cd22910e162ac89d2844304d42ec822086d3374c1f78f2286c71294276436183ae1c640fb42d1a39e42da0f7c1ef14610aae273801680cf028403340398072391a13ecf0501bf3744155827d05a2037c1dd84bd04e212c40e240df84e23c44314804104e22dbc24d842b288e018c2b9931306c2037c7428e470266075c787436189ce15ca168c4b1097e12f413881c506c215cc168436189c2139c1388bbf01da4afc168cf110c52511c5b742bf859a521a155cdd102b23c4a13ecdd1097e234a01bc1d7006e4a7213cd0ed21fe525a119cbb713ae2ed413c8bae805b202c031802c83bf077c0d2817d26b1077e574809282af2df45c081a516ca101c0ef865b227e05a45be81a516fe055c5bb8b65080e1ddc34a8e1f299a235446888ed0baa35645a9832706ee4e8c9ac41df834a2dfc0ab8b7712c22b520d2c4e5012501ce01880732685055e26e809395aa53545be89c716f6255c4ad81a5145e01de30980d1072208d4a05810f27a231fc04f889b114e01cc03b90dd21f223a42e9808d02ae024c0d4865e82af18cc2a4914502ae1fda0d4c0d1035106965bd94d5092606920d4c1ad035225aa0d2cb7d15aa184c4e380d102fa08d44ab895b2816043c9e88c7f013e226c2bc90dd104e43e4474859b00a20694a6783ed16fe3cb41a28232834b174c04680310102) (ReplayFast.packedGroup 6 0x4d601980170e79004605381690982411c13a83b7097e042c064801b0b2204d40ed944d00220a5a09ac0a7098212fc00d8743019204d40a6cb731f5e3eaa09ac0a7098231e40b484bf0e8612d42728f9b00274a2c9d540118022004c1428260814f09b47578323026a0a5c13180c90276053474f814723de08e405391ed01250c8e137826d1d5e130425f87430e7a525c5b98f211e4a1c6482c423f8f963b020c8c0170066006a0a3cc7b0219032625f814704ce06440ce814302d21304273801701923e6c39e8b7316da145c54340c9828606740cd81910982139c274828f050e2a1c0648b7316da145c6d98f688193005c384912f1ace03240818e0f0786021c2208b64819309ac0644191828e066c89d4147833606740b48191028e1d0c00c8434828f066c0ce827509d206440859327275a139c0ce91970ed2066c0a383230922021c11f887c86471efc4f7916a832310ac9258019033a064419184e9264e4eb48cb87590ec22adc227837d0e6d113e92584e90032139c0a18b73033605f45b68a870a2e36cc4444323864648a2215c19b033a09d400c819d033605f40b481b7208e0b1c1488e65085510d60db82c707c22cf49dd82d31de510ae76281fc81934a9c064441f8912504220ec74309be3eea0ddc4e70cd904ce21f858d052d003e273800f08da002c25f8305002e12f423c873d0cce07b41a0833d02d220748b6838b2b7a16f43ce8ba6801f12f4007800b097e0c1402684e7096211e439e8401083a04cc53f8aaf08362d7a099c1331ca23ad48189027206600c40dd441d9c4e371c0994401880204cc1f78db888031cf42008a7f159216f4563430584de0c1220dc41b29a9101e1ed91f6829305240b4437186e207b21ddc3bb147d0f6e00b827908810f2e33f8783279a2daa1e0c0d1021d0eae00b847086ff0ddc0b44371aa3208ea1b4c48f235a37aa1a7c38102d106ce387816881f3038c2a4817f01f215ba0d8c38302d101ce10281b10366027c039810e819f06b43bc84810a2e1f74067432d9f0e54d2183d2a7097a4032182c01903d90c0e2488e7485f3391405b8ef914063bea17bc0ff0f1d0b6e1a08168827304e433242d7a8021a3425f8214858f516c78242bb892227bc51f42a98d0e05a2134c4bd04d109e62498a77092109a625f81ec84bf0be4823816884af053c0b4425393f622d207dc16902a64bd4128936d01f509461e08f1280cb1d2c0b4400f80ca003a11dc2f705aa05a2116c5ed0b2215d210ac2fb134e05a2108c2390e09082624884090925019e22f806683e3120491341ed9382076617f8168824709fc8f7411d870e157c00a88312b82415421a40cf819e047489c40cfa1ea227486c8235019e048c4a340cd8be207343c087ed0fd61eb43cd81d9249214f4066930a83b343d445090631136218411a80af187a35946b990870e0107362dc860f26c106ae13284ed04da4fba0bac22d1505057e0d786fc820b44d48cb8009225d03260d483af1e0902763e58ed08067077c04e86890cee19fc345865b09ce00cc3c2825f0e1205d4244860924da0064064826d068e4a9c1318301020a47dc0e6828f050e09ac0af8cc9024e330a0afc32702522dbc0b4919d16d22dc49c98a2c824f174c5d683fd11823ca44088ec28193027400c926d0c1205d433f868b09ce1e1412f8709024e43b47d7815f019106a641d88c51dae2eb478940c980321c2413a8f030e5a0a3c2d8826b0192173478289071e25057e0388e1b04fa3c0c9538e8500760a3c1438ed71c8e29149278f12824f027400c84e704be04a43048033091205d434486770cfe1a2c2368785024e01c413284dd1b8a0734147843f07f23464a5581ef1236460a093c09d003200cc244817509ba09d41ed8742820b137492e82c6813b077c019878502ea122404e80230c12544c1478a24813b05d404e860903510276a898033091205d4273878504be18241c1944d0d762892019c03303be05d48b8403383be18240ef84dd23d60844939817502be1e1412f84370882343c39d81450e7a46d404e8aab161e1bdc00c84c10f9203241e79385035607640938f231ba62dbc01981050756538483c83131d8107660ef927302ea11046878437013a1e1439d8aab23d608440a28b0f0e7a1bdc06483cf270a46d412f815f003231d487641ab9d0e135c87641a98f0a34146b384c50c9e34f20d1c21f0a9d057e3c2823b034656bc30487850a8e08440af8605069e0e0c7578871083e13f46e482ff05f21ce412d810b2279068ead786050c020d3c1c186091d5e130c3c2825f04e24b142a3820f293a10746f58b47262622b20afc269001d05665bf84e71476361c5c4815913a61f9c5b8415989ba2e4a079cb8f0c26528c068839101e61eec3e090dd11b60a8431884fb060e1ae459d40f3a94603443b3810281e33ecc0948b8f0c26528c06883911476288c492892102b21a5c3a881ab0e46418c40385f101e203cc05781a882b32e3c30994a3072228ec51186970a4101d603a8a85168d01d6500810322162e3c3fa8613294603440948fb302be0a7c13b8ce900ea02ac0ac81af148e2e6a0afc61301a2202486e87c111a21d9ca668a3a80eb528c7d981a3015a02bc5a3926d02522804081910b06ee0d245c787f50c2603441c890e7052e17bc00786c70912164c0f881d911b6)) (q (ReplayFast.packedGroup 6 0x12c40718e9904e2379478a8ed31dd603a47b140e3896209bc00c84bf03da0a4403e8ab3059a0134133827101c63c4c6f18e591da23a5c7748f6101d30234a5c40e384de006425f8271009a410c03e8ab3059a038c6d78dbd0166377a071c57f04e212fc026904304de006403e8ab3059a038c7238e371c86394c0da81850486174c1ce863b01fe1acc09783f526ee1f12071c57f04e212fc026904304de00640f6807d15660b3413380e307923a447498719118e4b72071c57f01663d747728243011a3c3c07f839d036a0614359812f15161f14762878a816715fc38c81d71406493c771407d897e0064137804d04ce09c41d38169032207b4821856904a20a1c03e83bb0aee3b7c1ee84b100fe15fc38c842d0bfa0b7c46086ef1e12423c723407f9d323b4c72d8f511ec60904028839b07e501f607183f504de006425f81ed050e06440b4825104e215a4026904304ce02cc03e82df1da6396c77580eb216e4d5c98e407d9cfe0f2471b805100fe42dc07583e50f623a2c3d3806b00fa05f43e640b382d201345958f151c8e3b5c07580b30e320f72071c26f032205a425f801904a209c4026904303da08542c485670b46038c1a4835706fa0d6c2fd88170f1238542a28a3f01e203a45228e471b063b5a078c7952a3d03a619a8fae81c716943cf85e6819303cc07840bf8cb2202a053c34d0f06541c1be885481172dbc4e28ad318fe2db2035c26704e20c2c7e3806b20f1009601287190e3e3c9a012cf210e363da200dd3d318362e82008c011097e006c00b802504f2124c063849108b2010c16c801b002e13040128011092612fc13c828f0e7a031c248845102d2067412f8f9b07424d92012c01b002e12fc0b48025011604340ce84c1014e45c439e88fd08363e6a053c0250116043400d84bf0332029a045c4bf0116009400d8017097e00440b484c1014e010c06480bf086e0f0c0ed823d00ce041a064c19925c5029e00b8068804b12fc00d80171052024a00dc033003612fc00880250a82150c05384dd03be031c8f68433078e284a053c01109ce137408683d5005712240ef40258066006c25f8025005601a622081de8057010c147801109ca13040b484e709ba04340ed87c907b20d1c2d78220804b12fc019801b1052077a008c0c902d200440a984c1097e009401581a5086900ae01280c90022054c14784bf04d60a442608e65096a0a1c0b4811b00560b1c0db8415075e20dc0348f011dd63d147b1808d167d01a61638e65075e105403482d31daa03a405b4069906e21ccac28e65021206a428a80a68057077c08d8011052203240a984c1097e09bc131802b00220a3c0648069052247b41fc84bf22e21304137859104c60c9c012812902362dbc071833f10b2137c88f93a909ca059c5168b731bde24540c487790a75038e064834721c200cc6d9402b828e3792012c0c900d212d425f84c10022054c1488287051e046c151810b0bb2038c3d0802b004a04ec711816f23da0794a3393a909220d1c0198a5107110796064848908a6001c0f4416f82d2124c544803309ca2a34119409d9e6a02747b5402580220a440648069097e13040b785910056038c2ec810b021a054c1478327004a09d48f68faf06ba4ea41c4840b048d05be01580c900d2176415184bf098200440a98291050e0a3c08d826704de04ec7d7802527f20d742e485c70da21b748f683890bc605ba09dcf151dae04ec782402b819200440a984bf00564eec0d2c26f0e8500ae008828f01920a440ef91ed02a612fc13584c11cca0a1c3a1826700560c040d28b3d00420f42015c0e3019201a435d92291c72442c01587b6804342ac41b87f1024e0f840108dca824f3b740938f3e834b399459e83d11db63cc4093c719024d038e00884bf011745c40ef4069819200440a98291050e0a3c08d81cb00d209bc13184c1097e1d0c04540b581d602d4aad408b84d6022c6d78de31bbe37946ea87df1b99022e7328327028e3b140a683af260207f442087b9011639041898e56811708c40e9959301c6022c7738ebb071e1f2a0a6cedb1e623cd4a288e4a828f3b4c79b8f6d28723dba034c4c1097e00441bd81cb0192054c1488287051e05a408d8e6504d601a478a80a70546344c31a8f0f1dae04ec0a38fb51cbe198c9274147827656847da413b9ba209ac78993bb01d2391a053c415058e14dc0468ed680d300441bd80c902a605a403480a71f5e4c9c6898434814f0324008849f00d2099c1bd81eb02a60a44143828f0b921b7405392290eda11bc431840d0349029e0b48435266501a600881eb03ca03240a9827500d21d0c24f813b014e47ba09ac8b12979029e7d795a709ca021c8b881a4802303240b4811b014e1304823810b097e00440388271031e099490a92ed032212d47cd89650a5e16448b4829704ee0a1428289bb0ada216c27686e90eea04d49fc92e11b121f3420c832d1432144450d413584fa3eac7888d0916e5004605381690982411c08580c9026a006c0088267029a08bc1448147051a39ac13f8856851b042c00d8267045e0a2482a828501921412117c297045e191ca34428584720a24146856d1285053606480a7098204d400d8169208e12fc08581db289a12d47cd829704c24d94272814d050a47b401294e2850b4cf4605844084c349d471c92db0cb9) (q (ReplayFast.packedGroup 6 0x22c4a47416f8db60a44220843f02de06842a184bb080e13b20b7c00909661b6c2e882eb0c9a4fac0d181f3077a404c22a80a10841059e18d864a822b0f6c22884d30a860454509415d887e09ec2104157a5c21f341e08d88812b02543a540d38922005c031805d04ca09b4138803f10f6196433e86a3161e4b9420582cb01a61ba4581875a828f040c44a87da803f12449ce92f502e6007c3d783630595051600a803300ea03220a1c4bd15660ecc0834141897a12c40e287db02821ac44e8414188fe1f8a09fd43b010a020c132866f164644d45f187610ed20bac02a8a81045904ee51c8b9113a2057411880c4825f1df430994f4825b2bb4086d3af255251cc497830e8213184c3be8391125e03445b98a8715062d42083c7211c1d03e643c83f9138a06f45b340c9971e328443587790dd60322069c01707b610fc351840b0619033e22a843e819b08ec32692f50922005c27681ab019a3974a008371084e15d431f8392819b124400b84ed1cba09e421f94010cf6115416540c5872203442a640bb97d205a205cc79702d102be2f885f3049e22a2056cd331be9027e34581688063120411a80d10c2654d404f8c7f065a043c9e8889f113615e4018881b21ba23a42cd805101021e943d690810fe222f494d91450b8a080ca318b9480e7145c056837300e502b6240878101a20e4428b91b900e6126429e889b035a02bc05680f9227101ce30980d1082e12646bf90f50be200c444d90dd05420a7c02891130f56020200ac1df002a01cc05c84dd15b102e656f89b115a611fc00a80b9142e01ec0ae80c50fa21f5c3ec887f017621444798ad70912139457085bd23e634842678d5907ee196c567849523060e9c2628151112a376a062c23100f650ba05dc0d3089902e605c8ae11362046c0398a1704622b7c00a803315c61de426e8ad315b216f403d847f109a424456b918303be361c244870f15b6298c28a902b04e243c205cc4e5002901ce273801595ba01cc570801506da041c1c38a63019e05a41be8ad113622b7c3c081ad03be04242408235002e2b4c2de88b30172227c44d8acf11da209c19e810504b2138456c91a1017607741a88adb018a099c1e180cd09223ad2066c443114a102475840bb95be2b744d8823500e62b84459889f11da16f408380cf02d212043c08ad923420b7c93c407389d22b744d88adf09021e0400a836d142e02ec571807306f60ddc53185870a2e44e4102910d15a502ee56e89b115be12043c0801506da005c02d80cf01de298c2c3848b0795005656e80150e1201cc066810d025a1674567834313622b7c240877b0176285c0ad868705fe2b4c08d807b1a4904b6066812d09d2285a096c16913622b7c24080ab03c2298c06381de823b1a9419f8e0f0b8219e2086cadd002a1c2403980cd021a04740fc859d002104763848073019a16740b48a630a2e0dd4790410d95ba0054086816901761dec4d88a17159e47f4569410d95ba005405d877b021a046c4d88a1708322b4a086cadd002a03341a18b2481772b7400a84e9019900a61a286872745005656e810d15a22b7c571834d019e2b840b48015159e02e4569401595c6005c56e834d002a033c09689b1023a298c56f814523a61cf433b868909020cf401481651c1e02ec1328a7f131613842808490825b2b7457180bb15ba2b8c1a68015025a298c23c8ad2825b04340558add15c6033c0b4834d15c2005456f89b1090208d4568801706de06b48bc85130e7a2b6c32d84e121862b6421482d4821b2b8c08680ab15ba0d3400a80170e7a1a2433b91d3025a2b3c19e816d00520c8457c91f4825b2b740678169069a2b8456f89b10d2e0cac56985bd293d043656e834d002a04342708ad8821b0d34067816915c22b7c4d88481046a54d41038617113e23b4569871323e60f8416e84f08213005408340cf8066005ca838109002903069e7816880e72b8c083807315be221c56886eb13621204499893714c60dcc06787dd0a2e46e450b8169113622741a2882721b2233c239865b221101ce4d88adf020e077c38794af0e1e05a45688937126654d444d88270396030419f8345159e285c039835281831c3c0b480c715a224dc49995351136209c11a81cb0dd604b450b807306a649bc1aa8acf054609dc3528e0f0b862fbc0698217041e1ccc56b840d0c3502ee1a680150212004200ac12f230604bc0b4810d13622b843bf8a1711d62b3c00a858723aa2b4a00ac033002e0e1c4b282630abe04748e9801501760304436412f870600cc00b950a821b26c42408ade82130424083834129dd04263458107819a2b8a079c0111d0903364d880cd15c103a633c9526819b2b7c0748235019a460c3898ad2819b0334384870f02ad03a6066823502862b7c24080e9019603cc567879d02d205040c9874881e7050c11b816d163e5482074c0c315a5032e065898b00e2043a066ca6315be145c24090f5113622740ef893715c2209c46781cd01e62b44066837715a616f421d95370e363c82066cae1090224dc28b81cd21ea226c413889d119e03cc5688933046a05a41ba91150cc61ca424380e90be61b9c06682af0e8a2b5a079c5170ef61bac1b98793027e316493887250cc2200a074cadf03e22b6a071c01103d901f600c804d01c6396c133801900fa0b3425f826f1566) (ReplayFast.packedGroup 6 0xe24840935081fb3d9c4718f4a81eb36bc72092771c95039e6e98ec106260eba05bc6111225012e0258e88814750d48349495261902766ef8ecd24ee3cc204dc21d042e026a040cf551ca2040474740379d8a02043d287a910861ecc9948f3f1d163b7401b8e4c8137441c1c44089a086378474a8ecf1dce395c7af824100a202341ce82f68097392c79895651db5000e13681690686000c02582f31272077a025c1690686000c025873d0112026c63a8b6f16e609cc554862901e9026e0b483430006012c39e8089066e385407e8743029e0bf40fc8c8f1272336c247837908ae24b2044c04d2975019e01a81630e321554ab9404b82d20d0c1c0800384c605a419382db02520cdc033804d254e02240018c752422026c17382f301ce196c0268c7516de00543098289254e05a405181a5226e0d945b98bd916e205ac37285f116ca03dc3148187072e3b3c77e86c30096167a04dc169009a31d41318221013a2dbc05195050135028e7558f22800702240b48067009a4a9c16d833704c6000c17382f3016e4f94188874301461a2c026850b05120054086828109660a742178edf07da0ff438f8dde816f0134285846d254e02ac0948169002a2a1c08880b71e4504461448129034a44dc0af8a2c816f13c46e98ec1075e01449d3883702fe07f2001c06705b61e84236808902d2013495383370b221cf407e93e506221d0c05b83b9051200540868349037e439c674817b1d46205426282e51fa61d2c39f842f1dbe0f3c2fe83fd1716230400193fb052903f639e8b73004b009407acf6f1e4a1c747b34089851e019e0b4808900ce0bc417980f51cb2378c6498f591e4a4f047ea40f582d2019c17982f10112098c07e92a718ea07c45b782070c5203d207ec4bd00cf02240b482db066e098c193900d00ce09ac63a81f324222dbc0f88397040e0ebc3148623106e3b24120859b069602c45b98033070604e2033c08900ce39646f18c931eb203ac4e2409b96de2dcc139871b03c1019e0b481110016022416d83370e7a02dc5b98aa5002a00040868a3d087a12fc55290d100ce0a5c39e82fd0e6203f42f582b70802084c0bd809a822302240b482e305de024472c8de319263d6474b80eb0222268206cce571bc23b3c7ab81611dcd02468218225046207a41f78448811305a416d833701120b9c17884bd03a20242051c20f1e65024614b81bd005604e2044c16905b60cdc1318327011202447b58e591bc633e49f28ed11e6a08ac7a780a31e4a0a5c96d8a8702724f0453e8c0a81474f9417182ef01b102460b4808905b60cdc04880a305ca06540e8c74304f20a5c01581bc832b1cf40ca40a38e7a06540518310832b00945b9409182d2022417182ef070609ac8068203044a53ac1f68b730256024432b81d11e01024638c80911df50226044800b0e7a065472c8f6f13463d9a0cac08902d2002c16d8337097e028e39e80b716e60054086829704ee38543d0816905fa028c0ed835f04a603f40ca8db9152d06561f3807b220639347a287b51d1503f66f086d300f626ba05bc71b267502260b4900d05b60cdc094826305c60bbc82180891cb23b447b780b71d2e3d9c31e80fd03ae4a540fb90f30f8a0a1c38a880d002a0654774408982d20e0c821846d01120894118822f15960a1c76f820513aa01ec51e4231a08637946de8daf1b9e0d846ef422f844a0f9c8818e4d1e8a3bcc1b08e8a844b395c74a8f6d1dfa0d847b24089a08611b45b7808916e62b2c2f88e6f039a081625881eb0256081403f8f68840b1c6417c8ecd169a18f4112408996de410c5b98bd91cde04ac0f58089039b379438c8dde82573a6438c8e9281132dbc31185f12422022432b8a8681133b1438c870b1e7e3b3477d8aa70732090431e859f01fa100c09582490a3a02249cd40e7839a3c9204ecf6b1e4a378c7ac8f6f040a3b4402880351ede3c94953816905fa3a5c151896f1082027498085530f9e1eb407390730daa4e5a06bc62901ad08869538f351baa3b0c7998f2d078a166c07b90b311720a24462931b1db508161728205016d05fe3f883971d0e3bbc760817f048a03f412a86fd20fa4a7a107ce951e463bf49c58f64840f395c6f08ecf16b63d5a0f9ce591bc63b440f98f5883e307c479642059b163d9a06ccf6b1cb2378c67c80d884073a247788e4b1e6e0d84798416b9e3a3bdc7478f2d1eb203f40b58f5483e72d6c79a41f19baa3b0c79985bf1c95036674b8f6f016e036479a41eba116396a0f4cef71ca23d6c7478f5906c23d520f2cf2309460e920f0c6291eb507765168a390b7a28ea0afc0ab0bba27145968b6b02b6057a0edc391132e282c51d8a390da64f04313861321f228f451188070e221a5c29441cd9e6a02dc74b938b1ecd06f69319180832b470c14d8299061103560ca94650342089c757800100ce1384598843c817b00041d985e321a22b2c2ba886501aa1ffa04bc09711f6117405e41b7871249d44ca41b5862a1e241c4835906b60af444c83d682470adc091409b8a8a2672011c29708ee008a023c047074e196405f852680470a5c17f885d01360d7c2f4825b239a008c1b841a9945a2dcc5a88b6d1c422a1a064ca01019106963458aec8347528c59b88b1171d067600c80e28333028c1769268831320ac8688753086e25fa0b9d4732552)))) (q (q (ReplayFast.packedGroup 6 0x508c1d482c50c6a003c87e40319b5e07344718dd8801f3b7c1f3807f2b423b72004c00b0006001414782cd002200bc18386db06f60a1c0e58009098a03d44889069013a4c32004c0050016016c14786db050e2dcc5b781cb0012098c0078f5b1eaa1c647ac400980060024002800b00b600c4258828f059a004401783070db60a1c5b98b6f0926108c03785f11cde04ac0e68263006e1c6403f4037945a3da47728f5d1e963b3408f863b055900c6272800b8012001400182cd064e0d1c131800b00620a3c143837b060e13b40bc86af1b0a244426d803704f231d201bc4ed0d5e05e4166837b1222136c1dc8011208600541c3878903960e9c5a784bd0b960ecc04b801d058202f47e0846d00de00dc30983f10146264c51e8c19140e264403b40a3839a0cbc51d813113a500de01b8ba680df3a5c7b38f611cb2230c7a74037839a07ac28190ad0cc63d42018c003000a00240058263051e0a1c166801113ea00cc183834724ca27fc64f81b91b5a00c425e85d10e86456c0f393588063137411c8327006200cc2368fc31926151c3ba8037174e11fc3148997140e32c44fc40379cde0fbc0e6403189ba0b340089043039647942e5806f07a612246498f551eb63b84a288e508017002400182cd04c60d1c002800b051e0a1c00884ed1b0a00c425e816f012500c627686af02f20dec48884db00220e1c3c484c5169e172c04b801d058202f45908db327563da2005c0030012098c002828f050e0b3400889f500660dec11c83470396295493289ff0372002c25e85d126da0c943ac815d16c9003e236843901b218a47688e5900a202d2005d043059a36cc51689c512a63a646f28e5b1dd6047c5c2400980120014061865316c900260028387000a138400180c309ce2db45b7817d064e005401889c4800b0014004834d001e000c166832700160c4427294c122da54040c5947080170014004834d00060b340054009800a003c00182cd068e098c0048079006e00cc11e84ed02f2361439e84bd0e86080463a84930922172c22c83cd1239026e2498c74806f000c007800504c601e401b801480f30b34008403780120c44166881d006e12f43a1914918ea11b43d0807904f202ac086407998ea13741e9854104f6077a01bc2cd298207d4ade807b0b7a28e2004c2cd068e0c045b7800925b235e401980fc80133c8c6e9823f09e1001600182cd0022003c0028003006e002404d870901de19fc4cb900d03fe04946de8e9700f20a3c20883c88137002419f8003059a0a1c1478009001e00dc11e8005013631d43a1929701464ea422b800681371b6c16683890692137c36f84b124ea026c1ac8a0f11ee4d941d4409ba61a54cca118f7315964ea49848443221d002601b8005001e000c1668327068e098c00a80af09da026c6c28743001254c204dc3a709da12c40bc86af09b60ee404d861301c20fc45d0897713a625cc03b8a3a8137026ca418b9f1472062c4e840af851e0b341318347047a02e40248743015e13b205cc2cd04c60d1c11e8b4f09da12c41da81790d5e136c057c1b51b0900de002800f00060a3c143826309ca0b340198389068e00dc63a874309ba1e842a0875313ca3af413d9358806f0b341a38301002a00cc1c4834906da00dc05780b913aa2ea451e892f174d02e6331809b02b22a544e98a3b173611fc068807b024a06bc28a84ca8137140c04d8dbc815f3db46f28f6f1da6396c77591450ba641ac889409b94ba0494562400581362dbc0078003015e001419f81ff145a2cb45b680e12761001604d86b3001e000c1938b7304c60cfc0028014815f139404d400596de184c9088779059a152c516894f165a254c74b8e951cfe056c00280ae8137003c04d801516de28b44e2894f12a62db407080768137000c166800f04c60a3c143809b0a96040204dc033059a00dc16680330a9636cc74c40378b1e026a007c003059a0044007400ba92e002c2788dd3254e00d406a400f801e00dc00192a70a1613a427084e70342039c3a18c7503760c449f2833d0926124422c875308a220bc05c87090e7a10fc10682890222486205cc667059a253440e916d071602e43b285bd0f3a42f490c40e780060b345b7826301ce35e407ec015138a253c4a987e916d9035613180e6801f00dc001800b09d212f4007873d25b100de00182cd002200da044c38924ea4d92025c0fd1ca900de19e834504c6000c16684e7051e0a1c02581fb006e13140b78493010100de1669465105e07ec273817d064e12f406a8e39201a00dc552849108aa0ea49b2870906fa10b41628635153a4ecc76f85fd11822324842825d2b0656ca01bc2cd03f6410c543808902720df41619429088600dc1df4139950e2dcc5b6943716e1012e273828f04c605f409c804b029f31d413c87428147142c0018d07014504e62738003059a013425e9533201a41a404884930922108c221930911c60a1c384930d07120d24477404b80060b3408082870095028e147828701450206a6a808082233b7c1fe406f93fe327c037821081eb053479b409da3e254ca025c26b254e027407a84b71baa3ccc79a804b1de23b0c12e82a500a21fdc888410d803645b416794c081cf3c8c07384f082034a9c8218dbd1cfe3a5c74a8e371d120c4c1d640a3859a54cca1a9069261a028c1d68709106e) (q (ReplayFast.packedGroup 6 0x85414384e107b2007404b8b1b06fa465c00d869103ee225c1f590ab147e20ec2498451118a0eac76f85f907fa184ca6b8b970991012e3b593ba808b000c002804504ea012c03381c70159012e001804509ce262c002828f04ea064427087c90e862a9425e84b1202e124c24883dd0112108c222404589ce0054001803b96de07d45b6400582920012014cf111ba20f9c783400f9e263c5438c8f0e800b00140148003000a076404f800f01060994042804b000600140ec823b00320aac0c9819f09ce00ec04080cb008a03d409a957700aa1da404380ec808b000c11d8787011e48b40228c208197048c0bf8296811f1e1ca4792a9019651ca040c003000a076400c800f04ca139c01d80830102043407a80e915d9020600182a7010100ee0cf8193047619341558f231e4a13c47438ec10076023c78e849101c20f7c78c953f08b2232c10d8b0681c30aac0be84b303c9035e1ef8f18808b124ca6a80448103000c5b9810316da2a1c28b8f0e801f000c00281d9013e000c0a8804b000a076400c82ab254e09d40be84e109661f243a181e515da0434007404b8006001425e81d8800b13a4002402d87b609e4040400583620dfc1a7828f052205f400184e7000a01c4138808504ca020c02580ab226a035c25e819f03261e2427084b301c20f546dd892304f2206401640e181da124c1d593651e623d941ef8f3e81af02ac0f0404b800a0994042827109ce0a1c1488003009604fc07a81352aee12c43b480e100b319640e2404b85220014138900d00060854041819f0362139c3c4837f051e0a1c00a839102fa4acc0258597000e016406b84e107aa36ec15c892c81af082c06b86bf02560f7c74581c11e7904ae74481c11e5d035e7998e95203a3d7a02cc597201a3c447428f131e2a3b5c7828e471e1a10140e040078b2e001a025c003042a0dfc95980050106099404282710362139c3c4837f069e0a3c143829109c2016424984910096092c4914059800603840e2404ba01a124c24884230496110c037936500963b7c0f5812b04463cfc7b28ecd1eba3da473c83990b32090402c935a800b0a3c143829102fa000c8948005003202ac2778d61097a4a9c0248743001e06fc259816d02be0964738898d23de104c5b240058006262c0d884e700360d3c1bf828f050e0a4400a817d000a01f413380491cca035c18080f5026a1da40b081f703f250440fd81f301c20e447968ee11d1e3d6c72881f11d9107ee22883311042208c842883f19463cd4725839f1e5507e643e80871ce907de1c88e851e263c5476b8f051d7e391c0f8d1f105362c64292878c82c3006c1c88b6f16e62a1c309852516a1035e002800306fe01f4054c1950429003e081800e800b000c10a898b225206c4273878906fe0d3c14782870522005413a80050092164406b831b02ce05842f180a881af410c1c892cb0e86001e0818006800b09d410a912903e2096c06b800483eb22c44e2400593161384258924d03ea038400241f5892612449fe82ca83e34acc96581e9154a0ea4249849103df46549b241e98206079e5228a8683c3040c7428eed106a09f2001ceaf04de000a0ccc95f0331076e7428f131e0a3b5c0278e4683a3374c793935f09e101fe0898cad00fd06de15f82d480cf0b34033405b859a016a0b4c2cd036d02261668088816f0b3405b4123824605a2011c02302d106960d28168833b0b340ce4199833205a20b3c16702d1025604a816881d303a40b440f1859a03c20c8c2cd03210736166826082af0b340ab40f3859a03ca071c2cd01c500a6014816881a7034c0b44143828605a2066c0cd02d1051e0a38168827f04fc0b441bf85ae05a207dc2cd01f506f616683a281bb03740b441bb859a0cd20dcc2cd03dd06d6a858168835f18640b4414b829605a20d0d42702d1054e1668152832b0ffc0b4418b911a05a20c3c87b02d1061616686ec82ff12840b4417b965205a20bbc17702d105e623a816882e355d40b4416faa0e05a209bc13702d105ae166831882c3143c0b4415f942a05a20aec2cd25fd056e1668fae82b30bec0b441518e9205a209ed40102d104e6a0f8168826b0ce40b44131859a283a08fc33b02d104463628168821b25540b44101859a4b8207ec36702d103d65f1816881df52ec0b440e7859a4fa206cc64b02d1035ea1d816881ab4ffc0b440c3859a4faa05ec2b502d102e61598168816b0ac40b440af8d1a05a2055c2eb02d1028e1748168813b04f40b4409b82a205a204bc2cd0591024617a816880ff2e3c43494a280ef1d3c6e94067897a038a02dd479026a52aa01bcdd11e223c4c76b8e4727123c2c2bc82d0804f36bc72b8e5901ae392a008cdd11e263c5478280671e1d003e6e88f070ee23c12005c00b030a009c74a400b9bc21afc6f240079e223c4c76b8f151c8e3a1478284050aa500161708dda800709b40018005000e002c00782cd002207e4266804d0135003e0198311059a004421284cd2239002e00182cd0022001c00284cd16c90026272805b16de03f44a540078012002c272828f029e000c00584e5051e1b6c16680110012003c6498aa50122024c21e90d1000d003e2588003000a002c27284df051e0b34008802f06f60a1c18386db00121acc0e584930922108c221806f04c60cfc018800f0ea6001c0b8400f859a) (ReplayFast.packedGroup 6 0x1e4821827525963c447838579073224140298a450319008e49a832911620402009c02500460094352801d000600c401c8003000a259400e84bd096231e400983dc807312f425894e902d20f72018c01b000609d412d801d0062005c147809300f2000c1d5882913fe10fc2488bef08161a0c2464031851e006c00e80790092000c13a825b004a1a947078287000a08f400b86a500f253a484e85c1038647bc1b580310dae1a0c2f1843f16c900c663c95a7134e08b4050816a804b007403c801b0006009403e801900d6012a012c003003a006c13a802500f2000c64b8743154a12f424995a701b5009600d800304ea00743528c9729d21d0c552909d097a124c24885c12b4e0ed405f401d803a009400b816f003a0db4147837f069e0aa40188005000612fc0224031950e2dbc5b98779002e00c408d8b6508820eac5b6846d132a2d8489c4031800a000c02240238b6e022a00ec01702de006c0028113002a000c00e85b700fa006401181ed04be00c40c5860d00720f4459e909700861c6c5d189d52a02535c068910d14bd010e6e984f107c23c6201cc18b04be07b40bc882b021617242e3807d002e08f40cc82970086137c0c440318da201f40358e0f017a39d403286bd092218740434023803a006400b807d1cca17242e386b300360a3c143826b03be008c01783d1167a39d4248809d01361ebc16586350cd6239c41f83b11db65684798402f80fa0f6a011c01d00fa000c00d802306fe0064054402384ce17242e3807d1f8e245c035821f017a39d418182cb0925007600d8017000609d400e802f25961d0c552804d0176124401181870216011a017c01b003a0c44001801702de00540bb817902e5007e0188de2803b006c0018275002e05bc1a7801d25961d0c55284930922108c0c3846b0752086425881ee803b006c001801d097e107200ec003003609d408f95a718f2096c143801702b202f405c801d192e2a9424980dd0cb1007663a87431aba08b200dc02f003a001497a80030356006c00e8003000a00bc0d58017036a007c5b98103005b3c4c781871f1e1d007e002802f003a000c1348271002e04f4276802d007e063c98984b510b637ac2b2801f092500b6002802f003a000c1348271002e04f427681ab04ca4bd411d81ed06e25264016803d05124e1418b80630ec21da43cc8deb24a60334141402d80060014017801d04d206ac1388071002e005414b80ef04ee00b403f8d18805f00740028265000600e40178025869a2dcc00b82a9004900e69ce92f5002e01e4071823b037a1b3c25e82bf22aa00f4259829706be077c0e68054805f0074002939d04e24bd40018269055207b409b93131bd6034c249401d803a06c4017834f06fe0a1c1478265000a09c40388017002a0e4400181ab01923c4c13e8e471dae3afc78883970afa00e4855808d0486174ca64859b05320a6c41b91cb07fa043c0588ba0805f001400e834f047a0dfc147939d25ea00bc02b85ff097e07241d58b6480af00bc00e81b1069e0dfc0028003055201160ac82a3035100be002801d069e08f41bf939d04e24bd4001802f096a4c4c2ff8091097e072463c8deb0412141a017c66d005e001400e837f04e24bd400184df0552056434281392566159c926804500820162022c37f032900be147802f0d6600741438005273a09941388071002e00541c8800306021a9406c8fc7122e06bc020815501564a9c3718775008a3c4c13e8e471dae3a1475f8f111e2a0e5c85582430ba602348f8878d0b360a6414d8b19106e1fbc8e5863702e901161388017051e00741a7828704ca011401693c4808b005c95380ab008a020c7998ec31db6166c02b90a8810742ac50894c91072154497b8ee681030f2471b8e891d32174c8f8878d0fbe483c1fe4045802e4a9c02283b11e663b6c79b80f71e5a16ec24983ab21d63cbc2238394808b21044128332803b01140028153050e0a3c1388071002e000c0d5801d20ae3c4c13e80f31c8e3b5c2318f1123e253242de8125147501160028153050e0a3c1328071002e00540018081008a072c1bd80fb0106055c13e8e4723e23b5a041c28f000627fc7e3408184ca00141388017000619fc2538685014e269a022c28f000a054c0178287273a09941388071002e0054001909d069201140ab86a51c1e245c9ef835b254e077c1d5805504a2225c85588372102020416f8e5b0f1a3baa040c3c9253638da02ac90b10b9011600b8044800b13a4002401b80f2006a002c4e700090116789827d1c8e1e3476b401b836e038a002c005003601c400ec01516de2db41e089c4800b139c00e801b010a099400a808304e201c40028003033e011411d81ed00ce020402a815d057e3c4468c827d28520fa422c8f0a810307b40c881650ec2474c25988450eba0a9c49d8562808b007400d808504ca0054041827100e200140c88003051e01141d384bd01be269c08b8055096205943b08651108a030c8bf83dd020a24ea022c28f0036099400a827100e200140c88003008a01547888d1904fa0fa413c8f0a80ab2fac0c283c101cd01160c9819f032244d40b295770ca237ac05b8493019e124200ec19b0037001403c80050006139c02285b700fa0c1400c93270a16005413382150ad203c4114803b0096169c0018005057606441478e6504a2))) (q (ReplayFast.packedGroup 6 0x2bb47918f1f1e4e31a431d8d6c801b0024019800116e6000c14880910146003c18e8102800f006c132800504e201c4004803300022dcc0018007001a00f41499385005a004c0a3806080270a4c00181ed000202bc0128b64801b0304009810304fa3c447818e471d0a15f4006401383da08ec05a81a5096613c47438f1f2b22247a003c01b04ca0014138800100120054001828f050e0a441a780070156004c8b88b64802711b40ef848903d204a405780f8800f00141a7812900120a3c148837f050e006c132827125ea01c400080150722000c2c88215000e2d9405e843f1a7a1104207846d22be2a1c4e28b5102aa06b40624001802e004c0018067002601f400180050012005c00d801d04ea12f403c804d03220a1c00f8029006e18ac000401f8ad24f9ca5481170b7a01ec51d401d80f212f44d3804d03220e9c038939d00824f7c13e805d00be06ec82b8bbb0ae2150c05b40178026000c1348013097e004c03e8003002e007c01484bd05220a1c02684b103be01f41d48aa52086108c037801d0042396c71b8e5729da394a010c02107ce3db40598e9480433cf479c8a5b1d15007600e8dae803f004c00b807d000609d40c18008803b37646de8a5b1bb9005e009800304d2000c00280150012004c13284e527be017c02e83a700e209f42b98041273a4bd403e803306fe0d3c06480d907f612c43b0876901ca005c2348140802f150c11381c90aee141a009c0170012000c00e8013033a008a009c01b003a005c03c81910012001400182870026006402580390376415c04c841f1775004e13a874318ea004c7c584890131007600b8079001200cc002800325ea09c400d801d01c606f43ae838d084a137495f8d19005e4f9c2de917a803b006c132800504e201c400b80790322002400a8003051e0a1c00f81bb27ce52a482b8099003a184c06893ef087e37ac1fc84890372112c430806d07090076001905701324fbc6e29170802f002400a80050006006c00e80210066137400b8019060a12d412f8257006204b405a807527763c1478a8f0f1e1a2514a46863b02c63c4a018cdd309e23c847938f1f07c200d431d8f1902c6251479240218006002400e828f0522008c00c828700423c147238ed71e263c543ef8f0e804300c425a80a30522000c00280150012006c00e828f069e008c00c8e6504ce09ac1bf8287006603241808197167a0f4401081271d863cbc4078ef08063000c004801b003a0a441a7802300320dfc1438159054600c401ccf051d0a3b5c7898f15001e2c62018c0090522000c0028015051e008c00c8e6504ce04a413582870066032418081df088210fc2628115167a0f4401080811c9605340eb8f308047137400b401d8036002400a8005000609c400e8023262634646f5846d005e00cc12b84c1028a05c4096402f89e2035c7914023803a00141388071000607b4011827d1a323c447818e8500c612cc2be93851e1a391c07f81d5253d008e001801d0476001413892f5003600240198015005e02d4011828b052603bc09684f11c923b647919591011a1c5a017c07506e1008e001801d03da196c132800504e24bd4038801b0012005426e813d00464e140318deb08da150c32081a7004a4b14212837120961a4409d812f16fd009623682890012001400184cd084e041c0a24023800600740f684b3001213741388297004611046f581e312120da2011c0090266077a00ec005273a0994138801b001200cc00a800306fe0d3c00e803f01464c4c1fd80c91a3100761488287051e01c4001801d003f09f47238ed71e2629148f8401d85220a3c034800306fe0054002801b069e002401980c909ba04a4148828f04ca09c4038846d0a82150c0ef827b087e37141fc8385003a196c055831f0d2204bc4e8891b170d007614893c5051e165c143800302b2082c15186bf01023ccc7738e6f1631006e2728008802f09d43e48742801300240018015003600ea004c009003600540028003003a005c033819d00b6004a00bc01d0012006c00a800500060a3c143801f00fa005c03c805b097a410c1288e471dae40340078b26803f005c276807900b63c4c9dd8f050026391c76b9353264e0c2c3c689a7069235ba00ec003003a09a400e8009003600540028003003e0c1400c801709da12d418581a31e2637447828f151e1a3e0c787401f802e09d4188874318ea1f249658493034206d40d9812c803b006c001801d00fa09d40d8834f051e002400a8005003e068c9658028803f000c0028009097a12fc0ac801700fa403425884ed003609d412c825b017202f45a7925f01aa0ed4221863f0f860f8c2119365003e3c3c7b48f651eba1dcc749401d800a0a3c004801b002a000c00e84ed0616068c0ef802f2775007600b828f0036053a009cdd11e220fb47824009803600540028003003a004c1a6819d01c609d425e802500464b2c781874300124b62012c079033a09d41a68025006200e4063811d092653544a58f1c807325a4071403196e62dbc08992d9150e13c47438b17072e14b44cc892900e5009607184bd033a325c3a14013803a01e4359801b002e00541c8800500060a3c143801300463c4c6e880f31c8e3b5c04680250b6e01f400c84651e0a39940988919009e17ec78593bb08ae0aea012ced71c8e03cc6e880171e26) (q (ReplayFast.packedGroup 4 0x2dc45168013165a50b408886970e1a1682009c4c102e1001e008800d0036001c12b80010206000c00284c102e200545b78009006604a45768a2d1ba613c479381810b06004c1338ec1096a014478f93010c76074435b81088027040c0b88aed1ba613c401a8f270ff63c8a008c00d000e0004001829101220044002834f025200241478291001a028c1bf801b00022dbc01980150006040c5b2881f00ca02548f6846d0a8602840528013138a089c1268155063e28b45b886910211003600d80010012000c006823b060a0a8c00c8f051e223c0c742857d003a072c4c48c83229e3c3200ec0031d0a00240198001002a00145768b7103ba043454381cf138a10c45964019800e000c00d800d060a09d411d8001001200cc0028103021a006411c814b02f6059a00ccaed00ee28b2006c01b000e000400480150722000c1478287052200342db801903b6374200cd32704ce00642db8b6f00662dcc3bc810316ca03d469e8441087e361c23683f9138a04645b34017948a074a006c007000609d4126800116de0a3c1488009001a0054009cb65088210fc01583f92a462d9a006d2a7004e03dc21c80eb08c1001e004803300022dcc001807104e2099400d8007031e4bb4989800d002609f4788802d0afa0482009c10301fa4fc49c684b504ae) (ReplayFast.packedGroup 3 0x1c0c88009006600045b980050006002c00d815b0059002e0038191001200cc0008b73000a000c005801b097a056c007400b850e0a3c00380790322000400280030036056c7828e471dae3c4c0468581002d001e003800304d2001c25f834f000e0134000800303ce001c25e80010036040c003807d000a000c10a8a2d017a00340058b70801b077c000801b0206001c0208005273a000c13291550d5a4f7c02e8573052201f406a81430596108c0a04007802a00045b78613001200cc1c880050006006c0068011000e3c0c12b811b16de2dcc3bc812915da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35922 : (runProg 6 (evenMask 217) (s35922,get4 s35922 0) p35922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h82 h84 h86 h88 h100 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7740,(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R Z4900 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R Z5835 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2788 86),Z6829,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z165 u20 20),Z3719,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),(R Z5124 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨Z3004,(R (R Z7038 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z421 1),Z3878,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R (R Z5541 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2338,(R (R Z6230 u18 18) u82 82),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z573,(R Z4574 u100 100),Z573,Z573⟩,⟨(R u86 Z1543 86),(R (R (R Z5724 u32 32) u38 38) u96 96),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2547 49),(R Z6615 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z7423,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7795,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4976 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z5922,Z1923,Z1923⟩,⟨(R (R Z2855 u87 87) u120 120),Z6860,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z5154 u100 100) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),Z6144,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7114 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z465,(R (R Z4077 u32 32) u96 96),Z465,Z465⟩,⟨Z1390,(R Z5581 u120 120),Z1390,Z1390⟩,⟨(R (R Z2374 u38 38) u42 42),Z6328,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3198,(R (R (R Z7244 u18 18) u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4758 u72 72) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5748 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3342,Z7634,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7852,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5015 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u110 110),Z5994,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u49 Z2929 49),(R (R Z6901 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3810,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1277,(R Z5187 u120 120),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6186 u18 18) u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7177 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z497,(R Z4409 u120 120),Z497,Z497⟩,⟨(R u84 Z1434 84),(R Z5611 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2497 108),Z6492,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3232 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4836 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R Z5766 u100 100),Z1786,Z1786⟩,⟨(R Z2669 u20 20),Z6738,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,Z7660,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z969 u87 87),(R Z5089 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2022,(R (R Z6036 u18 18) u82 82),Z2022,Z2022⟩,⟨Z2976,Z6975,Z2976,Z2976⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3843,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1307,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6208 u18 18) u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),(R (R Z7195 u18 18) u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4524 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1492,(R Z5667 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6559,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,(R (R Z4866 u72 72) u100 100),Z697,Z697⟩,⟨Z1822,(R Z5803 u38 38),Z1822,Z1822⟩,⟨(R u113 Z2733 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7695,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,Z7751,(R u1 Z8 1)⟩,⟨(R u15 Z737 15),Z4907,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1899,Z5856,Z1899,Z1899⟩,⟨(R u86 Z2799 86),Z6836,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5139 u32 32) u38 38) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2058,Z6098,Z2058,Z2058⟩,⟨(R u106 Z3008 106),(R (R Z7043 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z5547 u100 100),Z1355,Z1355⟩,⟨(R Z2343 u110 110),Z6264,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,(R (R Z7230 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z588 u44 44),Z4636,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1549 u96 96),(R (R Z5730 u32 32) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),Z6628,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7449 u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7822,(R u65 Z31 65)⟩,⟨Z758,Z4989,Z758,Z758⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨Z2871,(R Z6870 u110 110),Z2871,Z2871⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨Z1241,(R Z5160 u38 38),Z1241,Z1241⟩,⟨(R u106 Z2115 106),Z6159,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),Z7130,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,(R Z4081 u100 100),Z480,Z480⟩,⟨Z1397,(R Z5595 u120 120),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6426,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R (R Z7248 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z619 15),(R Z4764 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5752 u32 32) u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),(R Z6700 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z7640,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3647,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5031,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1999,Z6007,Z1999,Z1999⟩,⟨(R u113 Z2943 113),(R (R Z6906 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3816,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1286,Z5192,Z1286,Z1286⟩,⟨Z2203,(R (R Z6192 u18 18) u82 82),Z2203,Z2203⟩,⟨(R Z3096 u44 44),(R (R Z7181 u18 18) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4458 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1447,Z5628,Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6508,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,(R (R (R Z4851 u32 32) u72 72) u96 96),Z669,Z669⟩,⟨Z1791,(R Z5779 u100 100),Z1791,Z1791⟩,⟨(R u84 Z2688 84),Z6745,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3415,Z7672,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),(R (R Z5104 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2028,Z6056,Z2028,Z2028⟩,⟨(R Z2988 u42 42),Z6989,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z364,Z3854,Z364,Z364⟩,⟨Z1320,Z5509,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6212 u18 18) u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7200 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4536 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1497,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6578,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R (R (R Z4873 u38 38) u72 72) u120 120),Z708,Z708⟩,⟨Z1830,(R (R Z5808 u38 38) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2744 113),Z6783,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,Z7712,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R Z7765 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4917,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,Z5865,Z1906,Z1906⟩,⟨(R u63 Z2814 63),Z6845,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3745,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5144 u32 32) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6107,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3018,(R (R Z7047 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5553 u38 38),Z1366,Z1366⟩,⟨Z2351,(R Z6279 u110 110),Z2351,Z2351⟩,⟨Z3186,(R (R Z7235 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u108 Z595 108),Z4729,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5740 u32 32) u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),Z6648,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,(R Z7464 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7830,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z5004 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1963,(R (R Z5963 u18 18) u82 82),Z1963,Z1963⟩,⟨(R Z2884 u24 24),(R Z6880 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3773,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1262,(R Z5164 u38 38),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6170 u18 18) u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3068,Z7149,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u42 42),(R Z4149 u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5600 u32 32) u96 96),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6464,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5757 u38 38) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6720,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,Z7645,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5035,Z936,Z936⟩,⟨Z2004,Z6019,Z2004,Z2004⟩,⟨(R u113 Z2953 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1291,Z1291⟩,⟨(R Z2214 u44 44),(R (R Z6198 u18 18) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R (R Z7186 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1468,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1468,Z1468⟩,⟨(R u49 Z2514 49),Z6522,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z682,(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),Z682,Z682⟩,⟨Z1811,(R Z5784 u100 100),Z1811,Z1811⟩,⟨(R u49 Z2706 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,Z7686,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3692,Z141,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5111,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2036,Z6070,Z2036,Z2036⟩,⟨Z2992,Z6998,Z2992,Z2992⟩⟩,⟨⟨(R Z377 u24 24),Z3862,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1327,(R (R (R Z5532 u32 32) u96 96) u100 100),Z1327,Z1327⟩,⟨Z2300,(R (R (R Z6220 u18 18) u82 82) u110 110),Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z6587 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z7332,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4881 u72 72),Z718,Z718⟩,⟨(R Z1839 u44 44),(R Z5813 u38 38),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2755,(R Z6814 u110 110),Z2755,Z2755⟩,⟨Z3498,Z7717,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7779,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4961 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,Z5871,Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6853,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z5148 u38 38) u100 100),Z1141,Z1141⟩,⟨Z2099,Z6135,Z2099,Z2099⟩,⟨(R u63 Z3030 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,(R (R Z4010 u72 72) u100 100),Z455,Z455⟩,⟨Z1381,(R Z5558 u38 38),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),Z6292,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,(R (R Z7239 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4741 u72 72) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6663,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z7578,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7840,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1972 u110 110),Z5986,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2917 49),Z6889,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3795,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1268,Z5181,Z1268,Z1268⟩,⟨(R u106 Z2171 106),(R (R Z6175 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3080,(R Z7168 u110 110),Z3080,Z3080⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1423,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1423,Z1423⟩,⟨(R Z2475 u44 44),(R Z6479 u110 110),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3226 u110 110),(R (R Z7257 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4817 u38 38) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z5762 u100 100),Z1765,Z1765⟩,⟨Z2652,(R Z6727 u110 110),Z2652,Z2652⟩,⟨Z3380,Z7653,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),Z5050,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2010,Z6031,Z2010,Z2010⟩,⟨Z2961,(R (R Z6915 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1298,Z1298⟩,⟨Z2235,(R (R Z6203 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u108 Z3111 108),(R (R Z7191 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4518 u32 32) u38 38) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6539,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R (R Z7276 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R (R Z4860 u72 72) u100 100),Z690,Z690⟩,⟨(R Z1815 u100 100),(R Z5788 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2724,(R (R Z6756 u18 18) u82 82),Z2724,Z2724⟩,⟨Z3437,Z7690,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z156,Z3703,Z156,Z156⟩,⟨Z1038,(R (R Z5116 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2040,Z6079,Z2040,Z2040⟩,⟨Z2998,Z7021,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1336 u82 82),(R (R Z5537 u32 32) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2312,(R (R Z6225 u18 18) u82 82),Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4548 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1532,(R (R (R Z5720 u32 32) u38 38) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2542 49),Z6600,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7363,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4893 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R (R Z2776 u22 22) u38 38),Z6822,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3506,Z7731,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z7744 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z4901 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R Z5836 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2789 86),Z6830,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u84 Z175 84),Z3721,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1059 86),Z5125,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2051 u38 38),Z6091,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u106 Z3005 106),(R (R Z7040 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1343,(R (R Z5542 u38 38) u100 100),Z1343,Z1343⟩,⟨Z2339,(R (R Z6231 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z7227 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,(R (R Z4578 u100 100) u120 120),Z576,Z576⟩,⟨(R u86 Z1544 86),(R (R Z5726 u32 32) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2549 49),Z6622,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7427,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7800,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R (R Z4980 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1951,Z5930,Z1951,Z1951⟩,⟨Z2860,Z6863,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5155 u100 100),Z1235,Z1235⟩,⟨(R u106 Z2110 106),Z6147,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),Z7121,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z470,(R (R Z4078 u32 32) u96 96),Z470,Z470⟩,⟨Z1392,(R Z5585 u120 120),Z1392,Z1392⟩,⟨Z2401,Z6343,Z2401,Z2401⟩,⟨Z3199,(R (R Z7245 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4759 u38 38) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5749 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6690 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3345,Z7636,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5017 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R (R Z6902 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z291,Z3811,Z291,Z291⟩,⟨Z1282,Z5188,Z1282,Z1282⟩,⟨(R u106 Z2182 106),(R (R Z6188 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,(R (R Z7178 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z498 106),(R Z4411 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1435 84),(R (R Z5614 u100 100) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2498 108),Z6495,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3233 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z5767 u100 100),Z1787,Z1787⟩,⟨(R Z2670 u20 20),Z6739,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3399,Z7667,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2024,Z6042,Z2024,Z2024⟩,⟨Z2978,(R Z6978 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z354,Z3845,Z354,Z354⟩,⟨Z1315,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1315,Z1315⟩,⟨(R u108 Z2275 108),(R (R Z6209 u18 18) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3119,(R (R Z7196 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4530 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1494,(R Z5670 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4867 u72 72) u100 100),Z702,Z702⟩,⟨Z1824,(R (R Z5804 u38 38) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,Z7698,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R Z7755 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R (R Z4910 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,(R Z5860 u120 120),Z1900,Z1900⟩,⟨(R Z2800 u120 120),Z6838,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5140 u32 32) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z6102 u18 18) u82 82),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u106 Z3010 106),(R (R Z7044 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5548 u100 100) u120 120),Z1356,Z1356⟩,⟨(R Z2344 u110 110),Z6267,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3182,(R (R Z7231 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z590 u44 44),(R Z4638 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1553,(R (R Z5731 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2572 113),Z6632,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z7450,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7827 u110 110),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R (R Z4991 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,Z5959,Z1957,Z1957⟩,⟨Z2880,Z6872,Z2880,Z2880⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1254,(R Z5161 u38 38),Z1254,Z1254⟩,⟨(R u106 Z2116 106),Z6163,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R Z7133 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4110 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,Z5596,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6450,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R (R Z7249 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4765 u72 72) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5753 u38 38) u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6703,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7641,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z5032,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z6008,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z6907 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1287,(R Z5419 u87 87),Z1287,Z1287⟩,⟨Z2204,(R (R Z6194 u18 18) u82 82),Z2204,Z2204⟩,⟨(R Z3097 u44 44),(R (R Z7182 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z502,(R (R Z4470 u32 32) u96 96),Z502,Z502⟩,⟨Z1452,(R Z5640 u120 120),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6511,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R (R (R Z4853 u32 32) u72 72) u96 96),Z671,Z671⟩,⟨Z1808,(R Z5781 u100 100),Z1808,Z1808⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6748 u18 18) u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3417,(R Z7682 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),(R Z5105 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2029,Z6059,Z2029,Z2029⟩,⟨(R Z2989 u42 42),Z6991,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z366,Z3858,Z366,Z366⟩,⟨Z1321,(R (R Z5510 u32 32) u96 96),Z1321,Z1321⟩,⟨(R u108 Z2287 108),(R (R (R Z6217 u18 18) u82 82) u110 110),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),(R (R Z7201 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4538 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1499,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,(R Z4878 u72 72),Z709,Z709⟩,⟨Z1831,(R Z5810 u38 38),Z1831,Z1831⟩,⟨(R u113 Z2745 113),Z6784,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,(R Z7714 u110 110),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z7766,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),(R Z4918 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1907,(R Z5867 u120 120),Z1907,Z1907⟩,⟨(R u63 Z2815 63),Z6846,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3746,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6112,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u63 Z3019 63),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3931 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5554 u38 38),Z1369,Z1369⟩,⟨Z2352,(R Z6280 u110 110),Z2352,Z2352⟩,⟨Z3188,(R (R Z7236 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u108 Z600 108),Z4731,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5741 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6652,Z2594,Z2594⟩,⟨Z3321,Z7473,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7831,(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R (R Z5006 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1966,(R (R Z5964 u18 18) u82 82),Z1966,Z1966⟩,⟨(R Z2885 u24 24),Z6881,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3774,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1264,Z5167,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6171 u18 18) u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3071,(R Z7154 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4325 u32 32) u87 87) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R Z5602 u32 32) u96 96),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6468,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R (R Z7254 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4811 u72 72) u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u106 Z1755 106),(R (R (R Z5758 u38 38) u100 100) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2636 113),Z6721,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z938 u20 20),Z5045,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2006,Z6024,Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R (R (R Z5454 u32 32) u87 87) u96 96) u100 100),Z1292,Z1292⟩,⟨(R u108 Z2217 108),(R (R Z6199 u18 18) u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),(R (R Z7187 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z506,(R (R (R Z4515 u32 32) u96 96) u100 100),Z506,Z506⟩,⟨Z1470,(R (R (R Z5654 u32 32) u38 38) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6530,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R (R Z7272 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z686,(R (R (R Z4857 u32 32) u72 72) u96 96),Z686,Z686⟩,⟨(R Z1812 u100 100),(R Z5785 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,Z7687,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z146,Z3697,Z146,Z146⟩,⟨(R u84 Z1016 84),(R Z5112 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2037,Z6071,Z2037,Z2037⟩,⟨(R u106 Z2994 106),Z7006,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z378 u24 24),Z3863,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1330,(R (R (R Z5533 u32 32) u38 38) u96 96),Z1330,Z1330⟩,⟨Z2302,(R (R Z6222 u18 18) u82 82),Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4545 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6588 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),Z7343,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4882 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1840 u44 44),(R Z5816 u38 38),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2764,Z6818,Z2764,Z2764⟩,⟨Z3500,(R Z7727 u110 110),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7785,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R Z4965 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,(R Z5872 u120 120),Z1919,Z1919⟩,⟨Z2829,Z6854,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5149 u100 100),Z1142,Z1142⟩,⟨(R Z2104 u42 42),Z6136,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3031 63),Z7079,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,(R Z4018 u72 72),Z459,Z459⟩,⟨Z1382,Z5562,Z1382,Z1382⟩,⟨(R (R Z2370 u38 38) u42 42),Z6304,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3195,(R (R Z7240 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u108 Z606 108),(R Z4754 u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5745 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R Z7593 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7842,(R u1 Z44 1)⟩,⟨(R u79 Z791 79),(R (R Z5010 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1973,Z5987,Z1973,Z1973⟩,⟨(R u49 Z2920 49),Z6891,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3799,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1271,Z5183,Z1271,Z1271⟩,⟨(R u106 Z2172 106),(R (R Z6176 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3082,(R (R Z7173 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4377 u32 32) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1424,(R (R Z5606 u32 32) u96 96),Z1424,Z1424⟩,⟨(R Z2477 u44 44),(R Z6480 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3227 u110 110),(R (R Z7258 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4818 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5763 u100 100),Z1770,Z1770⟩,⟨Z2653,Z6728,Z2653,Z2653⟩,⟨Z3392,(R Z7656 u110 110),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3666,Z113,Z113⟩,⟨(R u84 Z952 84),Z5053,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2013,Z6032,Z2013,Z2013⟩,⟨Z2965,(R (R Z6916 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1300,Z1300⟩,⟨Z2241,(R (R Z6204 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R (R Z7192 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4519 u32 32) u38 38) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5661 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6547,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R Z7277 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R (R Z4863 u72 72) u100 100),Z691,Z691⟩,⟨Z1817,(R Z5791 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R (R Z6757 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3439,Z7691,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z159,Z3704,Z159,Z159⟩,⟨(R Z1046 u22 22),(R Z5117 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2047,Z6080,Z2047,Z2047⟩,⟨(R u106 Z3001 106),(R Z7031 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1338 u82 82),(R (R Z5538 u32 32) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2314,(R (R Z6226 u18 18) u82 82),Z2314,Z2314⟩,⟨(R u127 Z3154 127),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,(R (R Z4550 u32 32) u96 96),Z562,Z562⟩,⟨(R u86 Z1534 86),(R (R (R Z5721 u32 32) u38 38) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),Z6604,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z7366 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4894 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1885,(R Z5832 u120 120),Z1885,Z1885⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6825 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3517,Z7734,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7747,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4902 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z5853,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2797 86),Z6832,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u84 Z181 84),Z3722,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),(R (R Z5127 u32 32) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2052 u38 38),Z6094,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3006,(R (R Z7041 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1349,(R Z5543 u100 100),Z1349,Z1349⟩,⟨Z2341,(R (R Z6232 u18 18) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4606 u38 38),Z579,Z579⟩,⟨Z1545,(R (R Z5728 u32 32) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2568 113),Z6623,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z7434,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,Z7802,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),(R Z4981 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨Z2865,(R Z6865 u110 110),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,(R Z5156 u100 100),Z1236,Z1236⟩,⟨(R u106 Z2112 106),Z6148,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z7125,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z471,(R (R Z4079 u32 32) u96 96),Z471,Z471⟩,⟨Z1393,(R (R Z5587 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6404,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R (R Z7246 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z612,(R Z4760 u72 72),Z612,Z612⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6691 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5020 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6000,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R Z6904 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3813,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1283,(R Z5190 u120 120),Z1283,Z1283⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6190 u18 18) u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3094 u44 44),(R (R Z7179 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z499,(R (R Z4426 u32 32) u96 96),Z499,Z499⟩,⟨(R u84 Z1440 84),(R Z5621 u38 38),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2499 108),Z6498,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3234 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4849 u32 32) u72 72) u96 96) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R Z5774 u100 100),Z1788,Z1788⟩,⟨(R Z2671 u20 20),Z6741,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3412,(R Z7669 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5092 u87 87) u100 100),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2025,Z6043,Z2025,Z2025⟩,⟨Z2983,Z6982,Z2983,Z2983⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1317,(R (R Z5465 u87 87) u100 100),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6210 u18 18) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3124,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4532 u32 32) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1495,(R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z703,(R (R Z4868 u38 38) u72 72),Z703,Z703⟩,⟨Z1825,(R Z5806 u38 38),Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7702,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7758,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4912 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R Z5863 u120 120),Z1901,Z1901⟩,⟨Z2806,Z6839,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1111 86),(R (R Z5142 u32 32) u96 96),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z6103 u18 18) u82 82),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u106 Z3011 106),(R (R Z7045 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,(R Z5550 u100 100),Z1361,Z1361⟩,⟨(R Z2345 u110 110),Z6271,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3184,(R (R Z7232 u18 18) u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z591 u44 44),(R Z4710 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5738 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6640 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z7452,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7828 u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5002 u32 32) u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1960,(R (R Z5961 u18 18) u82 82),Z1960,Z1960⟩,⟨(R Z2882 u24 24),(R Z6878 u110 110),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z249,Z3769,Z249,Z249⟩,⟨Z1259,(R (R Z5162 u38 38) u120 120),Z1259,Z1259⟩,⟨(R u106 Z2119 106),Z6164,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),Z7134,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4146 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1404,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6456,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R (R Z7250 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z621 15),(R Z4766 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u38 38),(R (R Z5755 u38 38) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2633 113),Z6713,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z7642,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z917,(R Z5033 u120 120),Z917,Z917⟩,⟨Z2002,(R Z6015 u110 110),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R Z6908 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3820,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1288,(R (R (R Z5420 u32 32) u87 87) u96 96),Z1288,Z1288⟩,⟨Z2205,(R (R Z6195 u18 18) u82 82),Z2205,Z2205⟩,⟨Z3099,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4472 u32 32) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1464,Z5643,Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R Z6518 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,(R (R (R Z4854 u32 32) u72 72) u96 96),Z676,Z676⟩,⟨Z1809,(R Z5782 u100 100),Z1809,Z1809⟩,⟨Z2700,(R (R Z6749 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3418,(R Z7683 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5106 u38 38),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R Z2990 u42 42),Z6992,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z375,Z3860,Z375,Z375⟩,⟨Z1324,(R (R Z5521 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3136 63),(R (R Z7215 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4540 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R Z4879 u72 72),Z711,Z711⟩,⟨Z1834,(R (R Z5811 u38 38) u120 120),Z1834,Z1834⟩,⟨Z2750,(R Z6789 u110 110),Z2750,Z2750⟩,⟨Z3465,Z7715,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,Z7767,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4920,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z5868,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6847,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3747,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1122 86),(R (R Z5146 u32 32) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2083,Z6119,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z5555 u38 38),Z1370,Z1370⟩,⟨Z2358,Z6283,Z2358,Z2358⟩,⟨Z3189,(R (R Z7237 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u108 Z601 108),(R Z4733 u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5742 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6659 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z7567,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7832,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R (R Z5007 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,Z5967,Z1969,Z1969⟩,⟨Z2912,Z6882,Z2912,Z2912⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3793,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1265,(R Z5169 u120 120),Z1265,Z1265⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6172 u18 18) u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3073,Z7155,Z3073,Z3073⟩⟩,⟨⟨Z486,(R (R (R Z4326 u32 32) u87 87) u96 96),Z486,Z486⟩,⟨(R Z1418 u20 20),(R (R Z5603 u32 32) u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2454,Z6471,Z2454,Z2454⟩,⟨(R Z3224 u110 110),(R (R Z7255 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4815 u32 32) u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1756 106),(R (R Z5759 u38 38) u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3376,Z7650,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z940 u20 20),Z5046,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2007,Z6028,Z2007,Z2007⟩,⟨(R u113 Z2956 113),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1294,(R (R (R (R Z5455 u32 32) u38 38) u87 87) u96 96),Z1294,Z1294⟩,⟨(R u108 Z2223 108),(R (R Z6200 u18 18) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3108,(R (R Z7189 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z512,(R (R (R Z4516 u32 32) u96 96) u100 100),Z512,Z512⟩,⟨Z1471,(R (R Z5655 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7274 u18 18) u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R (R (R Z4858 u32 32) u72 72) u96 96),Z688,Z688⟩,⟨(R Z1813 u100 100),(R (R Z5786 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),(R (R Z6754 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z7688,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z148,Z3699,Z148,Z148⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5114,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2038,Z6076,Z2038,Z2038⟩,⟨Z2995,(R Z7018 u110 110),Z2995,Z2995⟩⟩,⟨⟨(R Z379 u24 24),Z3864,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1333,(R (R Z5534 u32 32) u96 96),Z1333,Z1333⟩,⟨Z2303,(R (R Z6223 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4546 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,(R (R (R Z5717 u32 32) u38 38) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6591,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z7344,Z3264,Z3264⟩⟩,⟨⟨(R Z720 u110 110),(R Z4889 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1843 u44 44),Z5824,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2774 u38 38),Z6819,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3501,(R Z7729 u110 110),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z7791 u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R (R Z4968 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R (R Z5886 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u127 Z2846 127),Z6855,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z5152 u100 100),Z1148,Z1148⟩,⟨(R Z2105 u42 42),Z6139,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3036 63),Z7107,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R Z4034 u72 72),Z460,Z460⟩,⟨Z1388,(R Z5563 u120 120),Z1388,Z1388⟩,⟨(R Z2371 u42 42),Z6307,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3196,(R (R Z7241 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z607 108),(R Z4755 u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5746 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z6668,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3327,Z7596,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7849 u110 110),(R u65 Z62 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z5011 u32 32) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1974 u110 110),Z5990,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u49 Z2921 49),Z6894,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z282,Z3800,Z282,Z282⟩,⟨Z1273,(R Z5184 u120 120),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6182 u18 18) u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3084,(R (R Z7175 u18 18) u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4378 u32 32) u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1428 84),(R (R Z5607 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2478,Z6488,Z2478,Z2478⟩,⟨(R Z3228 u110 110),(R (R Z7259 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4823 u72 72) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,(R Z5764 u100 100),Z1783,Z1783⟩,⟨Z2664,(R (R Z6731 u18 18) u82 82),Z2664,Z2664⟩,⟨Z3394,Z7657,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z953 84),(R Z5054 u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2015,(R (R Z6034 u18 18) u82 82),Z2015,Z2015⟩,⟨Z2966,Z6971,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z6206 u18 18) u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z7193 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4520 u32 32) u38 38) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5662 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6555 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z7279 u18 18) u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R (R Z4864 u72 72) u100 100),Z694,Z694⟩,⟨Z1819,(R Z5792 u38 38),Z1819,Z1819⟩,⟨(R u113 Z2731 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R Z7693 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3706,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),(R Z5118 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2048,(R Z6086 u110 110),Z2048,Z2048⟩,⟨Z3002,Z7035,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1339 u82 82),(R (R (R Z5539 u32 32) u96 96) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2318,(R (R Z6227 u18 18) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R (R Z4552 u32 32) u96 96),Z565,Z565⟩,⟨(R u86 Z1535 86),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),Z6607,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7382,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4897 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,Z5833,Z1886,Z1886⟩,⟨(R (R Z2778 u22 22) u38 38),Z6826,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3519,Z7738,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R Z7750 u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),(R Z4903 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5854 u120 120),Z1897,Z1897⟩,⟨(R u86 Z2798 86),(R Z6835 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3724,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2053 u38 38),Z6095,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u106 Z3007 106),(R (R Z7042 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5546 u100 100),Z1350,Z1350⟩,⟨(R Z2342 u110 110),Z6248,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,(R (R Z7229 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z587 u44 44),Z4634,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1546 86),(R (R (R Z5729 u32 32) u96 96) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2569 113),Z6624,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),Z7444,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,Z7820,(R u65 Z30 65)⟩,⟨(R u79 Z757 79),Z4985,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1954,Z5955,Z1954,Z1954⟩,⟨Z2870,Z6866,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1239,(R Z5157 u38 38),Z1239,Z1239⟩,⟨(R u106 Z2113 106),(R Z6155 u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),Z7128,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z476,(R (R Z4080 u32 32) u96 96),Z476,Z476⟩,⟨Z1394,(R Z5588 u100 100),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6414,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R (R Z7247 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4763 u72 72),Z618,Z618⟩,⟨Z1712,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R Z6695 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z7639 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5025 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z6004,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3814,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1285,(R Z5191 u120 120),Z1285,Z1285⟩,⟨Z2189,(R (R Z6191 u18 18) u82 82),Z2189,Z2189⟩,⟨(R Z3095 u44 44),(R (R Z7180 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4428 u32 32) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1443 u96 96),(R Z5623 u38 38),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2504 u110 110),Z6499,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z7265 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4850 u32 32) u38 38) u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R Z5775 u100 100),Z1789,Z1789⟩,⟨(R u84 Z2682 84),(R Z6744 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3413,Z7670,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5094 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2027,Z6050,Z2027,Z2027⟩,⟨(R Z2986 u42 42),Z6985,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨Z1318,(R Z5486 u87 87),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6211 u18 18) u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3125 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4534 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6576,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,(R (R Z4872 u38 38) u72 72),Z705,Z705⟩,⟨Z1828,(R Z5807 u38 38),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6768,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,Z7705,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R Z7763 u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4916,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,Z5864,Z1905,Z1905⟩,⟨(R u63 Z2811 63),Z6841,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3742,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5143 u32 32) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R Z6104 u18 18) u82 82),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨Z3013,(R (R Z7046 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z5551 u38 38),Z1364,Z1364⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨Z3185,(R (R (R Z7234 u18 18) u82 82) u110 110),Z3185,Z3185⟩⟩,⟨⟨Z593,(R Z4726 u120 120),Z593,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5739 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6643,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,Z7458,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7829 u110 110),Z35⟩,⟨(R u15 Z762 15),(R (R (R Z5003 u32 32) u38 38) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1962,(R (R Z5962 u18 18) u82 82),Z1962,Z1962⟩,⟨(R Z2883 u24 24),(R Z6879 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z258,Z3771,Z258,Z258⟩,⟨Z1260,(R Z5163 u38 38),Z1260,Z1260⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7142,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4148 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,(R (R (R Z5599 u32 32) u38 38) u96 96),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6460,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R (R Z7251 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z622 15),(R Z4767 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1736 u42 42),(R (R Z5756 u38 38) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z7643,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,Z5034,Z935,Z935⟩,⟨Z2003,(R Z6016 u110 110),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1289,Z1289⟩,⟨(R Z2212 u44 44),(R (R Z6196 u18 18) u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),(R (R Z7185 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1465,(R Z5650 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2512 49),(R Z6519 u110 110),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3241 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z677,(R (R (R Z4855 u32 32) u72 72) u96 96),Z677,Z677⟩,⟨Z1810,(R (R Z5783 u100 100) u120 120),Z1810,Z1810⟩,⟨(R u49 Z2701 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R Z7684 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5107,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2035,Z6067,Z2035,Z2035⟩,⟨(R Z2991 u42 42),(R Z6997 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z376 u24 24),Z3861,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1326,(R Z5529 u120 120),Z1326,Z1326⟩,⟨Z2295,(R (R (R Z6219 u18 18) u82 82) u110 110),Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1506,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R Z6586 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,(R (R Z4880 u72 72) u120 120),Z714,Z714⟩,⟨Z1837,(R Z5812 u38 38),Z1837,Z1837⟩,⟨Z2753,Z6790,Z2753,Z2753⟩,⟨Z3467,Z7716,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z7778 u110 110),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R Z5870 u120 120),Z1912,Z1912⟩,⟨(R u63 Z2824 63),Z6849,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3749,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5147 u32 32) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2096,Z6134,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5556 u38 38) u120 120),Z1371,Z1371⟩,⟨Z2364,Z6287,Z2364,Z2364⟩,⟨Z3191,(R (R Z7238 u18 18) u82 82),Z3191,Z3191⟩⟩,⟨⟨Z602,(R (R (R Z4740 u32 32) u72 72) u96 96),Z602,Z602⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5743 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6662,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7571,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7838 u110 110),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R (R Z5008 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1971 u110 110),Z5972,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2914 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3794,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1267,(R Z5180 u120 120),Z1267,Z1267⟩,⟨(R u106 Z2170 106),(R (R Z6174 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3075,(R Z7167 u110 110),Z3075,Z3075⟩⟩,⟨⟨Z488,(R (R (R Z4327 u32 32) u87 87) u96 96),Z488,Z488⟩,⟨(R u84 Z1422 84),(R (R Z5604 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2469,Z6472,Z2469,Z2469⟩,⟨Z3225,(R (R Z7256 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4816 u72 72) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u100 100),(R (R Z5760 u38 38) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,Z6724,Z2647,Z2647⟩,⟨Z3378,Z7651,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),Z5047,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2009,Z6030,Z2009,Z2009⟩,⟨(R u113 Z2958 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1295,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1295,Z1295⟩,⟨(R u108 Z2224 108),(R (R Z6202 u18 18) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),(R (R Z7190 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4517 u32 32) u38 38) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,(R (R Z5659 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2520 49),Z6535,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),(R (R Z7275 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R (R (R Z4859 u38 38) u72 72) u100 100),Z689,Z689⟩,⟨(R Z1814 u100 100),(R (R Z5787 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,Z7689,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z152,Z3701,Z152,Z152⟩,⟨Z1023,Z5115,Z1023,Z1023⟩,⟨Z2039,Z6078,Z2039,Z2039⟩,⟨(R u106 Z2997 106),Z7019,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R Z1335 u82 82),(R (R Z5536 u32 32) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2304,(R (R Z6224 u18 18) u82 82),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z7220 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4547 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1531 86),(R (R (R Z5719 u32 32) u38 38) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2541,Z6595,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7346,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4892 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1844 u44 44),Z5828,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2775 u22 22),Z6820,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3505,Z7730,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z7794,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4970 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,(R (R Z5887 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R Z6859 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5153 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),Z6140,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z7111,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z462,(R (R Z4038 u72 72) u120 120),Z462,Z462⟩,⟨Z1389,(R Z5574 u120 120),Z1389,Z1389⟩,⟨(R (R Z2373 u38 38) u42 42),Z6314,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3197,(R (R Z7242 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z6670,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,Z7633,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7850 u110 110),(R u65 Z63 65)⟩,⟨Z811,(R (R Z5012 u38 38) u100 100),Z811,Z811⟩,⟨(R Z1975 u110 110),Z5991,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2927 49),Z6898,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z283 86),Z3808,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6184 u18 18) u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3086,(R (R Z7176 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z496,(R (R Z4379 u32 32) u96 96),Z496,Z496⟩,⟨(R u84 Z1429 84),(R (R Z5608 u38 38) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2479 u44 44),Z6489,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3229 u110 110),(R (R (R Z7261 u18 18) u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1785,(R (R Z5765 u100 100) u120 120),Z1785,Z1785⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3395,Z7659,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z963,(R Z5055 u120 120),Z963,Z963⟩,⟨Z2016,(R (R Z6035 u18 18) u82 82),Z2016,Z2016⟩,⟨Z2972,Z6972,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6207 u18 18) u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z7194 u18 18) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4522 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R Z5663 u38 38) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6556 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R (R (R Z4865 u72 72) u100 100) u120 120),Z695,Z695⟩,⟨Z1821,(R Z5802 u38 38),Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,Z7694,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),Z5123,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2049,(R Z6087 u110 110),Z2049,Z2049⟩,⟨(R u106 Z3003 106),(R (R Z7037 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1340 u82 82),(R (R Z5540 u32 32) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2319,(R (R Z6228 u18 18) u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7225 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,(R Z4558 u100 100),Z567,Z567⟩,⟨Z1536,(R (R (R Z5723 u32 32) u38 38) u96 96),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6608,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R Z7394 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4898 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),Z5834,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6828,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3521,Z7739,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35922 ok35922)
