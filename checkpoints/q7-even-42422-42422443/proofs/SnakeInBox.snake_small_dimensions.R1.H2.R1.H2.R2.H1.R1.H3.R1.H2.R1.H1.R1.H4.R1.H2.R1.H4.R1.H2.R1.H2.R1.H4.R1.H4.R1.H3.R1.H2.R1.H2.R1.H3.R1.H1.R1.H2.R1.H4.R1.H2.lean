import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 7969903274725300846660) (lf 57349)) (node (lf 103914386137229) (lf 138548129792016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1777863) (lf 117655261069396) (lf 1777863) (lf 1777863)) (node (lf 8657969261) (lf 8117414143935113560072) (lf 8657969261) (lf 8657969261))) (node (node (lf 10268778631) (lf 878307490117713936) (lf 10268778631) (lf 10268778631)) (node (lf 160535408844834) (lf 864774699392434200) (lf 160535408844834) (lf 160535408844834)) (node (lf 133605361377491) (lf 1004418175020449804) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 8117306064141126238228) (lf 16846119099) (lf 16846119099))) (node (node (lf 5435957261) (lf 688195) (lf 5435957261) (lf 5435957261)) (node (lf 167133284139024) (lf 138550143057966) (lf 167133284139024) (lf 167133284139024)) (node (lf 123709622509721) (lf 882798991828877354) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 7453313358275015016484) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 13087146068) (lf 48932092846101) (lf 48932092846101)) (node (lf 1423205656265465914) (lf 14630649946) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 9445746397716005191840) (lf 1004423677276291154) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309875) (lf 9002857882564526833714) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3342691) (lf 9003074065242245660740) (lf 1335443)) (node (lf 778263) (lf 9298023783451228373008) (lf 778263) (lf 778263)) (node (lf 15772377291) (lf 1135024762163953750) (lf 15772377291) (lf 15772377291)) (node (lf 16846315699) (lf 9002983960264349253640) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (node (lf 1368201) (lf 783712105122873372) (lf 1368201) (lf 1368201)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224522429) (lf 7453313349478921994260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 9298140893534214635566) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 7969885242734605287460) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 1135026963804553306) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 864793388674187322) (lf 516143) (lf 516143)) (node (lf 133056612024482) (lf 6936606350433440595976) (lf 133056612024482) (lf 133056612024482)) (node (lf 3506497) (lf 7453367412465659838520) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 8117513259410799607882) (lf 11074117765)) (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129757137682572) (lf 860288693024784392) (lf 129757137682572) (lf 129757137682572)) (node (lf 2023543) (lf 801717704855011340) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094170578948) (lf 837759151358033948) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12684976293) (lf 8043645193033766928412) (lf 12684976293) (lf 12684976293)) (node (lf 102762974726248130400518164) (lf 891817740586237988) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138689183988937637950) (lf 7453367392674450538516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 963872585778118714) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 119859250413626) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861204) (lf 990899676537126980) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3440925) (lf 828753596270444582) (lf 3440925) (lf 3440925))) (node (node (lf 3959644179) (lf 7084234350616960499728) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 8265105220901695832128) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 7231862342004387381256) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 1062950674377605176) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 8707836095766389784658) (lf 13355835527)) (node (lf 12953329817) (lf 783709906099617816) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092016033906830) (lf 972852292678778888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259286072) (lf 945832893065330700) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5301739535) (lf 878301994572759086) (lf 5301739535) (lf 5301739535)) (node (lf 3154468903) (lf 963856090218020892) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1004421477716131914) (lf 778331) (lf 778331)) (node (lf 3227943) (lf 7453313361573549899818) (lf 3227943) (lf 3227943))) (node (node (lf 51131384569877) (lf 7084333429808762830864) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 6936804508817045258248) (lf 16980484331) (lf 16980484331)) (node (lf 3375445) (lf 909830484191166524) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 972885277557784644) (lf 155655)) (node (lf 6936696433977169445004) (lf 819734304535265296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613961) (lf 1135026961187029076) (lf 1613961) (lf 1613961)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268778629) (lf 107212048072720) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 9298086838244058185752) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 1099000914021089292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329366077) (lf 7748380189865518874644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 7896071250339426730030) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 882803389875388466) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 8117396144929766834212) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210772) (lf 1008923975214694486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139101174472891) (lf 15033368672) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 990910671653404760) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 9002920932959310135346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1062958370958999622) (lf 1409359877)) (node (lf 1319055) (lf 8265069165716397735952) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 123153356292192) (lf 15906463941) (lf 15906463941)) (node (lf 68727329415253) (lf 6936642381429482881036) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624254603) (lf 107212584943640) (lf 13624254603) (lf 13624254603)) (node (lf 1515657) (lf 113260167282716) (lf 1515657) (lf 1515657)) (node (lf 64327672078421) (lf 1099000914557960212) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445872513900345131228) (lf 8117396136133673811988) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013756563) (lf 107214598209590) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1135002771931398190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 990882084149657636) (lf 3326221) (lf 3326221))) (node (node (lf 119309428072601) (lf 123158389522528) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564847) (lf 981886981401952314) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 8117197971152999383048) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 8117450199120411656248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 9002983996548232970314) (lf 7231862348606289805445)) (node (lf 4362346525) (lf 79172891181072) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 882810539452432392) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246859) (lf 107212853379100) (lf 10537246859) (lf 10537246859)) (node (lf 15906349227) (lf 927827290783072284) (lf 15906349227) (lf 15906349227)) (node (lf 65426781003799) (lf 105014366961700) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105567) (lf 8117450179329202356244) (lf 2105567) (lf 2105567))) (node (node (lf 702645114753925252) (lf 1008913531397734458) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526455) (lf 138550948364346) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1098986069003329604) (lf 15101305051) (lf 15101305051)) (node (lf 3408159) (lf 882796791798988838) (lf 3408159) (lf 3408159))) (node (node (lf 12550643867) (lf 684626315713904656) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 981890279936835648) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 8117306057544056471560) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 8707809059874974351416) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 119857706909763) (lf 8707854113463434182744) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 113259898847256) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192721) (lf 1062972116733624328) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615675) (lf 1098955282677628940) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 855780147877691534) (lf 1008892086491807772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106603545) (lf 882810541465698342) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658067521) (lf 9003001981259928535060) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 113262784806990) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 14362001492) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 122609640030288) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 846770193803214890) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 783705508053106704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 8265123242996786741326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 828737103596027912) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 990895278289190972) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7969939303522319876164) (lf 1138821)) (node (lf 8117414155484147122316) (lf 837748703044780048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063694914) (lf 8053981268) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 7969885227341442498568) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253513) (lf 981891930814890000) (lf 1253513) (lf 1253513)) (node (lf 12282355879) (lf 8265105198911463276568) (lf 12282355879) (lf 12282355879)) (node (lf 8929206034056095482002) (lf 860288693830090772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658419772) (lf 6936741465019331723284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87970662170760) (lf 1335408) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945163411) (lf 927837188266770478) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 122607492530226) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 846766895268331556) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 117660831383638) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 16912449656) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 1098997069152944216) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 9003001997752602951730) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 9002956972751445442630) (lf 2483134469)) (node (lf 1269903) (lf 981863889644453904) (lf 1269903) (lf 1269903)) (node (lf 15906463885) (lf 860264503768612872) (lf 15906463885) (lf 15906463885)) (node (lf 13724936103172250681444) (lf 8117234002149041668108) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 123155772080156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327403610133) (lf 1004396186398179364) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445872510601273245884) (lf 7453331363877431509012) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1220629) (lf 107214598438966) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 107757508788287) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326229) (lf 9002956954059747770404) (lf 3326229) (lf 3326229))) (node (node (lf 7969822190145161576596) (lf 13087211632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96718788228421268288241696) (lf 8265069192104676802624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 7969885253729721565240) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1098993765584617552) (lf 2617319431)) (node (lf 6509830169) (lf 7084252369413516525592) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 105012487913480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 981891931620196380) (lf 1187981) (lf 1187981)) (node (lf 15906152589) (lf 963856087936303132) (lf 15906152589) (lf 15906152589)) (node (lf 103367511432038939215052822) (lf 972882533879054372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056415) (lf 9002902902068126203924) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897432) (lf 119859653066816) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853149) (lf 1004418178912763974) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 7969885243834116915238) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 1135012667536048192) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 7969741112153366380552) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 9002983986652628320312) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9739988966106397196292) (lf 9663963152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 352291) (lf 10201464856) (lf 352291) (lf 352291)) (node (lf 1513271053890756624) (lf 1004384090159480844) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980599027) (lf 9002983962463372509196) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 107214061633582) (lf 13892706439) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769429) (lf 91265841102886) (lf 66526963769429) (lf 66526963769429)) (node (lf 8657969249) (lf 6789167521225479897124) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 117658683621460) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 983124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 120952655151184) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326251) (lf 972870983906623530) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186389) (lf 105562780467216) (lf 103914386186389) (lf 103914386186389)) (node (lf 14430101703) (lf 1008919573745631310) (lf 14430101703) (lf 14430101703)) (node (lf 7449927727) (lf 8707691939896383438856) (lf 7449927727) (lf 7449927727)) (node (lf 3490135) (lf 8117540273311982485564) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8117540277710028996676) (lf 1204359)) (node (lf 221207) (lf 7896071233846752313360) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 9298140915524447191126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 1098953083654373384) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 2885787659) (lf 2885787659)) (node (lf 12416508069) (lf 83570937692184) (lf 12416508069) (lf 12416508069)) (node (lf 48933972369429) (lf 1004411578487455764) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067245757) (lf 9002812830075578630164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570207763) (lf 983107) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376418857106) (lf 1135002771931168814) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 101161445752888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 7748515306650433257508) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007063) (lf 1008926176385433690) (lf 119309428007063) (lf 119309428007063)) (node (lf 1135012671898730652) (lf 864791191529979958) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 1099000919389798492) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 7453331383668640809016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 972888576092667978) (lf 4630814725)) (node (lf 1564823) (lf 1134986279256752144) (lf 1564823) (lf 1564823)) (node (lf 15906611341) (lf 860277697908342792) (lf 15906611341) (lf 15906611341)) (node (lf 16913441010) (lf 7969732107153134878732) (lf 16913441010) (lf 16913441010))) (node (node (lf 15944059559941) (lf 1135014318682636312) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550758539) (lf 7084369465202851627036) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 1004403882979688484) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007711) (lf 8117414150532183326740) (lf 1007711) (lf 1007711))) (node (node (lf 46731190509573) (lf 927843788759089210) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 138550679928886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 945863680263340100) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490073) (lf 9003001990056021557284) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 105560633147456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 9002677715489687502856) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 9002920936257845018680) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1062970465587003472) (lf 9597689991)) (node (lf 10805813401) (lf 7084333434206809341976) (lf 10805813401) (lf 10805813401)) (node (lf 1071978770998051014) (lf 945830694914506760) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515480) (lf 7969876222341210996748) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1286285) (lf 107212853674012) (lf 1286285) (lf 1286285)) (node (lf 129753781928076) (lf 1134992876326518812) (lf 129753781928076) (lf 129753781928076)) (node (lf 9076798002144061571270) (lf 1062972118612672548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023615) (lf 972858889278717972) (lf 2023615) (lf 2023615))) (node (node (lf 1677910023) (lf 113262784577614) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232307) (lf 138551351017536) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218653) (lf 1098987168514957382) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309861) (lf 8707836071577133973542) (lf 3309861) (lf 3309861))) (node (node (lf 33537051025429) (lf 702640714223419408) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 113257214541902) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 6789203534629336137736) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162451) (lf 7969876248729490063420) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188963496839159814) (lf 819744752043212816) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1400995) (lf 819738702581776408) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 882810539720867852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315739) (lf 7231862348601457147924) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973577) (lf 13087752250) (lf 1140973577) (lf 1140973577)) (node (lf 7583834129) (lf 117659421818926) (lf 7583834129) (lf 7583834129)) (node (lf 12691900407449987498068) (lf 1062954526560845862) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 17249050817) (lf 9002812838871671652388) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301641) (lf 123156241842260) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026781) (lf 14362214486) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 134155384815696) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162419) (lf 7305739413381651562546) (lf 3162419) (lf 3162419))) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 963883583311200390) (lf 1135020364117442638) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040714415) (lf 7453331357280361742344) (lf 16040714415) (lf 16040714415)) (node (lf 3277145) (lf 7969885260326791331908) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 8117477227315245695044) (lf 90117)) (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630345) (lf 117655797940308) (lf 1630345) (lf 1630345)) (node (lf 7584194641) (lf 8707709954294892953608) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268778631) (lf 927831143100301328) (lf 10268778631) (lf 10268778631)) (node (lf 1315106069256880132) (lf 7896134288639582126104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 972854491702034444) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072701) (lf 9002749779680795328532) (lf 2072701) (lf 2072701))) (node (node (lf 2214731785) (lf 1597524) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 14564384921) (lf 1004410480452206634) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 828752496758816804) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 13087211604) (lf 48932092846089) (lf 48932092846089)) (node (lf 1423205656265465884) (lf 14630715482) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1153045214564941984) (lf 1098993765584617535) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 882803388868755506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3178861) (lf 9002920943954426413126) (lf 1597587)) (node (lf 86441664369572614215221262) (lf 927820693713305616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 1008926171352268890) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 9003001974662858768392) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 12416491657) (lf 100066027552796) (lf 12416491657) (lf 12416491657)) (node (lf 46734814781461) (lf 972882532805312532) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664527069) (lf 828743700665794580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 927841589735833654) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 1008901981559586862) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 1098979471933300792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244301) (lf 7969903257133114802212) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 1135026965952036954) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581247) (lf 8043645209526441345082) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 882806687403638840) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 9002956974950468698186) (lf 13221601413)) (node (lf 1318945) (lf 1008885488885170192) (lf 1318945) (lf 1318945)) (node (lf 1062970471896088716) (lf 828737104602660872) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147507) (lf 9002812825677532119052) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206980094371930116) (lf 878304192388087836) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11476967565) (lf 8265006121918684200988) (lf 11476967565) (lf 11476967565)) (node (lf 1761367) (lf 1004411579561197604) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 882786896194338836) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046451145187332) (lf 963877535123947578) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023577) (lf 123157785346106) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406669852) (lf 1004423676336767044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3490077) (lf 7969822193439333613606) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 684626313834856464) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 963875880890449984) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 738665111048454152) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 1098979471933440056) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 9002984000946279481426) (lf 11208417415)) (node (lf 15100813465) (lf 100065759117336) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192783) (lf 1004421473286946824) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872528070710125068344) (lf 972854491232206860) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5301985295) (lf 878307492130979886) (lf 5301985295) (lf 5301985295)) (node (lf 96218744414351) (lf 8265123215508996046876) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 860285396503117862) (lf 1777753) (lf 1777753)) (node (lf 8658067577) (lf 9002956945263654748180) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 1008919577168183374) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 13825343566) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 828755795293700138) (lf 3260711) (lf 3260711))) (node (node (lf 51131384569869) (lf 783705505637187600) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687948871) (lf 963883577471844430) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941739) (lf 7231952413996934955016) (lf 1941739) (lf 1941739)) (node (lf 3391829) (lf 9002920938456868274236) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 990899676335702084) (lf 155659)) (node (lf 8117288054694580748428) (lf 819734305072136208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1777801) (lf 123152819290196) (lf 1777801) (lf 1777801)) (node (lf 7852679219) (lf 7969876220142187741192) (lf 7852679219) (lf 7852679219))) (node (node (lf 1122437) (lf 963859940119330832) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 1008889885857841176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981902380672499858) (lf 860277698713649172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329235005) (lf 7969741118750436147220) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720655664502898824) (lf 15033720928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 8265006131814288850990) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1004410480989077554) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 8707691955289546227748) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252196339615170568) (lf 1008923977362178134) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685107357) (lf 138553498501216) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 1004423677678944344) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 972875381953134642) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 1098987168514834502) (lf 2483101701)) (node (lf 1564833) (lf 927820696129224720) (lf 1564833) (lf 1564833)) (node (lf 13624713357) (lf 1135030259722092640) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867109) (lf 7231790286609372577804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476787339) (lf 963859940656201752) (lf 11476787339) (lf 11476787339)) (node (lf 101166211170440) (lf 10469670940) (lf 101166211170440) (lf 101166211170440)) (node (lf 51133264076821) (lf 860278799299035172) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445872513900345131196) (lf 8707691946493453205524) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 909834889686761540) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 1062939679261327396) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007049) (lf 1135030262339436640) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581121) (lf 927847081992372288) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 6051198663690790535176) (lf 7852564517) (lf 7852564517)) (node (lf 3227973) (lf 8707746009480191049784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9003002010946742485066) (lf 1105927)) (node (lf 6509830173) (lf 1134986279256981520) (lf 6509830173) (lf 6509830173)) (node (lf 61028331806795) (lf 1004410478170505224) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986798647) (lf 828739302619283468) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 963859940924637212) (lf 1155211) (lf 1155211)) (node (lf 15906201741) (lf 7896134290838605381660) (lf 15906201741) (lf 15906201741)) (node (lf 65426780905495) (lf 90166329475108) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 702645114753925252) (lf 102265521045562) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719513) (lf 113262583201856) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218715) (lf 1099000917779185732) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440927) (lf 7748515307749944885286) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 684626316250775568) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1008911877164236864) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 9002749773083725561864) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 9002956965054864048184) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 9003002018643323879512) (lf 1122313)) (node (lf 8265006124671490523280) (lf 10201235480) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1513271053890756686) (lf 1098983321566609416) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255332443) (lf 7969939272735994298380) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 9298167905236374257692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769431) (lf 1004410480183771174) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034801) (lf 9003074038853966594068) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 113262784872526) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 14630469716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 118760074313808) (lf 1827031) (lf 1827031)) (node (lf 3195179) (lf 7453367404769078444074) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280076) (lf 9297942718657935556624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 981897975981359182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 7748461248061741924360) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 1062952873400860732) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8117513256112264724548) (lf 1204357)) (node (lf 8117414157133615890572) (lf 837748703581650960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175256455500754599946) (lf 138546787516500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 7969903241739952013320) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 11745419399) (lf 963853891194765336) (lf 11745419399) (lf 11745419399)) (node (lf 51133264076883) (lf 882810540257738772) (lf 51133264076883) (lf 51133264076883)) (node (lf 114852675792889672658288700) (lf 7231889370199221420052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87970662154376) (lf 917571) (lf 87970662154376) (lf 87970662154376)) (node (lf 133603213598867) (lf 1008901980485746734) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 1004410481391730744) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 7969840206738331500580) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 1135024764781297750) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 8043618185729653817398) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 1099000919121363032) (lf 942147) (lf 942147)) (node (lf 3506491) (lf 9003074055346641010738) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 8707836089169320017990) (lf 4630618117)) (node (lf 1564827) (lf 1008885487811330064) (lf 1564827) (lf 1564827)) (node (lf 15906611397) (lf 1004379691844468744) (lf 15906611397) (lf 15906611397)) (node (lf 13724918087124272316500) (lf 9002677717688710758412) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7453250302387237781643) (lf 89620399128600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 10469900316) (lf 12550791339) (lf 12550791339)) (node (lf 64327672045637) (lf 860285396368900132) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 846758099175309332) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 107214598504502) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 107764957970500) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375385) (lf 8117540260117842952228) (lf 3375385) (lf 3375385))) (node (node (lf 7969822186296669536392) (lf 138549404860528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557171361) (lf 927847083871420480) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 7748299118475156291592) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 8707755016679445807160) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 990910671452045392) (lf 4764803079)) (node (lf 4362346513) (lf 702645112806801432) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 74773166686216) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 846753701128798220) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537246853) (lf 1008895937198424092) (lf 10537246853) (lf 10537246853)) (node (lf 15906349197) (lf 1008892084881096732) (lf 15906349197) (lf 15906349197)) (node (lf 119311441748167) (lf 1004421475165995044) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056383) (lf 7748542319452104507412) (lf 2056383) (lf 2056383))) (node (node (lf 85772108734596) (lf 107215269527616) (lf 85772108734596) (lf 85772108734596)) (node (lf 1531963) (lf 123158187999296) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1004421477447696454) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195173) (lf 972868784883367974) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 702640712344371216) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 963883575726997582) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 6789167505832317108232) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211601) (lf 9003002001051137835064) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 417827) (lf 10201530392) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 860277698176778252) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 9003001976861882023948) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1135014320159031342) (lf 13892968591) (lf 13892968591)) (node (lf 4362461201) (lf 102266258800686) (lf 4362461201) (lf 4362461201)) (node (lf 53332287332377) (lf 972882534013272102) (lf 53332287332377) (lf 53332287332377)) (node (lf 8657969217) (lf 7969759141945038684196) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 16912449620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 122610311200848) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178801) (lf 1098971775352045610) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230805) (lf 113259361976336) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165191) (lf 1008919574282502222) (lf 13893165191) (lf 13893165191)) (node (lf 7449731119) (lf 9002839845076273135624) (lf 7449731119) (lf 7449731119)) (node (lf 3539287) (lf 9002983988851651575868) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 8707836088069808390212) (lf 1597575)) (node (lf 516123) (lf 8265006115321614434320) (lf 516123) (lf 516123)) (node (lf 14698537163) (lf 1008923971792142422) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 7969939270536971042824) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 5033271307) (lf 5033271307)) (node (lf 11208532105) (lf 95667980976156) (lf 11208532105) (lf 11208532105)) (node (lf 51132995625029) (lf 105013293219860) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067049149) (lf 6936804515414115024916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570453523) (lf 16912769148) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 8265105211006091182126) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 972878680487878712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 7969876235535350530084) (lf 3293449) (lf 3293449))) (node (node (lf 88520954912905) (lf 119857707090010) (lf 88520954912905) (lf 88520954912905)) (node (lf 532543) (lf 100063075008566) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 846777890384609336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 1062960569982255178) (lf 9463472261)) (node (lf 1826967) (lf 8265105194513416765456) (lf 1826967) (lf 1826967)) (node (lf 129757137682628) (lf 1004392885984198664) (lf 129757137682628) (lf 129757137682628)) (node (lf 2007282) (lf 8117306059743079727116) (lf 2007282) (lf 2007282))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772115115) (lf 819740902141902876) (lf 15772115115) (lf 15772115115)) (node (lf 102762974726248130400632900) (lf 860290893927120932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007679) (lf 8707709960891962720276) (lf 1007679) (lf 1007679))) (node (node (lf 10182728842672787832836) (lf 927848738104918074) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 1004418178778546244) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522841) (lf 9002812839971183280166) (lf 3522841) (lf 3522841))) (node (node (lf 1946378251) (lf 6420151563962208682000) (lf 1946378251) (lf 1946378251)) (node (lf 9445602264933595545760) (lf 105561170018368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 6567779555349635563528) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 945857082321141816) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 1098999263142838352) (lf 10134560903)) (node (lf 12953329821) (lf 7895990173451506008088) (lf 12953329821) (lf 12953329821)) (node (lf 999912930287337614) (lf 1004418174752014344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710259515448) (lf 8117450174931155845132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 129754989936780) (lf 8043744272225569259548) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191327264458147414166) (lf 1098983323445657636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1958111) (lf 990873288056635412) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 963883580894396494) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 13825114190) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 1099000917913403462) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 9002983976757023670310) (lf 3326245) (lf 3326245))) (node (node (lf 18143888187405) (lf 702640714760290320) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 113257751412814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868458) (lf 7748434226463977652232) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195219) (lf 8117450201319434911804) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188963496839159812) (lf 878301992559493136) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1466531) (lf 7896071238244798824472) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 1004410478438940684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315707) (lf 738671708118220820) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361898505) (lf 12886237248) (lf 44531361898505) (lf 44531361898505)) (node (lf 167130062766096) (lf 123156980039726) (lf 167130062766096) (lf 167130062766096)) (node (lf 12691792317210438565912) (lf 1098983323579875366) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17248821441) (lf 6936804524210208047140) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619751945) (lf 123158389325908) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311931) (lf 14362280022) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 972892974609006674) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195187) (lf 828760193340211250) (lf 3195187) (lf 3195187))) (node (node (lf 121506840682645) (lf 123154966773776) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564253893) (lf 1135020364117508174) (lf 14564253893) (lf 14564253893)) (node (lf 131407344681134) (lf 846751502105542664) (lf 131407344681134) (lf 131407344681134)) (node (lf 3359067) (lf 8117459212916736180292) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 9002920942854914785348) (lf 155653)) (node (lf 121508719730837) (lf 819734302656217104) (lf 121508719730837) (lf 121508719730837)) (node (lf 1777861) (lf 1008926169741606996) (lf 1777861) (lf 1777861)) (node (lf 13577380161132323242064) (lf 9002857859474782650376) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1122439) (lf 927848735286345744) (lf 1122439) (lf 1122439)) (node (lf 1315106069256880132) (lf 8043708241229526974488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092909203) (lf 1004421473555382284) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926889558125) (lf 6789149498030877360148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5435957257) (lf 14362632278) (lf 5435957257) (lf 5435957257)) (node (lf 63225878470707) (lf 819750797209681966) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101272217) (lf 93464864358442) (lf 15101272217) (lf 15101272217)) (node (lf 3219847) (lf 7748461263454904713252) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 138551552344148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559227) (lf 138553095848026) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564909216) (lf 1098993770618060882) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424567) (lf 9002893911361545863218) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 972886377069412422) (lf 7158066364012550996100)) (node (lf 1319067) (lf 7896134284241535614992) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 9298167939321234718810) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 6051198665889813790732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 878304192119652376) (lf 10403029131) (lf 10403029131)) (node (lf 1515685) (lf 102265050841116) (lf 1515685) (lf 1515685)) (node (lf 64327135158293) (lf 1004421474092253204) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527037) (lf 7748461254658811691028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013723795) (lf 927848737836482614) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 1008901982096457774) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 1004410481660166204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 945846087204864036) (lf 3260685) (lf 3260685))) (node (node (lf 119309428007061) (lf 123158389456992) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564859) (lf 864793391090106426) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 630578719991365640) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 7748515317645549535288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 8117540281008563880010) (lf 11074183301)) (node (lf 2214830105) (lf 1008885489422041104) (lf 2214830105) (lf 2214830105)) (node (lf 129757137633420) (lf 1004403881100640264) (lf 129757137633420) (lf 129757137633420)) (node (lf 8121147495) (lf 6936804511016068513804) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940491) (lf 927848736091652124) (lf 9731940491) (lf 9731940491)) (node (lf 15906201765) (lf 864776897878818844) (lf 15906201765) (lf 15906201765)) (node (lf 48934106587207) (lf 909832139095752740) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 981886984287633466) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405158271937331224) (lf 12483166266) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12839492374438441861148) (lf 1062972120760156228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3522845) (lf 7305757421183091310630) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 7895891089861657165840) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 963875881427320896) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 7748371176069194350600) (lf 15906726059) (lf 15906726059)) (node (lf 3260747) (lf 7969939296925250109496) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 9003002015344788996178) (lf 13355901063)) (node (lf 12953329809) (lf 102264782405656) (lf 12953329809) (lf 12953329809)) (node (lf 53331750412305) (lf 1004423672310235144) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 990868890010124300) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 927848737299611694) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 981870488190664732) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348821) (lf 860288695038050342) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658067569) (lf 8117540251321749930004) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 13825409102) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 1098989367538040895) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 7969822195638356869162) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 7895990169053459496976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 963883578008715342) (lf 47834057990151) (lf 47834057990151)) (node (lf 2072813) (lf 7305739390291907379208) (lf 2072813) (lf 2072813)) (node (lf 3424597) (lf 945859281344397372) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1062957271447371844) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 7084387473004291375120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118760544960648) (lf 123153356161108) (lf 118760544960648) (lf 118760544960648)) (node (lf 8255332435) (lf 8117450172732132589576) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268844169) (lf 963877532305375248) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 83570937462808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 1004392886789505044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 102816619585683) (lf 864786794020339758) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 1004411580500721714) (lf 67626206978131) (lf 67626206978131)) (node (lf 3318163) (lf 9002839860469435924516) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107210760) (lf 117658683834454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 983152) (lf 16980091067) (lf 16980091067)) (node (lf 827459) (lf 1062972122102333528) (lf 827459) (lf 827459)) (node (lf 3277113) (lf 1098976173398556722) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7969939304621831503942) (lf 4630585349)) (node (lf 1826977) (lf 9298086833846011674640) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 138546787582064) (lf 15906611403) (lf 15906611403)) (node (lf 68727597867093) (lf 666609716033650700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 963877532842246168) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 64327403610181) (lf 1004393987374891044) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445872513899808129212) (lf 9002839851673342902292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 909834883244310596) (lf 53332555817045) (lf 53332555817045)) (node (lf 3277077) (lf 1098968476817162276) (lf 3277077) (lf 3277077))) (node (node (lf 6789122479188201341064) (lf 1135030264486920288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575929) (lf 7896134310629814681664) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 972892974139195472) (lf 1006706695)) (node (lf 2214797329) (lf 85772107743256) (lf 2214797329) (lf 2214797329)) (node (lf 61028331806791) (lf 909832137216704520) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 7748461250260765179916) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940485) (lf 963877533110681628) (lf 9731940485) (lf 9731940485)) (node (lf 12684927117) (lf 8043708243428550230044) (lf 12684927117) (lf 12684927117)) (node (lf 103367511432038939215151174) (lf 122606553006116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 7748524305053594992660) (lf 2056439) (lf 2056439))) (node (node (lf 85772108734610) (lf 107214866874426) (lf 85772108734610) (lf 85772108734610)) (node (lf 12416639129) (lf 12885590080) (lf 12416639129) (lf 12416639129)) (node (lf 123709890977949) (lf 108858027147334) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490079) (lf 7969876236634862157862) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 6420169578360718196752) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1008911877701107776) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 6789149491433807593480) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 8117540271112959230008) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13745036271623) (lf 878287698908119056) (lf 9003074076237361938520) (lf 13745036271623)) (node (lf 303139) (lf 117657945423896) (lf 303139) (lf 303139)) (node (lf 1513262256791076880) (lf 1098953083654496264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255266907) (lf 9002956940865608237068) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892706443) (lf 107214061568046) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260750) (lf 85769960947740) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332287348761) (lf 909832139229970470) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658034785) (lf 6789149506826970382372) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 1135020366734786638) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 15033172052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 118753631862864) (lf 1827023) (lf 1827023)) (node (lf 3244331) (lf 882798990822244394) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736230924) (lf 100065222246416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504384708614) (lf 981897976518230094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 7969822176946659196936) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 1098981670956695612) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8707809066472044118084) (lf 1335429)) (node (lf 270359) (lf 7600923328666862616592) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 8265123247394833252438) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 972852292208951304) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 89619862257680) (lf 1006739467) (lf 1006739467)) (node (lf 12282290311) (lf 1008889886931681304) (lf 12282290311) (lf 12282290311)) (node (lf 48933972369477) (lf 1004410478975811604) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672121417788) (lf 9002776801278559600660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 1597552) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 95665028497454) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 1004411580903374904) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 9002857874867945439268) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 1135024766928781398) (lf 119307280507029) (lf 119307280507029)) (node (lf 139101174472861) (lf 7896071254737473241142) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 7231970454783723536440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 9002983994349209714758) (lf 2483200005)) (node (lf 1826971) (lf 79172354080784) (lf 1826971) (lf 1826971)) (node (lf 14832672909) (lf 860268901815189512) (lf 14832672909) (lf 14832672909)) (node (lf 13724936101522781798484) (lf 6789140486433576091660) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1155085) (lf 107212585173016) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 10469965852) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 1004400584444756004) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056863) (lf 7748479269057321205780) (lf 1056863) (lf 1056863))) (node (node (lf 46731190509587) (lf 1135007172595253302) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 12214730806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 107758515519556) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408153) (lf 8707836070477622345764) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161576584) (lf 138551552344176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197728441) (lf 963875879145603136) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 7969660047360073564168) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 9002902921859335503928) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 1062968266563715152) (lf 2617368583)) (node (lf 6509830161) (lf 95667712540696) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 122604673957896) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305946681) (lf 882782498147827724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537246853) (lf 1008913529384468508) (lf 10537246853) (lf 10537246853)) (node (lf 103365502861452) (lf 85769423847452) (lf 103365502861452) (lf 103365502861452)) (node (lf 135804116164807) (lf 1004423674189283364) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023663) (lf 9002920916466635718676) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 105564055994432) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 12885819456) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 1004423676470984774) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 7969939287029645459494) (lf 3227941) (lf 3227941))) (node (node (lf 14698373275) (lf 8043483056850111528976) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139394) (lf 981897974504915022) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68727060930661) (lf 6936741458422261956616) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244369) (lf 9003074058645175894072) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188959098322862084) (lf 9664225296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351843) (lf 138548666662936) (lf 1351843) (lf 1351843)) (node (lf 50033618231379) (lf 1004392886252634124) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 6789140490831622602772) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834159) (lf 105564793733166) (lf 7583834159) (lf 7583834159)) (node (lf 66526426865689) (lf 990896932522786854) (lf 66526426865689) (lf 66526426865689)) (node (lf 8657838145) (lf 801730898994544676) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 119857706909780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 129749620613200) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3211569) (lf 8707836073776157229098) (lf 3211569) (lf 3211569))) (node (node (lf 121508719730843) (lf 9664364560) (lf 121508719730843) (lf 121508719730843)) (node (lf 14430036103) (lf 9298167932724164952142) (lf 14430036103) (lf 14430036103)) (node (lf 16040943823) (lf 7231970428395444469768) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 9003002003250161090620) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 9002983993249698086980) (lf 1204363)) (node (lf 778267) (lf 864770300809052176) (lf 778267) (lf 778267)) (node (lf 15772278987) (lf 1008923972329013334) (lf 15772278987) (lf 15772278987)) (node (lf 16577880243) (lf 9002956938666584981512) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885804043) (lf 878287699444989976) (lf 2885804043) (lf 2885804043)) (node (lf 1368229) (lf 7084333436405832597532) (lf 1368229) (lf 1368229)) (node (lf 64327672045651) (lf 81370236452884) (lf 64327672045651) (lf 64327672045651)) (node (lf 141304224719069) (lf 7231952420594004721684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 963865985285799982) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 972882535221231672) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 9002893903664964468772) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349909) (lf 119859854573658) (lf 101715631349909) (lf 101715631349909)) (node (lf 516155) (lf 963870383332311094) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 7969840217733447778360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 1098989367538090058) (lf 10000343173)) (node (lf 1564815) (lf 963849492611383312) (lf 1564815) (lf 1564815)) (node (lf 120959836651660) (lf 860278797419986952) (lf 120959836651660) (lf 120959836651660)) (node (lf 16913441010) (lf 9002749775282748817420) (lf 16913441010) (lf 16913441010))) (node (node (lf 1206973497100812292) (lf 819744752848519196) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816082649227) (lf 837755298235498524) (lf 102816082649227) (lf 102816082649227)) (node (lf 102762089264516544363790356) (lf 882810541331480612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974959) (lf 9002857866071852417044) (lf 974959) (lf 974959))) (node (node (lf 10182981046451145187346) (lf 102265520816186) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 12482936890) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 972885278027612228) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375389) (lf 6936804525309719674918) (lf 3375389) (lf 3375389))) (node (node (lf 3959660571) (lf 83572547584016) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 1135012667535818816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 6789140484234552836104) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 972878680488017976) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 1099008059235991632) (lf 13355786375)) (node (lf 15100813469) (lf 8264925054926368129048) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998050958) (lf 972852292208812040) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445950812216) (lf 9002893890470824935436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1140973575) (lf 1135014318951071772) (lf 1140973575) (lf 1140973575)) (node (lf 129754989887628) (lf 8265105201110486532124) (lf 129754989887628) (lf 129754989887628)) (node (lf 9076798002144061571222) (lf 1098968476817285156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958079) (lf 1098959680724140052) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 963883583041880142) (lf 5838675991) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 117661569302606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232520860) (lf 111057050402890) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162407) (lf 9002812842170206535722) (lf 3162407) (lf 3162407))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 1135020364117213262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 7969795155348894924808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 9002893916859104002108) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9731907719) (lf 837759150552727568) (lf 9731907719) (lf 9731907719)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 102158438020455122562727954) (lf 76972189941772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846250203) (lf 7748371182666264117268) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140957193) (lf 13087801408) (lf 1140957193) (lf 1140957193)) (node (lf 167133284139054) (lf 11677859886) (lf 167133284139054) (lf 167133284139054)) (node (lf 12691900403601495457816) (lf 1098969576328912934) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141304157438144) (lf 7231952429390097743908) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759285257) (lf 7516880931) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 1004421478253002834) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227955) (lf 7969822200036403380274) (lf 3227955) (lf 3227955))) (node (node (lf 121506840682637) (lf 9664593936) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 981902372551442516) (lf 1630405) (lf 1630405)) (node (lf 62129856946257) (lf 7748479262460251439112) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391835) (lf 9002902928456405270596) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 945863679390908484) (lf 90119)) (node (lf 121508719730829) (lf 7896026197850478526480) (lf 121508719730829) (lf 121508719730829)) (node (lf 14564237449) (lf 119854284357716) (lf 14564237449) (lf 14564237449)) (node (lf 1990771) (lf 882780299124572168) (lf 1990771) (lf 1990771))) (node (node (lf 9731907717) (lf 89619862028304) (lf 9731907717) (lf 9731907717)) (node (lf 1351813) (lf 8265069170114444247064) (lf 1351813) (lf 1351813)) (node (lf 133605361344659) (lf 1004423672578670604) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329366109) (lf 7231871355800711905300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907356971112272592904) (lf 14362894422) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289668611578869858322) (lf 864786791604420654) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123159866687640) (lf 1004423674591936554) (lf 123159866687640) (lf 123159866687640)) (node (lf 3227907) (lf 7969822192339821985828) (lf 3227907) (lf 3227907))) (node (node (lf 84628054144109948558278664) (lf 981902379597906006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115557187741) (lf 15033303136) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 9002902918560800620594) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3260781) (lf 990900775847329862) (lf 872488965)) (node (lf 1319063) (lf 8043708236831480463376) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 1135026961187209306) (lf 14832722117) (lf 14832722117)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 11476770955) (lf 11476770955)) (node (lf 1351817) (lf 105563585773596) (lf 1351817) (lf 1351817)) (node (lf 51133264076869) (lf 1004423673115541524) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664395965) (lf 7969822183543728963604) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14161207443) (lf 100066497560630) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 95665565597742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 103360469008444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 972867685371740196) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349897) (lf 123156242038880) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564855) (lf 1135009369000935482) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 7969624018563054534664) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 7969876246530466807864) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 8707836091368343273546) (lf 13221666949)) (node (lf 2214830097) (lf 9298167898639304491024) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 846751500964691976) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 89620667334684) (lf 10537246859) (lf 10537246859)) (node (lf 12684976269) (lf 864776898415689756) (lf 12684976269) (lf 12684976269)) (node (lf 65426781003847) (lf 1004413778584485924) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 7969876226739257507860) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 981891933633462330) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405189058732695576) (lf 12483231802) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12839492374438441811996) (lf 1098986069003108415) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3359007) (lf 846767994779959334) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 8264825971336519286800) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 8265123235300205346880) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 7969732104954111623176) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 8117513249515194957880) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 117658683621443) (lf 9003074072938827055186) (lf 13356032135)) (node (lf 15100813457) (lf 105563317338136) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434513) (lf 1062954524547579912) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615707) (lf 1062926485121794060) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 107214061338670) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 9298140883638609985564) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882133) (lf 860290894061338662) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658067553) (lf 9002983966861419020308) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282175639) (lf 113260637323342) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 138552290541646) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 115455096930384) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 9002839863767970807850) (lf 3326247) (lf 3326247))) (node (node (lf 85837127537679366701088780) (lf 8264925050528321617936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 9298122896727891165262) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 7453313342881852227592) (lf 1957999) (lf 1957999)) (node (lf 3490133) (lf 972880879511273532) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1098986069003206724) (lf 1106053)) (node (lf 8117414157133615939724) (lf 837748701165731856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 1135030259721961556) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 9002893888271801679880) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187977) (lf 981874338628845584) (lf 1187977) (lf 1187977)) (node (lf 10847144912192639614982) (lf 8043744270026546003992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 860278798225293332) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672658419804) (lf 6789167512429386874900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87970662170764) (lf 917539) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213631667) (lf 9298023799943902789678) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 97862910869554) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326211) (lf 7231970443788607258660) (lf 3326211) (lf 3326211))) (node (node (lf 84628054252200188107194376) (lf 117660831318102) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139100906021021) (lf 16912449648) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 1098997064119550015) (lf 876647) (lf 876647)) (node (lf 3326265) (lf 9002983983354093436978) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 8117513257211776352326) (lf 1409392645)) (node (lf 1269911) (lf 963849490866536464) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 122608834625599) (lf 14832722061) (lf 14832722061)) (node (lf 66528306045013) (lf 7748299120674179547148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624369291) (lf 981891931351760920) (lf 13624369291) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 119857237147676) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 860280998322323492) (lf 48933972254741) (lf 48933972254741)) (node (lf 9335178535360133824700) (lf 7231970434992514236436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 100066497790006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 12214501430) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1004413780731969604) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293461) (lf 7969939285930133831716) (lf 3293461) (lf 3293461))) (node (node (lf 7969714099905612644488) (lf 10939727984) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575905) (lf 8043708263219759530048) (lf 4362575905) (lf 4362575905)) (node (lf 7986798663) (lf 6936642379230459625480) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 891813886658396216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 990907372917112912) (lf 1543577607)) (node (lf 4362346521) (lf 6715317487938654404632) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 7969822179145682452492) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 981874339434151964) (lf 10537279629) (lf 10537279629)) (node (lf 15906349221) (lf 8265069172313467502620) (lf 15906349221) (lf 15906349221)) (node (lf 103367511432038939215151126) (lf 1004418176631062564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056431) (lf 7969885233938512265236) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 1135009371618508858) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526425) (lf 117660629778496) (lf 12953526425) (lf 12953526425)) (node (lf 16980353243) (lf 122608834707526) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 9002893904764476096550) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 85771570872336) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 105561170247744) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 6936723444023752441864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 8707836081472738623544) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271621) (lf 878297594512916496) (lf 9003074078436385194076) (lf 13745036271621)) (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 1513271052884099088) (lf 1099000913752653832) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255135803) (lf 8117540246923703418892) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 95668451344430) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1134992876326748188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426882073) (lf 105014501179430) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034753) (lf 747687703466000420) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 1135020368882270286) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 917588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122610042732624) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7969876238833885413418) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 102264245534736) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 9298140911126400680014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927759) (lf 8117396129536604045320) (lf 7449927759) (lf 7449927759)) (node (lf 3473751) (lf 9002956967253887303740) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 9002956971651933814852) (lf 1597573)) (node (lf 778273) (lf 864770298930003984) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 981902374564741206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 1062924286098538504) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 107212048302096) (lf 1812045835) (lf 1812045835)) (node (lf 819750800901554310) (lf 1008889887468552216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327403610195) (lf 891817739512496148) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792886373586534460) (lf 6789203541226405904404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422724115) (lf 983075) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 95665565368366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104575551798932480008470554) (lf 105015709139000) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3227913) (lf 882795692287361060) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1008926174237950042) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 8265006136212335362102) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1098999263142838335) (lf 1990891) (lf 1990891)) (node (lf 3277117) (lf 7305757431078695960632) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 9003002008747719229510) (lf 4630683653)) (node (lf 1237135) (lf 79172890951696) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 1004384089891045384) (lf 15906414733) (lf 15906414733)) (node (lf 16913441010) (lf 738667310071709708) (lf 16913441010) (lf 16913441010))) (node (node (lf 15944059559947) (lf 107212585238552) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772016811) (lf 138548935098396) (lf 15772016811) (lf 15772016811)) (node (lf 64327672045589) (lf 860288694903832612) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007735) (lf 7969840197942238478356) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 12214796342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 122608700489796) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 9002983975657512042532) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161560200) (lf 138551552344184) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 869299194305118368) (lf 1008911876090396736) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 8117233999950018412552) (lf 8255283307) (lf 8255283307)) (node (lf 3227975) (lf 7969903268128231079992) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 1098997064119550032) (lf 4765048839)) (node (lf 6510092321) (lf 6715398552731947221016) (lf 6510092321) (lf 6510092321)) (node (lf 131405532684431) (lf 945860934235734024) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926620893241) (lf 7748515293456293724172) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 1155205) (lf 107212853608476) (lf 1155205) (lf 1155205)) (node (lf 129754989936804) (lf 85769960718364) (lf 129754989936804) (lf 129754989936804)) (node (lf 118211661586583) (lf 1062954526426628132) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023647) (lf 945837291111841812) (lf 2023647) (lf 2023647))) (node (node (lf 1677910035) (lf 113260637093966) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487963) (lf 12885884992) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101304989) (lf 1098987168514752575) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 9002956955159259398182) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 1459212463387459588) (lf 1008919572671791182) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314408036) (lf 7969759126551875895304) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293521) (lf 882808886426894396) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188963496369373188) (lf 13087408144) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 860278797688422412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980598971) (lf 6936714443421567451156) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973581) (lf 13087719478) (lf 1140973581) (lf 1140973581)) (node (lf 7583686673) (lf 11677630510) (lf 7583686673) (lf 7583686673)) (node (lf 66526963769369) (lf 1004423674323501094) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050849) (lf 7969795170742057713700) (lf 17249050849) (lf 17249050849))) (node (node (lf 1253401) (lf 119859854393428) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 134148203995216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244337) (lf 9003001993354556440618) (lf 3244337) (lf 3244337))) (node (node (lf 88521223348365) (lf 117657408552976) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 113257751642190) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 7305757404690416893960) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 891820483728162884) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 9003002007648207601732) (lf 1597579)) (node (lf 188431) (lf 864770301345923088) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 117655798153302) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 8707836055084459556872) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 10939990040) (lf 2885902347) (lf 2885902347)) (node (lf 1515687) (lf 783712104586002460) (lf 1515687) (lf 1515687)) (node (lf 51132995624981) (lf 122605479264276) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304224719037) (lf 7305739396888977145876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 963865985822670894) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004421476508172344) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178765) (lf 891802891542118436) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394325) (lf 119859854639194) (lf 119307817394325) (lf 119307817394325)) (node (lf 516151) (lf 1008906380142968886) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7969939306820854759498) (lf 10000375941)) (node (lf 1826959) (lf 963849493148254224) (lf 1826959) (lf 1826959)) (node (lf 129755929673868) (lf 860285394489851912) (lf 129755929673868) (lf 129755929673868)) (node (lf 2064629) (lf 747674509326467084) (lf 2064629) (lf 2064629))) (node (node (lf 1206980094371930122) (lf 878301993364799516) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8633913991695749628042) (lf 864776895999770652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102762974726248130400632852) (lf 1004410480049553444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974943) (lf 7305793440084505690132) (lf 974943) (lf 974943))) (node (node (lf 10182981044251920580612) (lf 107214866645050) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 117660227125306) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1004421477313478724) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 7231952430489609371686) (lf 3391773) (lf 3391773))) (node (node (lf 6107144219) (lf 6715299469142098378768) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 8043744292016778559552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 6936714436824497684488) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 990893079265935416) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 8117540285406610391122) (lf 11208351879)) (node (lf 10805780625) (lf 783709905562746904) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998018190) (lf 972882532000006152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872496543863466033208) (lf 891789697402585100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3154255887) (lf 11678277678) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 963856089681149980) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 1099000915631702052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445859000902036996286) (lf 7969939277134040809492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659591) (lf 981897979403911246) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 6936804527508742930474) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613957) (lf 8043744299713359953998) (lf 1613957) (lf 1613957)) (node (lf 1639378441600868452) (lf 9002812823478508863496) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277139) (lf 891816085681651772) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9731907719) (lf 878304191582781456) (lf 9731907719) (lf 9731907719)) (node (lf 160531180961796) (lf 864774698855563288) (lf 160531180961796) (lf 160531180961796)) (node (lf 102158438020456222074355730) (lf 945832893937762316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250171) (lf 7969732111551181389844) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 167133283991568) (lf 11677925422) (lf 167133283991568) (lf 167133283991568)) (node (lf 15101272279) (lf 882810541734133802) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 48929945329673) (lf 10939662420) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764448) (lf 990907373118521426) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277107) (lf 9002839868166017318962) (lf 3277107) (lf 3277107))) (node (node (lf 121508719763613) (lf 9664659472) (lf 121508719763613) (lf 121508719763613)) (node (lf 13356277897) (lf 1008923970718318676) (lf 13356277897) (lf 13356277897)) (node (lf 7584211053) (lf 7969840191345168711688) (lf 7584211053) (lf 7584211053)) (node (lf 3440987) (lf 909834882237677636) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p30851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf448ac439584b60e5285cc56b217143d613d90f4a1930e9c864519f83124676409873790861cda3a4c74904451fc640c87f08f0b210c3c2425f84be04428cdc1c90411466631983db106f1ebc41b4f4f822e44ba744ce891e9d465e12d83bca32b09841de519384c614140da519180ce0fe28c7c0ef01d600921edc3c307b546362af86f50aed462e37a84f30a7604dc6d4910523153d2e7a58497096212b47624f4b9e9612942508ec69e973b7c25c9010891b0f442464e89a31a3a2425c8f4aa31b12942508e86a31709241bc81bd03d146262529012a30b1bb42b1918108ea1fec3fe885b10a2203c3f591852259461e0de8563230211d43fd87fd10b6214439e87eb03d2461610a84cea3071bb4278853b1b52092c40d81e90e8b1e943a25181838619bc23a85188af7157c2bd517f89ea13c42738a90a2fb0e9c0b38330a2f7092c29d91798abe1bb4896865922ef204c420c843108136a62af824b0a7615da0f0d1771b5207840f18d9a9b5336dc0ee8da8a2ef36bc6d081df1c0145d6765901d0932405a8b9cee9203e128c832512f878600dc09f912f07b51236311848c9eaf071c06382089e9f3a347ab84a31e9d45c675e8fef09463f728b7c2630a0a06c2246c12d0919308e29a853b184545b60df84750a2d45ae1e785cd0b4145a62b3850504c61bdc2c04371874a0dc28b3c225045e06b28b2c5bb0132165415788210ee31e643b85163845a08ec0d65161a2aa0964117820ca2bf048c247515da2ba126c2498f1aa2bb3cbc2538f18a2b715ac2b38506a2b315a42b58488a2af0acc1b7430984e60c228aac25903592c3617b8b0ca2a70f44091848ca2a319dc1b8514f87a2123238dc80d0e353ff67fe90050892403a1b9c3a506e545360e4820e85df0ea4177514b8746096c1db514985d6451e2fb85a087af0f0c1eb514584e2026415843bf8df60efa8a1c101020a367a8a0d14122862cb41a18b36a2870cf41a08b56a28329cc531833f14cd44fe3728692a27b05a426e513b80660f7289cc225045e06ba89bc27101420ac21eec5a507b91ebe40687aea26b089411781b48e5f203439751338d4e18fa898c3c303be4304878912f8f621cc63cc8730a25b13c42bb512b87461bec13483baa2531bec2c151278df21ab2892c6fb04d20ef21cac39522471be41de51218dd20ec288fc55f0de211a42bc511d878616941ec511b8132436a851c5a3214544663b48750a22f0f342b6856b07f1161637d85848ef30284157411390921de2086c113045204322c2c56704d216120dbc1b7201a16a482e41b78b46169480741b38366089c0db4491825a1242193c39f064d445601683d900e6444e38a87a8a22300b40138e54a21f00b41ec510d879a018407983f8a2170094847831106694426115823d0215441e2af857903ce4416408873f90a21cfa339c169036919c633986710b41440e13280e7022144062e385faa1ff0e8c1df50fd837e146a22ec56d01e6117287dc7a1102f206440b50f987261aaa87bc16704c20d2c0da50f58c4604b418b50f384ca0422109c6130b4108461088225042543c625c8117028143be2d8805707d943b614190eb80ea43a63a9871590961c52873c03f21cb08040a850e381fa02f2870c8250ea9437e3f4885b0e65437634385dca1b7009c07f80bca1b31c043d350d78b2a208c424881ca1ab1a1c25b86349f6f109c7db428584da00c414250d38b721762868c6890bb5433e1ec85dd219b1eac412c83b1049432e0eb814a8e131c2441a8634a193194c0b983348f7f1efc42487a6a18f03f46f650c58f7e21243a850c38336064412050c18b5200dc25c83dca17f18843408318a17b129408c8140a17716ac14250b98ca605cc26e50b78496088c2bb874710b6203a85ac7570e5b20b439650b38f7e212438f50b183be030a857c15d0c8e063433090ad8e72206442250ab8452089c17786d5066d1e0e1cf815b0c920ca4330878310b620f20a9c6750a4905360a980130299177e2b385848bb7177c2c485daa15316e42ee50a7823e0474120445d8bf21172176c3a905d91ac62b685f908c11abe35786c30d61420613d90808ecf15b422e47118e221d9a3ddc80d0f751ece42487be8e031c043d9476990921da2852c7050f81428e34485dc9ed705a4120478f8e221e3a3efc5bb0b723daa3dac7090fbd1dfe384877e8e0b1c143da50a18f8620ec3ee475f8ebe212c3bd509f8e1a1dba84ec5dd21371efc4248822a133212c3af42e987520ba23e3c3fd1cbd1c3638687c6a12f1d7c425876a8ebb21243ae477d8efa1db641d876ca12b048c0a85093902a1cae418872aa12305b40b88024a11f05bc0b58024a11b05940b18024877b0e8c1de508b8ad2106c22e50898f22216c426408782420c5a03ec07d010e0092843c4f3152713c42728a92a10b28dc51984eb145d420e8418493094e3e92841cfa709363f12840c1210c320c5a83fc227045e083a83ec25902ce06d283dc2290462083a141c26d0505254e13b830f052d238e36586c303920dc2440d07b12a6220417b88e2a0f741ec47682f3112d41ee17a82f910dd41e602f8063048127a617a82f913d141de01f8150a0eb0f0c25783d69c4b41d483b80270056389283bd0751b5600c46cd5075805200bc01a8d9ca0e7167c2ce808501160092838c2570761) (ReplayFast.packedGroup 6 0x1bdc8e151ef8b5a00e41ea828323db1d6c3d85103846e06b25bdc2630b0124668478336816f478c5c680b7072647b45ab49178d0214a23c5c261069e43fa325c08f2205033609b8188818b03340628024816f02dc5c645f18c9a058426840dd8cd206f41ce853d0dce092c2af880f10221e4439f883506c20d7c0f481eb0d2a1a4c88580990b76182c08b85d910461da40898595055e0c2432585f1103902de55a8b9116f62e2405b8b5705f202e205bc0b70173478c4ff40b7870a2d1c33481bd073a0eac29e86e70496157c1bb8919122e11a48dc911f016e02e4407881110361e4439f883506c20d7c0f48695227e442c2dd860b022e47bc06e878b0f4e20cc8608633026e12c41a38fbd1f4603f42038de8a3e3059c19a51ef82261654184864b0bd2207206ec24b0abe246448b834f069229cc59b813702b618cc3a5883301ba1bfa8f6c2f913fd46ce2f591b2a3d719ec8f540e581ca04428f5c1cd06260dd28f4c2b305d92dee5bd8b8ca3cf1fec39e4b7ba3c627fc5bd86fb220d2dee55a8b7b220f0be45ab4b7b86ee09a42c290ff070a160c271850509fe0d245a3854914e62dec5b88b37170604dc32691068e931cfc3a451e5884a10fa8f1c0d123b9478634a91df8e8a215a8eec08f0219476e0748110a3b3070c28d51d7845208dc0d751d582ce0cda2acc25d0ab2160a8e9c1cb0a4d47462f5844ea39f129480351cd8ba211128e5c6670a3547263cc8854a38f106c29351c58b4e468487085dca373092c8dc51c384d2160a8e0c41b08b946fe1f8845aa37b04dc0f451bb87e2117c36a84dea373447c8dbd10503d546d687d8578a367038422747358e7e1cd28d8c5550b0546be19d818ca35b06fc33391ab88ea14628d4c5f905d9469e3da87aca34b0e1418c51a38cce14628ccc83510b1461e11b81b4a30b1a548c0c83510210efe1d183bea2f714148bcc2630bbd45d612e85570b051dc63b8874ea2db2074407405b83962e0a02cc05900b609023a6c70b0e9945961118820a2af16a48cc514987e2137a898c6e7225b14f42bb51298f2a206a890c12d0c460c6288ac00f00320542887c0b50219442e34985a30d29441e29a9186a1fb09c48b250f1874e442a85bc55f216d433e1e190cea1db191c8c250dd89e245e286ac3a9229142ee1259106a1630f0c88a50af805643b2855c4ef215d41d6278917aa0e33d2c8ba48658ac245b2431c6ed2259218601790b08f070d043c1485f8b46435242dc5a321b921462b09180909f0ea48ab484b8ace44a2424c39b22410f761e183dc90870f0c887483b806e44c23bcc5bd0ef120c62b090fc903308ac855480d806a42ea183c03721e109ce139830684ff09b413f42b184e20ac2157c271055d10661e384188af3157c2bc43e7878a0f9a1f6c3c507d90ca61cf8328851f09bc147428d84de0a32145c26f051510561e38414850309b4140430b84e60c2a400c39b20e10ec61cd83b087b30f0c1ec47a5806e41d21eac3c307a911ee1e4847a87d30f141f443eb878a0faa1f7c3c507dd11de1e4847688ff0f2423f4479879211e228bc5610a2d146e2b0851a889f159422745158ac214523a5c7a50e951e8e3d287a28f2b1e943ca47898f4a1e2239dc7a50e75088e40c82228fcf20643f3474390321d0a3e8c8190fa11e6640c88008e73206439c400d8f3200323adc7990eb51ca63cc87288e3b1e6438e470b901a1c2a3ebc80d0fad1c9e4068726905f20c441747cf90621f3a3f2c8430fc91fb642187ec906b214442747fd90a21ff23f1c8510fc5207642d881c8e1f216c38747fb90b61fea3f4c85b0fd11f2e42d87ca8f23216c3c8482d905a20d2404c82d10111fe641687f88f2f20b43cb478d905a1e32403c83b100d1f5641d87d48f8720ec3e1477790761dda391c83b0e451fde42587f68fa7212c3e9477590961dd22cac8490b291bfe42486fe8fb321243ec46c190c21b0242ec8650d81216642e86c09043218c360481f90be1b0240ec8590d81165640e85948e9f20842ca474d903e1652111c74d04451d2e3a782228e8f1d2c111470f8e8e088a006c70f00191c2e385800c8e0f1c1c00647038e06003237fc6ff00190d761ce835c86bf0e741af4361873a0d8228cc5610a3113362b184cc899f158c26744d18ac61342228c56508a1104e1e38412882f0f1c20b4411878e104223ec3c908f915de2af85768ae7157c2b945758abe15d28c6c2572319054e2b48152877f09a41df513d8ad644f28b5c27922d545461d29150a2bf0f448af511f84aa447a89bc5bd226d12463118490a1830f0c86051a18b4e0a1285fc27b217d43be1e290ee85d70ea417542f187520bc2230c56d08c114862b48520884b0f3c212408784f6021a22dc56d08b511662b6845888bf15b422f4333874e0cca19bc3a7066d0ce61d3833889130f442444375874a0dd21b7c3a506dd0db61d2836c852f09dc14b431584f60c5218bc27b062d122e1e8848a89c315ac27044df8ad6137a26ec56b09b90cc61d38330866b0e9c19a431b84f60c6a18cc27b06310afe13c82be87f30f341fc448f87a2123a26cc56b09b1136e2b584da87730e8c1dc43bb87460eea1dbc3a3076d16062b385808a5315a429445258ad21492291c5690a45149e2b485268aff159c2bf457d8ace15f22c1c5670b0546461e69190a2b3)) (q (ReplayFast.packedGroup 6 0x54400e92d6a5b30d542dd9144a5af0e941d48ab5057d4b561d283a90c7a165c15f8ce106aa0c2a969c0b50ba21b4c365822b046614ac0f1868d041e1ab455b52d18e5220ac13e8cab074a0e8c1678cf925a20e6434185db0c0633ba968c3970c7d4b3e13e82a519554b363918754a59333b42e682be84fb4b24674840504fa0ea41d19109969a2bdc17a8b6e84fb4b24674827d055230f401591090eb209fa965c6a50c7d442667982a9187a1f5c8848cf919de016c301810509e211c2964c27d055230f401592c78b5a4b169608282a587185c31d52c18eb21ebc1ec52bf840641da95dc6a30c7d442661e86d30d9608ac1198433086e10a467a8c7719de44242c1852701fe27ec4fc852d13e94ad65538aa506f62ada85ac035027e42d4141427da56a08e4115827d012206b213ed2b504fa4aec0d182aaa57b195402d52bb847208ac95cc09103694ade308811b08f54ad667283a725670e8c8a052b18246053a957c82d0ead4a0e2779282a55b0e74334881ca4ab08a41189254a55709e413b82eaa5531214270461d8c421872953c6690d294856012918f24294a9601a827ea547091c0f552a185da0adc2d0529f8d8a137a94ec2290ecd4a6e0b481aea4b70954070925b0af54a6613083b6a52f00ac2d5929580ee4a4e8748282a523444c1eb528f83aa1a0429252498dce4922946c26323631bdc8d8528b837a19a41af484b84d2212a944c2670bbd4a1e1c883bc865319340b08328a50b14f40f5528382ba191c26752818b5a0f6a8f0c37d23c11af64098815108220bc33086bd0c091e263c4881aa36f092c0df8531236e15da939c34124e549fe1a0815b0c920ca293ec4ef09ea2ffa93dc17309c147ce12891f2831b09440c652798c8e1972939c15b24e549de0e28208a4eb04ac0938240a4e71bb412884f723e549c63338533227d07260e48372a4df072c2108526a4db2f6c2328a3697ef49b46148a4908ca2fda936d26d08d2119c5f9526d948a118c515526b8bf203cc22f524182c24902934c08f0221476633791d8a4cf07248a852658c3218ea3a0c2b306e506160de839d048e1d040f280f701fa1d1c39b81848e831d0439e87370e1e03e40c2526380a20a3a921c5f92485498617482370671497e3338694a49f14e4927525d82d60cc292dc44f24b31f3c40a525781b20e2c8a6525581b20822925c53904a2492a929c121062949460b984dea49f44fc8c0911ea49b05a426f524b89e649262bb91810d25491e8c782eea48b0f441e78522a48703cc17752418c9a0c9a91fc019029148ee20d923a8e6b1cd40f2523d82c219348b2523b8d861b1c293923984621d9a91bc34921fe46a636286c7235148ce8ef81eaa3c306f433491e103d548c639b8746a45f06940a6521fa3be1a4a8f3d1e703d5485615a82eca42705a48a452038462149a8e3c4f3146d467614882eb05d21b548ce51a985220bbc8cec237066d46161c2922e9ccb0acc5c6c0f3235102e605e87290f6102de385876e80b702e45c6805b016e0be4234921297230fc422f4b89874a487a02cc03d00b200925c1c3f108b12dc67f98eb709723f625b2d1810aed2d5e33a91c6968f0fcc22d4b37849613cc09b919d1b512bfe0e5854d041d2ad62cb863a80b7016c06891dd00b529ce3f6881293ff04dc0f3429b8ffa204202dc05b16ae27fc17c8b8c80b727fc14d80b704b62e341ca914b067644945c4921505ee2bfc1a4834f245e2cdc5398b47073e056c06c8b910abe02dc02d911f1026203c39b87fb156a39945c886690aa22e0c5b8863f038614642798e69094a062255ac0f701fa1c3c0c281b90262082214dcb8d13fe2ad414d80b5016e44945c49203016e0bdc57f922f168e44945c49215223e2d948c2522fa40a0acc1de822504524802905c6cf23d1461688f880f016e3fa48dc9185037206fc0de920b17050a6e05b91251712480c05b82f715fe48c45a391251712485488f829b16cb203c91987fb01c248bc5b25231a40a48c491ac229077948ce05b91251712157c1ce81bd06fa1c3c5c891950df229cc1dc815b06922cda918d20505660ee416a829905d10a6e05b91251712447c40782f715fe394c7f480fd1bf6461416a829b054608a41db51858f220ab41598b47037a46141b08b910cde153c5c152038a7a2e442f29202a45f11742fc80f3081e106c8f48b83168e19bc41852038df2480a916c7e9101e15ea905d20b168d0a6e174829b05a947f60de91fca45707140e38024a3fb0df48fe52298396083a8ced19d031d489e36286cd0d5948962ee92238e5220aa910c64f0dbd487e33d83710c3b187436f521d84b6453290dc6c705dd48663d09217902e15ea90ac0b704a60954909cb57224a2e22908c67f06e5016e05b852b0a5e016c107520f8dfe1d44141520d848e482406ec37d01b9482e3408372a41314f4903c6e70af1465637c9194a40b0acc36186c706e608c48f45203816e14ac29886ad0cea2e0a900d1e90d9e0dca8c2c53d037a19a48dc9185016a174405b82db055a0bdc57f82b3168e47fe0de91fd8cd20d827b5c56b1ed547ee41a879ca3f3051c0a28024a3ef140433945598dee15628fac6fb0f15441e2ab825d10951d3e394874e816f441c05b80cf23b9441e5c689ff220e0e4405b51f38af646740c651858de2461488f51c38aaa) (ReplayFast.packedGroup 6 0x10a4618809b1899310638d92e298730a7c1508c41187243a495246cb84fa0a7415083a518a21b2c1414c51806a322c61a46cb8d960e9413e83a707520a5c00c829f054233d411c86d90eb21cbc3d78c51188230d4635803507b23124508840509be317c0c0813f0932315c61fc617229d284608b8119142230fa628c27d074a1d6438d8c39074e0ea414e8c8b052e012c67a92ef192e041464d4c39874e0ea414e8c8b052e012c14f8c508d970e9413e829d0d96322c14183a50d961d643d788430e360e9c13e83a9053a322c14b804b053e30e4628cd1700e930e661c86cb074a09f41d383a9052e012c9778c9298731b2c1d2827d074e0ea414b804b053e0a8414e8627080a31cc67746cb874a09f41508c35006a0a0c3ac87af2182312420286ca874b09f4150829d074a30e42d58c5118f231246c292c498f330e40158c51074a16ac13e83a707520a5c02582830eb21c6c3d78075108604146994c51874a30e42d5827d074e0ea414b804b053e1014365802b05061d6438d807500ee345c0c181051ad51b2e13e82a118be0a7c620865519ea1b7411e86cb0456117c08885df17ee3142639c183252d30e61d2827d074e0ea414b80190096003c14f82a1053a33d411c86dd047a1b2c1158cb7187232f420281b519a219540a5845f199204448ba8bf6987330e42d48d8507b21ec438e8075020a3322506c68d19d90e961d3827d07520a84115829f04720a5c00783a5080a06d497343a5874a09f41d383a9052e006400782a1053a32f4624802b04fe1d643938c4902a2075c50680d918f1283607e8cff017d0e9613e82a1053a361496383a704fa0ea414e82a11b0a0a5c025829f074a08f411583a3187232dc66d8caf02124bf463980750e2e1c7439187b11086169466b92cb19760eb450680c306fa17945104caf874e09f41d4829d210232cc14b8019001e32bc8728cba995f09f4150829d187233d4660829f196e0e9436e823d04560e8c1d6845f199204440828a0d142a0d542248caf25ae33126c2c039005a30e2508c3a5074e284418d86191b094ace1d382a1047208ac14f81ad256534ae88983da99ff026404d8cff25ae34aa97ec0fd18e54bee01683db222601d297cc2dd05aa171415f4d17820a345a976c02725d9325e03a807b00a605f464b47ef8f9e1fba97bc15d24f24bd68568188a5e70be417b8b069e9f12e47a752f180a601da977c03502fa4a52976c0fd00e94bae2cb8638a5d3185c8a952e78032053a972c05325c705f403b52e1814e0afa96fc20705ad4b7604c80bca5af0e941d492d58b9a02c415f52d18fe2208242fd2af10bd322e01580291915485e90b8786a59f13dc60a52c98f6a1ee2854c4ef09ee28ea6c8ca3f139613b45224cfb8aca038c1114cf9937e0cfc4e0470b8e161d6267ac3a7075233ce033829699df364462f8ca31a3a33440be929699db169c14190e1215133a63a887590eaa1ecc3938825082a02f423385d899cf16b4672c039258932ae0c1807698ef026c63b4417814216f420b4c8f8136030263bc7590e4e030261ec6170c6d28461d283a7025a188c18d435b84fe4b3405e427d86b609f46558239047a08ac15282a719ca30f4016802719d231dc168840519de044467c8cf3036a180c082818313910d6e1ad8c8f1422339c13e8cab054a0a9c6728c3d047208ac1d1833b075a05f40d68a6694230d6c13e8cab059a31dc13e8cab25a22842671cb5519c30bcc57e4a1184fa32ac15392cf19ca323c11c823d045630f40d6810902fa26f2369c62d00b50d6e13e8cab074a0e9c1d483a324a6338c508835b19f233b41678ce119ce0d5459d8af305ea2d121adccf5142233ec1d286d30d960e8c2e8835b19ce1aac3448b59156e45161bc8b4886b7284467d85a30ba233d41d383a524a6338c098827d19561b4c36583a306ee0e6434186a919da0b346708c770b7602642ee882310521da439382af017a4b4c17986830b4616ec2ee8827105a182c1d1914506b618d431891830aaa2d4a8a2c5bb074a0ea41d18b3b15e6451417a87691046175a67aca11074e0e949298ce304fa32ac11e822b07520e8c6768ce119ea33e416782d119ce0d5459d8af3075a0bcc67289ef0546042267ac3a7074a494c6718a1119da338413e8cab03ae33ec2dd92c9059a081463b8cf50132216c91180c0a593174467d86d3074a1b2c67386ab0d120d545a44ced99f609f465586d30d960e8c16282c119f21aac673868916b20eb41528ce494230e9413e8cab075233b450881d725aa33841618c770182024c04d92c8a5ab075c96980d918ed4b4e04c80c0942309f4655804502a200740a692d319da0e9c1d2925319c60ea431d8597057e338450880911879284613e8cab142231dc04c90e2942333e41d282cd01a2339c1aa8cef0c06041450852d384fa32ac1688c77058a338404c8ced017a4b4607e82a7187933b613e8cab074e0e949298ce3045608cc38f876925a2339c9698cf9058a0b446708c7706aa44dc676842d19ea083c0f18aa4a5a74b4438f81130ed2339c13e8cab074e0e949298ce325a631dc1618ce106aa16ec89b82b119da002c04992d7074e0e949298ce30c7a181c96a52d78ba21b4c365842f0d594b4e67383a7074a494c67192d319ea4b6467092d70ab618fa96dc3ad068d4b5e13e8cab008a))) (q (q (ReplayFast.packedGroup 6 0x471c52253c980b6192437884f704a24c429e3c71300e94f1627b9348a787040471c53c18c92056c8b253bf9c6e03f46e153bd8dda094427b857aa77710ac22d53b9a19a0f729dbd09705194ed601690cea433095c90c53b38a0249329d8c70107d94ebe0148dc0a757093c9d553ada33e15ea9d5c4f724314ea68538148a1f7463487d8800a4331bd490c8800a74f014c9cf53a58cde45b2988d3110af54e8e061857aa607192433040c39026192498140bf8186000c05f539f805a4e7a9d0d0d910854e7e03a911310854e768bb857a905f039c1744605902a20bc302539b85ca17ea388c71107b14d5608b93549883169c62052f789de4bda90ad2ab24294a868a392a0a1e31674878538d8c9e4e329adc52d26b54cce04c9332a73300cc1ec509d8dc6427267dc02719f5496e232925aa50b092c942524b8dce492a876c4eb21d945fe2569392915b092c4564a97a2fe2a5a916c4eb24592036136880ca72f00cc1ed51ad8a6a46b2432c53510c9218e2af8862a6e705bc9b952a98c9e4aa2945c37d251549be2a8926e95ff097457f5209849648225abc54f16ad47de13191f6a2770f0c89d477984e21de2400c6f510014e5604c85bb055d4e4e2d483daa72301149c7c20502a14e362cf859d212200941fa84dea717429c0a85389883e03b422d52518ca64942943c25b250d4276278909c864f1924193538787164e1615990e4a70715e492c8450a70310dc086537f839614929bec25d0afd4de633c9378a6f708bc113820aa6f3072c24085510a49171e2e38424a6ef16fc2d0537580c209029b9c295066d369e9b981050202369a9b9ce1501fa398a9b8c61d06314dbe1278188915b14c42bb48ab915622b42d0536d8492094c12789b88fbb201c3ee536b954e2d349b4c13714cd421e1bc8ab0983b0de45564a97a10e2a5c84384e918394d9e2fa85a0a6cb152420d923b0b06089411485270d9e1d9a9b1c0e108ce17ac228536184d21bec2c0535f8d8e1b3c3545351893212c425793511a954d76512846314794d6e2728851053615d29acc24b03d54d5e19f833d152d4d563058308a45b1bb4128922d25054d4e26292b6a6a3456469d534f8c3218e29a6c17722b54d2e3f4883ca6931bb48db534797b2302c2328a34a68b080c0a6534380020f6a88cc26d101a44643bc531d8956127c6be52e584121572936c02925c930362b5856d2639300e0908150951b159c2b68c03181a2a34046926c9863046424c8c30a68308040a652afa55e0a0a8b1c5670ad604c48b18506a67f15b45ad533d8eba1c4a99dc03f029d49f699d927d14dd4cee27584f714d94ce62b4856d0152109299bc23f045a044299ac70121dd4cae06c814c95df4cac577533383c60302998c10125b94cbe1e184b31892433489d4cbb85c232ea996c051215d4cae613853118554ca60d08148a64f04840a4532588924c62991c1d726094c1e10285670ad24c1a990c31f19d54c7e0d2915aa63b33ac8c88d288a2349ec69d450f8a22143c8b24cf799ee46446aa531b8a722e1298bc12106314a0632c8841103d300e94085670ad64c5c60152818ace15ac940531980ae16c41f5531789da303298ac7c319ad4c4e12886ed0aee4c468bb8660a3ff0484022814e8c1f05dc0a64307840a0532006c60b0e6216a41e18307022e18d43198245037e183c18583090a6e14641be815b0ffe200c3c287950e9649fc00691fea59f159c2b5856909de4b3a2eec7130e2e1c0441283eb0b0e1772987c7090f59303e2b3856915b230242988c0ea19f1694867530d8ad215b4985c0b10b9a1092984c1210c320c62983c6a70ab94c16341855c8e5b1cb43d687a4a607210433053018bd603848b244918ad615a424852ff86720d4297ec121029d4b9e2d4912ea5c713ec96bc7f70f514b1e2328a2e817701cc05d87230e2d1c1e3918706a5274a4c03d52c585c20a32959c49524f63202940c4f724f949ee2b5856921d1322625c84a3191232048acc61722b143a6091848a89230f4424850e58d0207541b950a98b72317e2d28c5e8c1f183c334830aa13b157c29c862d10c645dc32e4d85a15236426b5c057051933a604d85b919d134ce39687249a2f19d42904cff872e0b7267dc0ff018533d634185da99df026c05e4cdb839614a266bc09b0b721052668c6770d55332684c8702998b194c93d4cc1813616e484e8414997b0ae40e8836c99770a3417f87770ec132de01c9280996706bc15481b0995f1bbc1d8858b0cb9326e08d8c9a994716b401c82829937184423e4c9799f62082649c17f00ed3246005830a991716b401c83d898f316ec2ee458b8f46211a02ac58b07b50036137809d00aa0032639d11300ed1c4638887b097430df45d04c5798ae20a42ee4c6b8eba0a32633c5bb0bb1317e1ed90cd0bb1315e3d790c098a30b841d682fa989b014403b4c498b76216a620c281187343842ec4c358e961fcc9414c31830204fa52cc7210e2a01d2508c2f316a91b2e38f87b3082916368528414874b0bdc17c8a5884fb09f414e829f074a16349598cb68b1b0e9413e83a707520a5c025829f05420a7462886cb0b5a09fc3ac858d0e36324c61a8c91080a32ac651458d84fa0e941d383a90d9616ac61c85a70b5a163414e82a118a209b414b801900961d443ac8c411422312463386ff086e) (ReplayFast.packedGroup 6 0x478c44094bf05ae0ddc1a8829f06760e34a32863915be4db4215814d2886180c70f810529954db6a628c218c0651fa56fcc2d16aa4db42c594ad0c8e43ec610853d15bd52fe1a886d504f2172405394bf0b420c3ca68822f25fd536e06b8024a9b30fcc03454c7844e0cda672ce0b19ca371aa62d00920aa339479354439e4e510c7b890391db2446482b54bd820a531aa3fce1f020a5312a20c2f728fd4f2e36786d52881293e528833f149d2d960de9424935f1b7436d86d50672090409293ca825314f45b241258dba1b6c09281288de71bcc1d84955815a52fa477c9af12aa0bd4477459b8b3617eaa5dc6ef0761525e1ce93a4a7bb46dc61494bb09e652f28dbd3dd27a230a427994ba9627525c27b84f505ea2c4a5e4cc29154246dc5e454d781d2116aa57d4af16a930b66168bcea9ab1bb43778bcaa9a704dc57b544f8c8e513c941458b8dde162a882c1bd2209534636782c706e252faa67c5a527ad531679a901b0b5a5312a66c075005600a473f54cb9e6a41b42d594c4a1d700ac875827ea993385482a8f271f7a169c996829f1ea54e9e2d293a6a98f371c70f8e0b19cb169c6724f5180a601447a854c59c3e3cd49968f58973b191c3248b9c985b30a455094191859530e12b824b04a229427bacf5905c23dd297fc29f25fd53065598b5506fe2e3aa5fc5c9057d2f1e29a8bc6a97752ec54c54bd97760bd458b4aa195422b1aa5dca8105ea2982878d37321e11acea2a86b2a8db089ca3654b984f209d416c54b781a20432576c2db06e20afa0f6c24b03d92a8655082f515d952d69e68aa2975306fc0de8ba89d130b8474454b38f7a1c7403c4b318c8e2cc2a58c5a5273d52be5598379168930a66148bcd05ea2c92a56cb8705ea2beaa55c00f002203d2a54c4870a49529e281924ca94b140c3394a5b89d6296aa51c123029152860b992370671527e00e814aa93b0c3c1a8549b84620dd2a4cc62d1555525e27b84f5176d52561a094808f3f0d0c3cf5493a1124a9a3cfc4f50f3d5246279853b2865523e5808af11536520457b53a58abe4e94456548da3a62dbaa45c531037e42daa44c3d1251e268aa43c34115e1441629e9105250951fe54d86eb15ee51fc57d54859022086439f81e6a5eb4bd43305483966a2acc5c78b6f29031b8c12284f5026e18b4a3951998cce46621aec24b037a5034894835ca8ff467c10c9182a8fb11f43ec8712a30704dc8c1547ba33e28da8bbc34122ed498613c827704f64982a3cc3f9081951de281913ca8eb120431253eb8b2e17ea3cfc137049e0dfc29f88490f3e1e8439b874327d551ce0ad8649286d51c60de870ea8c318b429c946110c551b611b8110a8cb1b3c36a830f28ca0ce28bbc251286a45dca36435f8f260d7aa37d177286951b627b946b8dda4c0aa1cc53f287151a60ad919ea8cf0a5c1555465845e0dd284ec2512139518e13b827b066551868bb865ea7d74fac0c4545f909a1a4aa2ec563235a199ca2dc7fd10b14dbe371862d0cb949e60b9945b198942b6856936e8cc72104331862724f1516e3118338a8b30a4c0345457807e052a3afc75f061551561e883cd09b148de13d83d10c46168240cc349246e0a4440c46638c9a058436786d50fda1e14331519f89e6094409b919f1b51514e1fc80650671514633781c30a31513e3f4883d0cc120be13c8277105d1ace84884de8cc7133c92084730606189232fc6630d66197aa26c4ff0b09512e3168692a893092c4e854478a9e149aa12d4250ae951162398528a82f137ca0b84d8a8873d4c1708f70a88314a411784e0a87f04dc54d543d84a2056ca19543b8cce06fca1cc69323bf477c0f446978dc61a5c3314b6596ca4a9a9d5c3432755503e37391f2a3a7094484e862d0d6e492a2a9c55323a51c1e38380c08d2f503c34b5437a5ea1972a1ac4f70dda15eaa19d19f0ae950c607e8b36a85f05cc19c542d82c2133aa15cab3026e2dba882d1050aed50a6218845aa84f2a8c09b8b2ea84b44149ac5423970e49cc59a54218dce14e42bb541f89ea2ee2a0ec5490af9506e23a84cea83314f41bf90faa82f05b42475415843242eaa09c15b064d1c0e38a8702a36b1bd48da8800a42f1bb490b54118c8e1342a07c835107d485e1289216a81b1bc42bd540b82b6062239ac2450e6a0622a04c54b0a4d485e93f84f7242d501e32483410cc1501637886050af54a4e0159292a46348c40c44129825209021f7c5b107dd500e1708778a80307540e6848ea7ff02642c782aea7fb16dc2ec53fb82e60cda9fcc8410cb131ae6358750988316e46205093a126041a6b5c5b11ad54fde3e88450a7eb089c26f53f3844e177a9f8c7750ea60a0a9f7c24906fe21229f6c031031e4b72966c031017e063e96682828317063c10a818aa7d708640f444bf88e612fa0f6c53d241244140f653e9897247ba9f3d191221a0ba29f2c00107b12d8e5b189fd27c711945c34b9b98222ee419f8b9aa7c3016c4de834113d94f7e02d8b35068229c28dbc6f1236d2a5e54b93dda7a230429edc54f0d511d3608b874ca7b307541ba53d780a24e7a9eac50506a12ece5d984651795162e1d8858b0cc14f4e2788a34a79f4f3c9e8cb8709ee29c29e7cc29153213cc60853cd8c9242729e5c3650631471e8e393cb138e13c44e153cb89ee13d451951c79396)) (q (ReplayFast.packedGroup 6 0x43fc121805b06ee1bb44de89cf13de280427b910495f31bb432384eb26212bd62819212939b0bd44e6412d825a123a56fc05b13e20d0c4de4a5f94be2e62550c9f100b60cfc4f64a9d85ee2a7254cd3f50bbd28265e882f7161d280e29e8b6487df015c1f749df9406277c5044a95952a33e41a1834114052a5650f89cb067a282a52fc2f71605281e500837f139d27a6112858284d7036413548efa6ee424450392a9004909ae13584010d8e296c47782d30b7e0ef42fd8229285123be52d834f069209ac27182a5053e0aa419d91e300b627a447784ff224a0e4c52f8a7f94e229e617b8a5494bf520c12682f70dd62be4323815d0cc2211439c818929a62a6a477c4e314be0ddc1c9859b2882520a2cdc59b11de29862348a7094bf100452f49e9a3c60a941358a5b06920d3c02d833b14c227a48924a618802141c53089e9872627a2530c6c70daa0b5c1de80a7044a089ca6890f509c1297e36382d7077a09e405385c925c2089411382290bf65344a6c845b079e45ac18994da94b7478c52bc9eb13cd286637786eb143928461798b0493bf0bd44ef49e793ce2772503c0f121220fde1fb806893d7338c17c82f715e927a64de89e593da273c4fa94811401278e17c8b3493c31b3c36390f884d70364135460d93d60bd4525450d85c24462135c26b0b0a09ac363850d087215f2286d1e304d61b1c28689e113c63384306941f0fad278e8f1826b0a1a2784363860d05ee0be43eb84f5160d278628691e304d61b1c30687d709ea2702286c50d13c20bdc50849e18a1a2bf417c8af48a1b478c13586c70a1a18368bc83a48a1b478c440829f02ee52fc4ee8f7513fa0cec15282a90c065322135c2a50676478c36385e70daa09ac2e882d30b7e17ec306834f077a090c11391490a1a26ee54b89bb05ee2c6c2cd8a5b0d6526ee6728d910b3613ac4e2450d8a1a26ec2cd89e314e126ee02d89bb137f2bec17b8b869377278c4dd8b788a1b26f402d89fb13ba27dc1d0850c8c1b09ac2df85fb23c61b543eb8a5d0c1a13ac27b83a5242626be4f089bf13c918362df85fb05a60a94154833b0daa18341d2834d242626bc1d9810508d237fc2f294c087670ecc4f3c9fd05ea27c2306c5bf0bf617442f386d504a21bb430689bb13c20fc426f815513c6279c1798ac5233e2ee24f3ca9f233e2c524f1c469280927864f382f705e62f0a4ddc6ed04a242ac323810528de1982306c5bf0bf6179c1d983a10a1a26fc1f884370819143637682510abe42ac323815d289e1984422883d102e1fc439c881d0aee13440c4850d0c1a127c0298131023251f4a6643b393c22734a0c85e513d509ae13583b313760d3c8f1859b0d6613c44e18a5505ee4f424ddc2a50676478c1d287d713c627a44dd82f9140d27a627584f113d20bdc1798bb893d3179c36a89e7249a0f841f885fb0b920b5c1bb8b0705f2200458887a101c211949fb49e796120be458e49e393c6279c52149e389e227064f18a1705ea28d24dfca1905ea28f24ddcbcb05e62c8a3ebc7d713762f3c1798b26937727a458647d7963e29221d9c26b054a0a7c154833b23c60ecc1a4834f0b361acc47787d707fa4bfc4dd810508d237446eb82e114bd26ee4dd89c90c063dd23ebcc2128fe1f5c4e448ef8dda23bc12a857b102621049818a7905ee295a477c6ed137226fc12593a28d672a6453082f713950ece13582a5053e0aa419d91e30daa29fc1fe83a5069a493435983b3138217ec88085c905ae0ddc47781051ba2387c7088e131bae180c22482e1162123be4778603173a290c50e82570b1523be81988ef0892411a4e0c5e7088e27040828c6118ba37446e38e1f1c22169c301931929aa2e743db8661104a20f49fe881c9383111c477860313f923be7ac90331c3e0144a5993188767010c44080b50d9e1b1c4778bf7154230a41d9824b019610ac21a908d08b61ab4118822906ee0e3429381af175204c40f2873f0f3a20045e48bce8d6741547938e150056169c7a89294874b1acc1d289c105ea26ea53fc2a5053e0aa456f4a5da95a2f2c50d8a0785ee2c2a4d7c6ed135e09542bd8813108219849818647173a0be45ca49af8dda26bc42288170af6095ca2449af8cc24c0c3238a068d6729fc4e482f314bd166e52e8a9505ee271a1d9cc2d13d22c3450f426b8d661b541359455054a0aa48f186dd0db62c4c1a489af0766166a4f3c9e705ea286a58fc9e9143d2c4e0bb91b716264f724d7c6c705ae0ef40538b1e8d6709ac152829f0552478c06580d70d6626ba58fc6d5044a089c1d984dd05ae43d4a68459b8196035c359840d07e20fd42cd802501ea424493a84dc8d671b541fe842b09be1acc11b845b0b3509ae0bb82a923c609ac54b8ce505ee2c6e58d8b2509da2c7a58dc4f709de2c6a672c1771b0909ae152829f02ee478c1358ce507fa4bfc16b83930856053431f944326da041470f8db50c0650aa9b6c9fd0c06532a97fc6c70b920b1c2fd83bd04524eea672c2a5053e2b7e8f189afa6da53144fe947f0faf0414672426b854a05dc8f186d504d60d4444094bf05ae2b7c1cc80d701961f5c21a935f0c7649942cf908f25fd1f5e06580d70d060a948f18881297e0b5c1a8829f081a4db4a62947f0bb620a43eb946527d6166c1fc908f00c226baa32c447297a11ba56fc2a502ee) (ReplayFast.packedGroup 6 0x4c6463681c11a9215942b18d58a63307042048d48a623026c20953038ac2158c08c8478a5ff1ecc4024d5987fa3562979c12300494aa627f8bde9ab3356466ec05307d107060e08ce719b949e63ea875499fb184423f41c183820a9c63641c1805a04140e0807500a20a7467e41c18aca157c38b87d508d9027e3b4809f0562070437f52758c220c227bac55b1ee949ce37c83b8a4df009c03a4d8587fa3612933c6f10af14936234846716c11dc61388770a36b095c8da522584c615fa83cd079052d484e48e86d3120547b630f861b0dbd3a0625984b91d010bf69f882fca1131b8c33491fd21121a4a8efc471237b1f543d550df8c2a184c36f45cd8cfe17341b94d1f8cce14cc3474d1d9a3e34741204189826e13a40c490df099d46de32384ef0cc145fe1f89149225f08dc22f50b399de42cc66b512d82ba13bca084a218de22882894c3f124d5288612a84690af501ee2ed9223017d01e62438528800301ec0008078938328844e045c38b861092882d139041544060a381450752463c12081c723f10bc613b82f081030204a2c50ed8a6611d4832509382ce06b2836c6170911411e2ab937ca067155c12e901b8a0a15fa80ac5330c5a45ca7e5c5fd0d1d3dd61cb8f618bca1aba7acc0d90421050e2d684a3023242d209ec143000a04f27a8cb6f169a0be44fa470b8e1609fa560c53b0a5a2b0273ec5a5273139e629690ec8b9317249cd4e1f8cea5022709c3412825384632992789c1f00b48bf45538cea154a704c65327f5375e0b692a89ba319f49374dc1871e499a287c5610a1d36c68f691a09b371bb42bb4d91a19a0f526c2c42729ad33e64c7899d08ea2602671d4a1217133861f8925098bb41c47a584af092a3b8a403c541100e1eaa616d3350f4d30a62528e56972730a45c98e829853128425c8e7c984300dc01c8e7a81cf039c08447718b7a1dc43bc4b0996122f32302c6f10c0a15e25e8ccc50a0d2f3e2dc85bb1ec12f2e1258137292120ee41d8dc8979312642559064978712c425484971dc120ee6e58dc11b3a36ac41d8dba975312547984b9f9d3a3ab42508ea4973b0464251912e89af135c2944b99973212e42518fca97333eb42528fa4972b2e546d88db3094236e25cacb950972128c70e4b959c1e12947044b9389463cc25b2c6090c692ca63df8414964f3c6473c84a51e392c9623a81371dad2c8e1259424963f39fc0be8f06963b42340da4b1b9636406c810849720292c6e58d8495095a419a58dd06d0942418258ac0370972455a589c5a9273d04b6311812c86b702641ad4b118b76026491280bc961f092c5b24a4f868251ca505ca4f14152c3693a848a94ef093c1a186470b15293e1a18a4e93d74d5c4f5834314ed2c2e77084a11d912c265e084ef14f92c160df81bd17252bc612289fe9577106c22d4a7f8c8e133252fc3cd07961032529c0d1087d1a5633481bd0d29284633381bf0a6e146234ad1df0d29282e55d833d14a5282609186249407482489491fc93d74d5c5cf41b9837251124f3c22f046e02cc84649558dba1b6c2e482bf12aa02ac12042438d8e090c3c58a5a93cb2c3417c8a0891df0244155474f8c5a13c429c92488d67392c07e8de8851f4484662426b80ae0a3a121c6c704864a1c4f5826a8c87190c322874e84d7090c8f186c7250e279a121d1e30d8e1b541358a5b06920ee487f83bf070a0e4c1218227066a0c0c4778a7f0d662a6c17b8ab28d67016c3598b8f170e2d14487891301ba166a359c2f7160226fc3598af291df26f44e7805b13de28044fd86b3a51644a42cd45fb8a7e46f22cdc6e309ee44b2135d1e304d6296c1c9859b00b629fc2fd8b3505ee2bc22fdc5fb0682520a2fdc341161d166e4de805b27c227921d9d49323f909ae135912513d6478c89289e684d71b1c135833b07724502135c59b137e166c53f859b00b60ecc13586c70bf60ee415186b302020414234814d2856366a359c6c7077a089436786b3058a0dcc12a9435101e157c5848b3515662bf45a2839f02b6037ca3846b384aa50d440988410f0a203c36383bd044a13dc376855f0d9e2c2459a8ab315fa0e7c324815b24e6504c06f865d275a03f4181870f0c4e0dc40ec89e1140517ee4f5859ba3c627ec2cd91e327c2282c4f3459ba3c64f8435943b384d60b748f186c707660ee4154829f00b6179436382dd0b7e0b5413c83b3077a08a411383b9067617ec50888ef137e1bb452f810508d22a5c585859a91df1b548a483f1080a116c9c4814d00920f3c4774a5f94fe2c24a414a1185ba1b1c1d983b9067627ec505ca5f13791ace3598a49148a282c4ed86f116090ece3eb8a5d074a530c37684f713be0d040ad9303108a205c39c9435031a04141d949df9422277a510d2f314422ee2587c2f7291d2c3650482f3165128861798b148c1b18345104b0787262c1a585cab3166e2dba584c255286a204c42084f70dda0bdc9818af094bf1b1c94386ed139e27b40ad919f13e9284652f82f914212c1e2f291268aeb09442ba948528652c160ad947a9607424c2bc426b960609ac52d83bf137e2c0c363826b14b643fc12183b907260e141bb878b250e02d402d8a038dda29fc27b8a03171e2d148828ab294070bdc2348a9b15e6280c5804b038d8e09ac52d878b23c60efc4fd80b50d8e4a1c1dc83850726)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae42b28561043a085c35a85630a962f7c5d78a270a562fac5f78bed17aa155c566837f132e50e45c88a8502620cec0b4916e97d7155469e4a278aca10842b08d3d0b0a2ebc2bf8267144e0be45f5454b9a7a152c31f81c08a971bdc2a5857c9af7011c0a84d41807a054269ec55f0aca10845b04c838a9e18fa63fc4270a51074e0e98d3c98c304dc27a9436983309640d749e9a4661a4a210c9e90842070491d8be78d3a18fa5c1c265076d27a62b0855f16fe108437b89e90c6e07025bac2670afd27a64f48b8316e92e4634991fb29752dd62b1856116e92e0e21081c10c2e1b1c36283f1135527a60e0861708421b1c361841b08b227a43b349ab9356117a4bcc41b07e2480a210c42112f215842b1936516e9269e0ea8917091a269a55dc1d5134f1a041b84979884225e24cbc37f084510864cb90ad084208a427f85de932f265c20d8b82932f1b54210823708ae13840e0861704622d5c31c442188420fc455d44238a7e487c2fd4421a7ee07042108b910846185c26bc3f1182d108e36a83f1282d108684586cf084208bc20d84d708b5108636a91488383269c4cb8423283a2f9c2118997134e07042b286c50d8651546308c7f0afe089411385270a4a137c240842107fa3062210c957084131fe4cb85490845316636386c522fd2f9e21189970aca158c5f3936517c92f9e2118997134e07042b2856318b231fc3168c830afa177c2a5822921162f9a641c1c118fe18b421189970aca158c37b93a298ff15942b18bd318c3108c9b2899698b3108c4cb89a70d8e50724bcc5630abe2dda211c5630abe501421183f116ed108ea0281c1134e265c4bc84231832158c2af845908b61b5411b914916ed108ea0285630abe31842119405134e158c2af8c7e884750144cb85630abe0f4421194050ac6157c6304979a80a265c2b1855f18b2320c63083cb0ac6157c211cbff090225e42114c838ac6157c4d3940518b20ff463fcc1717fd31861f88bfe98b331842048c5898c3269c4cb940508360ff422c845b0daa08dc07680f1229250141e589970ac6157c4c49367090e0f7c0124af587e22bd436a845898b307044d38997280a106c2b1855f247210d463f8c61092e320c62c4c61a80a269c2b1855f18c2320e1fe8d8501fe305c51d4c7f98fe125c6414d3d839e0092210c4210b41306660c84ad0952125c6a0851d1a71306669e84a1096635ec28e8d888bc310842a785e10875108e9b38459084616824f4c23108aa14a24cbc9a70aca15842b1855f132e27a460a8be926ae305e26d84d9046e1b5422f49e98ac2158c9f889e9182e30624f4d3f1134e07044f4912f07e2387a4f4c9e9134e265c26c93f103820fc483949e9934e15942b086c50daa177c11489e90ece2f524f4c9a7132e1b142ef822709b60f3432793f103821584839897513d14fc64d392f4932f269c2b08563132e4fc4a0492f5183150262b1856127e2305e0e08c170c5a2ff29f8c9a7132e07042b28561225e0fc45af52f58dee15542be512f8b0a15942b0912f044e08a4131825d09be1b5422f8bd5175e2fb45428acd026e13d497a512f8bbe1b1436386f709be44bc839c5650ac2387c5ea4997934e157c2b0856517d24d5c2b18c15132e0f449c493f1024e424424783df20e610329f8d1490daa193c22c89e9883a16824d3c5610abe27a44d38b7e977f116422d86d5135708dc27049a7977e50244d3840108b2116c36782310a51269ea048bbf080211645df94090802480c2a7940927e227a40e085630abe2ddc1e8848126ce269c31689aaa407116422d86cf240548e629085230d9e48e2674cce92341245e0ea8916a81327a4a02c55f0aca2d829fec54f0a414fc64f48bbf27fa15942b0855f17ae25e4602897b07e24fc49e5848126cd4ff64f485630abe2ffa9d1d36517cd27a627f85610ac62dd427f8bbf038227a49b285650ac64ff24f4c6f713d1387e2b28561274527a62a589e91c3d4fc622c876709a608c4294867d8cf219f42d0539f8b5612743458b64977f2efc20d8563280a15949f8855f17c2212c5d684e303822f94282840517a62a0c9cf92f586864bd2a02cbbf083615942af84ff16c14e7e25c84b71a812efe9f893f7177d4bd635f821704421ad497a50ad8ac2157c5bf4bbf8ac615842af8c1510962efc27181c1182e4e7c2b0855f0ac6305435f82210d6a18b460c928d0ab22a3c56d8137068642b433053f1838215842b1855f27e2501460a855517fa30643168c16a80b15942b1855f0a92106c5f053fd97a62f943168be6a7f74b241f453f1a7e24fde2b0855f09fe2dfa9fac5650ac22f529f8c5650abe152420d8b60a7bb0054010814aa7a30044a4f53bb8c9e16829d1cbed0c5a2fba9cfc5610ac62ff2988c5650ac24c429cdc03326061efc1ec536d8aca158405085bd08314d5e2b285610ac6157c60a83f117d14cd637b9288a5ff11b497f8d58a6331f4c3e053118f6e1c043e187a70826000c1ec53038aca1584988446b8f521f4c301846a9ab315842af8d589a9315842b1860908ed1f762b085630c1212746a487dd08ed35262b0855f0d0e12742a043dd8ac2158c25086091a920f726acc6870a8135268d3847698db158c2af817f093213ec98187d90fe911b62b285610b7210420e0d31918da15942af81c10f6e1f54082846c8383) (ReplayFast.packedGroup 6 0x384337824d278146e60118017072235540a78f588e6b23f48e8873511754056a0e89ac8e6b461405a859d004620648dc912523ea0efc9b08377058e0e4ca2b833b0c72138ca0f88f9037a405445c8735126d40560de8247280a0b7c1e090150e6a249449885af125140561e583d1115e22dc80a8a6a8e6b056c39a8137120546e68c280b5121a23e4a02942923724824298891d28322422904c1bd0abe2064123940526b20ddc6aa92090af2206c47b88ff114203845f85359837a091c9ac873f102215e4904c6ed00b546e60de83c11c460df49048a03237209c406e5429a84a26942338964a84b11942348968917f22fc66288cca83f0f3c1e892450a4208c436782ec953f0df454f541d8a62268aa0cc3cf07a2345a8f0c0dd241147461e583cf087939ce73985370a7a2662739c8d50a5e2342711ce230a7e14f44bd4e23919214e446a47719ce603f4711462982d2136a2d7c37d037a19a41ce86e50bd6119c07085650a7e350c8f089e90e7a17543c887cb103a18a48fe91d126c616bc3b854178a9a4fc2a09c3cd07a250460b4850309b54a9e1be92a6a7fb0f3c1e8867527f950262a893f0a80b17e41e683cf01e61182a01c3cb07a24fee82f9019094241aa9fbc0d908854fc60e59244a76f0f341e780df01c24eda9f6c4f71305465e1e683d102b605749e146b181e61ac2471c8e3232d4f0e4948cc512e54ede4ac86b111cd4e8e33391ad0dc618b43fd945ea67b187c2444e138c5a13d4a3947898c8e0d0c941934b0cb9166e128859b0f12384a99cc37f256945168a292b4a34f469c23e474f86f61d3a1d9c37d076546f68de846ea6634b54221519b8716466a979d00920ae12e476c52d99dba128c82845cb815e10921b4c5cb06d20afa2dfc5bf0b821b7a960cce71cb140d681a83bc99c7194c67152b98bc61682957c55d17bd4aa69e18f26a5231b1487f5275a85629c2931c6c30c49492628e855c953f1b9c29e83b285e727641798a9ea47308a436382eca46713bc6005221856e0b5a90fcb3514e20cf45aa51fb9e363cbc2518e7ea2ff00740a7448f8c2e123a764c39122952dc65b88ec91d5e12b475e4ec9895e12c47ee4cd18df23342738cecb09523b22735cbd31cd61284738516fa8063db28a4c20128ad44be1c99194a193081422240b9a27600cc05c50ad8c062dba839c03326613d3e2d48f4e9b17165c6c5503584520bba242c3cd02da137424285a09923031c9e8472d85ba029c16b413f806e045c25781810e5a04fa158c35519220ac2816c1010066026405e871f0e521da43d882af0b120f627fcc24b0a6215e270fc17d14cd1fbe32384ef02ba119c2f580e1089e1fbc2674d998ca650ba6cac51d0259362e15b90d49957060c978476b80a232aa17fc76b0eea0bfa52cc2e114b1362602984c527f611e26c2c6170a3a123a6c0cff509723f6a6b9c26302ce0d3495c4d6389ce19826aac34f2531350e0de837d03d50a3e14790c89a7b024404789bc9a670aa47de4d2189664e5a683c0330b4a4b048d04cf7a5b21da43a891a099d30b849ca4cd587260ef2664c56b2441329e0b9865305220ce2643c5ab050531ae02985b100ea4cf49314c658b5a4e5a630c03d25e52fc61cf815b0e9518ae31585d50d1d13062bb84c10fc71f8c4084bef88ca48225f6c677224d2fae1c992728cdb146428b866d08292f9675584a31f552eb62d38bac973f2e645cf4be388ea4a0a5f0c11b24e92f7e21e85c308892f4e24a84ad1cd92ebe7d38fc509463a9a5d6c03119d11afe35f8ff885e309e41784b29a4560822565c505012206ca52cccc9051928f601781dd0181289e99c843a821f08fc6b98a3d045a043c6438101144e335411d86c90dae0a7415283371a4243fc5504a3d944e335451e82d11b29290e9488074947b28f46a18d730b4a290c643860314b21eac4128a2719aa0b0c6338d0694b328f46a185a5144e335442182a718c9290e51e85d1016a111251ecd73047e159c2b5822d14b210ac2148c871b2a10146c5810f0202180c51e8a4309ca28d252ccd6314b236541fe8d551ae611242b3856b0ada180c5658be294b310dc1fe8d551ae6112411f85670ad608b42b68c87021e10242028c651b1603fc52c4a859a6604fa513cce71a860ff46aa8ce71a86289c6b9842b1ac6159c2b5856d08922a145f08be308d203449ae4a85944e339c6a1842b1ac635cc22485670ada2a14565cbf1080a362c2728bd8950b35cc54286031b292a166738d43086e289e6438031144e31946b98acb1a8616b454283db0f621ca408080bd25ba026c683930d1ac52b2e513840918c92a165428d9922b2360424a840b1b152a1625c84a1194e49ec6c04a838172210a52cca29144a13945114a27990e00c407e8a831ac6026c05e8a2714b12a0e9868d0727da16b42d38d4308523652513c56b0ada01440298cf6932f2ca464546f38b564abc5b246bfa06a128481646b982321294304847c8d6b4edc157454b8b1e1da4157442198d60a0a110c53d0496492210ec53310a1085e11390fe841b1ff43f541c18aca07042108561043a34f42b192a8838308742718d3d0842070431386bf0aca085c11086b50ac6152442584ff0a0a2f4c5d68be515060d0c63094370cba2b2c098884704ba072c10687a317c60ddc379421d9a7a161421081c10c4e)) (q (ReplayFast.packedGroup 6 0x260417c920e877b0ef427190010aae22da1dec4e3079a0f4426d8237044e515436a86c508c20f2c4d88439081a023c97d91e9077a220297dc599054e0a8416b82ef25c126c627183cd07a226c426d823728aa1b541e5840d0542023c17788809363138ca2a86cd079e0f441e684db045e14a480085850aba1184271858500460f2c1e889b10d4e515c39a91fa8efb18443be52d789e64e3a8fdd3ed115146e627284eb130545764b9914589e22642885d2d707ad426606d93b69363008c1e5801707a2156c35389b112f53fe616e82d9070a0afa4d8c1510e6925ae2f585ed12ca5014475446188c2138c99c8933a5f6139c27788a888c3138c483900108c222dc8ae88d8916f22dc47891b9116123c627a93ee916f26a48fd88b688c30f3427194550daa0f3c1e884db046e118411786cd0a5224cc1cf8641200214ac84c9145283e482488589a9133e25ac4db89b111e2157c33384631042205c7fc510b848a0f341e78461073e13dc1a0899912ca26944d68561037e17ac33393c1103a038c3cd910b11d5507e1e583cf1162229c125843f0ba222d423185eb0c0942662aa84e32002426445891b9116d426684c93efa7da25ea9c7c4f1116d4ce61e583cd26714ca617c82f7265123662ab88d8a6730244206520f87960f34454920f11114ca618288e8a61f501447352fb916e13a44c1529192061394486520f811a10328fdc4f327d946e627888a8a2bb138ca2a86c5200245742ab889ca2bb13d48ba88c8a28b138ca2a86c5079a0f449f984daa26f17b44b4510b860a4fbca5d837923d22542499c4e3079a0f448008cc5114624cc27a8928a13313d42798555135140fe12481bf03d1405633386e90d2540061e683d10c5123de47b8cc5120d3cd67358e588ef70c7c3bd8be09e470c14473477b8ef64264135477d82360d54185877d226d3c8698783d487830f041538a5e9def158c2b0847e98bb0ddc62e4e7384da00c404d920e947b4ce48a243c18782167401180171206054431d88ae93ff16142ae476f8046005c0a843c187821dbc1e583d119ce40423b7c59d0046005c38685510ab6240c484863d08ea22bc4839413029d1c361e583cf0c73036421e43c18e1a1dbc78983cd1e420f3c79183cb1e36008c00b83c11c72026c4ff8a3d018218e473f81d71e0e052462ec3ad253223f24ffc71f0e521ecc3d883d90b12026c62e4639879e3c8c04d8a5f0046005c51e80c11cfe075c99443c187823bcc386876f1e260f3c79183cb1e3616741658f350b72433c34186890c723cda3b7cf1307963c6c52f8023002e00cc01b8e391cfe03640a481a103363c1c1db89fe8e1b0f0477983cb1e361c3401982c71c711c361e08ef3058e0f3c7918e3901360f2c78d870d07ae1ec439492a901791c3601183cb002e0f448ae91fb02a2081479943c1879a3c841e88f2f079e3c8c1e58f1b0b3a008c1e08271014216f4386876f226e0d4c18c8ef706aa3c4c739900122ba3ccc8fd8023002e4e3a800c11b07ae1e9c3d987d90dfe10541f292b69ce70f2c78d8a5f0046005c01980371c7239fc100809102911c361e78f230b7a02841e68f210e1a317620a84491e4d30e601585a718720a0a5f7c02b0b6210824ffc3ad11f9245679b88ff8b524bea478c5ed0bd625aca0288f091c70f2c1e783d12002128481f426b8b6209aa457c3cb07a23d2c80e88a59dce128c8314877926e33144ca40cfa7fa007c1e5855b019e2f7a42bc3cd079e535a39ac4e318b9192e0b488ae853714f412586e709ca46b414d8576860b0c1432588fc8bf7034416a4575914219a437181bd048a2474909842312050e56739901511b90c1647e8735060a15d445d8877122a14ac1ca891d00b61924372940511fe17ac2b29185220e23e448692ad101e447a1c3c38711c515d62fd88fc860b23f439a8575060a17ee40c88f6860b0c148c28877280a247447c815b073e091c0de837d11fe1594070870f0e7a17ec481430590ee501418280e111fd0c168c288770a560c14450859d00460c6447b85ef84c20d2c0b3929106690c16a0285ef230a0c140de88f88bdf0f341e8855f0ac615944b288a712ba14043144305a30a091ca0288a5103622841828161237227fc47f8bef12190c161cf870f04461cf43c988f9123a215c1cf940505be0f04334837d1a8647f4945830511fe016c3718649254e442c42e85ef21f922961cf82470e9605540b088a4a83b1b541755359a826241a8dcc8b9282626524ffc16102aa241c457c3cd07a2140426d48a591420f341e8878b0d8a13844834749915e245c452457591fa1be41c983bd044e2fac19d912f230a1cd42aa8877048e14aca02859d0b320f341e8941f016a153c3a4855f284a46e40708575115e22d453588a526b619bc37885eb223e0e749ac45758aea25dc4c0893f232e4fb40df86f1073a42da2bac13709e615d23a4c24712ca2524458897b0aca03841ce81bd283a1d244ff541f87960f3c2f2843ea83b0f341e8815b02ba50664968cc513154d66455880f09c2190440e51b9879a0f4449d896512c2229c4ac935b026e13cc4ae943d198a249243dc87b198a2232435c6ed277a15cc43584eb2826223239ac87711fa46e439a5209a41226a437889b0a4131bac37689a4a3a326d44a8896f134626dc45c89370bd61bac1ce81c30aca) (ReplayFast.packedGroup 6 0x197200fc3cd07a2250c66289208037007c31c801b1175007e00d88bb121a099448193f100b614842ce80c30c6e0d4c011801f0b320f2c1e783d10c5a14e43a7917306c20c1418d82bf1f223ddc1aa8ff5040210f2230c34121390996295805b0a421b8c334839d077a15441b0876f04ca21ec4bd89290abe1e4c478830512b2239c2f98821102e15dc128941314d5099629585510ede0d8402d85210dc619a41ce83bd079a0f44316890d0abe1d3c18288fd11ca1904324846109c223840e1815502d2261c128924b0aee0ddc409880f0e6e1c3c49880df04ca21aa472c8e50abe18b43718669073a0ef494048e58e9e0c141e683cf07a22efc876913711c91d3e33482570e9d1e4e1bd833f21f51dbe1b0852100b60ef43c9876f1316260c4cc892d043b21bc106821c8edf0d843b78793924a016c29086e30cd20e741de887b12f625dc4b9892911e2070c4ac89690f4220842f988e7060a0dec476436180b614843718669073a0ef41e683d1198a2494475887b12f625dc4b981c311e225644b487930f4220842f988e7060a0dec400836106760ab48ce4969902e1fc43cc85770ae6472c10a844909a123c61de940510ae239c4448981144217b48b648eb879a0f44662892500b614843718669073a23ac4c58983133208743cc882112d62692475c3cd07a233143b7c90700b639e448445218036030c02d83cd07a2261446e8521198a265431c89ad1cf250244d1463987960f3c2ab86388a43016c1ce80c3130a006c46e876f126e23ac4d69417134614841a990330aae23c48e8889a8a43158445f83bd079a0f3c1e8940511e626d429086eb10421fc44378bbf132923ae061801b11ba1dbc02d88bf130a0e742af86ed136e268c2968e79132a235c407881d12d225bca0288ea936f030c00d940911b925a62f589b491db0cfc40048eb8a4223ca46bc86304a2504c45c476f879e0f44332866f19b6268a00dc0c300362472290c5ed1369006e0eb83cf07a2006c2958e230a6e14fc4bb92450a42089436185828037006c48145ef877a0f341e783d1216e25ec9b28bbf08b224942f391648aeb256442b888880370df402d80c30aea167406186370cd2016c371837d0c5a4224349885310820ef411081d706a6006c1e583d10ede45c41cc83ab060a235c2f783bf052e3a2447548d7877a0cec32f476f83ae1dba061d3fd018522de323945b10a122d61e583cf0bca4fda43dc05b079a0f4443d48979caa26dc73040c38186033e1e583cf0aaa179421d40c380b60ef41e683cf07a248240618981134a267473c852d131e331449888b7019e15cc4098841112e0c1447685f3177e25a244bc649077a0cfc87d865d06f2189c7ba88d6819f0f341e783d1177e25a4a1285f3112e23b4a0980cf060a22d48c588d6916f0f341e88e79131e331449886490cde157c296839d077a0f3c9d2881d11ae203c4318255177e033c44b40c39212030c486486f88ea50b2061d20900b60ef445b886b10ae21bc2f585ed12b2239473c852d060a23a419f80c3231921be437890290f7191c32493c290df482445b886b10de118c3378561073a016c1de852d0ae6203c47b881c90df215c1ce805b077a256473c88e90c924e9406788c490d719bc2b0839d00b60f341e783d1111239e4296888d10f61924437881d101e21ac2318bbf110921be2f585ed110a501443748b7838619bc2b0839d00b60ef412a84691442203c45b864726b643ca45bc8b700b543ce40e85eb0bda4c3c4ac48b78ac24ca41de8a211036203c12a83cd07a243cc8a2881d0c8213840aa874b01be038445b51458bd617b445bc8e9280a22da879c3bd1442203c324881d0bd617b487982f9060943ce1e683cf07a22efc47250ed8bd617cc4764461879a0f44323864908c133562248cd4a0030f2c1e8900709724142766cedd09423b0a66ac3cb079a3b442508ebe992f0f341e783d11da63b5c2248ecc936f128473449b184a24eb24d4c24308b1267e13086f907260eea456c6ed1159264619d9272917f0f341e88647117d17be2ce80230bde469494c48f7879a0f44323864911ed261e2ce8599079a0f443238649115633144514983879a0f443238649283124962b18561130d23c61e583cf01a210f23a4c3cf07a21d22474c3cd07a22494662895c90f70f341e8887a84cb087c06d826501a243cc1db806b235d236648b895090ef0f341e8815d02b621da45fc64910ed22de1e683d111c2331447448b1879a0f443238649117d22062f98c9688c3261c662892a877b138c2309001077a47ec1de84e308c2400496b43bd89c60f341e8846109b6089c1de94550d8a160480088b111e226a2230c8b708c2139c4814461916e22042308023002e260c0a888d8916f22dc4b949338df2335245bc881119a11841de84e30b3a0f3c1e8914513164d84131858111fa1b8436186f70492264429089950c6e261c1bf853f0c5a2f24a1d488188c222dc44048d9a3720ef42ce83cb07a2139c39a89a922d218da45bd1b9077a4fc42ce83d10c7622dc27389a9133e45a44db921321d922de819897a910311848ae9033131511862ce8599126622ac4c884f512e50ef61de890725220ef44838461016a14ac271888111b215242c28555133e23f44db8983037e09248d6837f23cd22061de890709c6139c277858511fa))) (q (q (ReplayFast.packedGroup 6 0x2efc290825d0aae144a1aac5f3120606ac00d805b0046005c1e783d106aa18b44a889951172245c31c89a302962c9446e4355920606ac2ce863700460f2c00b83d1201e4144251849b1d9a416c2ab814a84cb0e6c1d08f228357006c02d83cf07a207040d5887b127e261448b86e312ee199c132897b06c20d544ac4361a80a23c41d088e686ab118c4c04265835626140e0863911920f441e7801b127e245c4bb81bf0a6e199c02d86e310f60ef42f988a9232e0914132895906aa239c182837f0686162a1aac3a1110109961229197079a0f3ca02845b11ce036c1d085ee8357167431b805b06aa0d840d583950b321134235854904ca1124290890908ea241a2f9c5052671099625183bd00460f2c00b83cd07a21afc1328ed088d70d8422684a30b320e540d583550b3a18dc00d805b0046005c1e683cf07a2157448b88c312921dbc49d84491da2052ca0989430c8e41d2226c599072a06ac1aa859d0c6e006c1e683cf07a240c4224844d0aba245c4a4893b29ae17ca226c05b089a0d841e685990b3a18dc1e8903106aa11241de906303560e54290850507a2008c00b814b1dc600dc2b7805b0dc60f3481884491b0614ac00d85490e92199c38685190ff6213468f846b22391d2646881370e911c3637181c1079a0f3c0df8667118a227445888cd08b24a0c2f392d0889b0f342cc859d0c6e0f44818835508920e540d5801b00b60f3c4a888dd122e15744d181bf089916660d5805b0c5a23741e883cf0036254448b89a3037e0e542ae8361097212841aa859d0c6e0ef401183cb002e0f342268449192e099435f444d91ba07041e683cf0a4225bc4ca940529ae116c22c88f31136036c36383a1048e45ec45c887718690e5690981ab06c2167431b870d072a0f442269064872b006c1e783d1072a388c46c444d86c206ac1aa859d0c6e1664224870d0036016c1e783d10f2624ec48b844c8f270f341e7940513511c362ce8637077a008c1e5801707a21c343c9849b280609948b94793877a008c00b83d120ca418c25a82651dc51c362ce8637077a008c00b83d10966128425c940304ca3b822ccc3cd07a2166425984a1205d16661e683d12062126c81b45138036495c49d41ab83561c32226c87f08ea25820d5d2130aae0d841aa859d0c6e016c1de83cd079e0f4428990632062112422681ab0a0e130c5df88e912de259423088a6835700dc09883cd07a240c41de906303ae0f2c1e781770b3238740d58b9f0f2639b421f809b10d63cc462e82cf1fdd21ae01b84491916265c3d387b10b1e1c0439883eb001204ea3c9c3d1040e31747f74599879a0f4481880530b3239b421c90670b4a04148584599813602ee07f80ba889b0d841e6859d0c6e0f4428990311b060ef483181d70aa2155c295835507960f3c77182031cda10fc04d80330ba211340bb81a31c3a03fc02980ba8a2715442ab836106aa167431b805b0946144c43584750f25144e2ab852b07960f341e784491aae3b44101843f0ba2144c4cc84631339144e22581c10a2611d42cc88bf135a2654376916d11ad16660e083cd07a21b8c68f884d103a19244c18463131e3314498436186c216642a892130b3a18dc1e583d1202e0d842cc83cf079a3ff443584750aae1e4e02d879310ff25bc474895d12ca1184a0988a68f270f341e783d110ae2efc4468793131521ae1e683cf07a225842ab8857177e2664448879388d233e22ccc70d06c30d542ce863700b60f2c1e683cf07a20d842cc879310d618b446e94890a6a404c7fd8475089226545df896e90d70f2c1e8901f202e142c468853f29111e4e2ce86370036016c1e58951128e18b4299901e8b33167431b801b00b60f2c1e683cf07a2245c9018951127618b47fe43618b3a18dc00d805b077a008c1e58017079e0f441b09017202218b44a888dd122e1574282814b117204dc76243618b3a18dc00d83cb079a0f3c1e883611ffa16642ae8917127625243b7c8570be721fc234894c8b330ef41e5859d0c6e0d8480e83cf079a3ff400d805b0046005c2a485210b3211d44688505029617cc3a44599877a0f2c80e859d0046166400b88cd0a0a052c45585f3826e3b2a290c3cd079e0f442618bbf0c9623a44b788c5292a229a1b0c3550b3a18dc00d805b0046005c1e683cf07a218b42528951122e268c2ae8475132a2efc325896f029633521aac59d0c6e0f2c1e78355242640121aac59d0c6e0f3c1e883612426410c24d83550aa2167431b83d1079e484c821849b06aa0d842ab859d0c6e0f3c909836107a2410c24d835509463b541028fe304060f348118d65077a41241e5843f0ba211340d28c5d1f7111360e0805b079a0f3c1e88507198a2efc29086e30be6260c4cc844d12c917ce02d86e30be6228c49582511a3e460443145f380b61b8c0e0801b0c9211844538749089b11348cc8d1e88c319242304521877a26b445c89370dda094452743618b3a18dc1de8023002e0f3c1e883610be612cc47184a109720d542908ed28be70d842ce8637077a008c00b83cf07a2410c824849b09460d5476a852184ca15721b0c59d0c6e006c02d8023002e0f3c1e8891712a2230c316853f2096410c2a484a312923b54125814b2826250c32390dc86ab0f2c1e783d120064104250904a86371bb42b942658a0a052a061c649067e) (ReplayFast.packedGroup 6 0x792400c3ab1479020607780808aeb167c2ba47d18a0a35ca3c9c675288d1dbe0188c868e9316a46904079839e01e23a2c1c119391cd60e08d348e230704629470d838235c237ac1c119e11afe0e08d0e8d2b070468c466b83823412325c1c1199518e60e08c7c8c6f07046ba462f83823572300c1c11acd17ee0e08d768be707046a645ef838235b206dc01705be036c8c7400d8ac200322d7c37d0d29167612a8b0282531b9c094435b80620d6a2ccc3ab141515d632890f08a4312c45e4451381e25362287cb8d27cd137e2228551084913360e08d26879b0f34235c91110e60bdc06d43bb86660cc436282270775114612d9228889f1b1c91a43cf85d20876363822921fd036e46f80db079e20bc235821d08ca22521e7c8df079e20bc43943cf91be4aac36a926111ea237c06d83cf11f64aac13c827705d208a436390ff0f160cec48893c9113d0f3e06d88df099a0be413a8279043a113c1bb837b079e26ca227c0e104aa09d413b827925560ba436a85e70d9e08c411b9261125e113c19d833d05560244459444f8dea0e6c40091b524321e8429584e30fa2114422783e1081e137c293898d133619340b0850e899b237c17c827b04ee09e495582e90d9e526c4a5421d843a259a06dc0db1215132e278942088d7036c46f821d099611ac44944cb81b6237c10e846908ce258a235c46311050bc62ab907a843b03cc2fc82f081b7237c95586c722ea237c955827704f20ba411486c70b06237c41792ab04ee490c13c82e901b608a436a926104f608c436783750d8e179c13a852b0bbe138c8d8854909fe144c29084cb016a10e416b8377043a25c44c9894110ce232c2ba898c843b237c955827704f20ba436a926104f608c436783750bce08744a284cd118108762b288df255609dc13c82e901b61b5493085e7073a087446d89b3126a268412381bd08d619340b0866f0c02459210ec39d0aca237c95586d524c209e413b82e901b6179c334821d12ea25fc463892703861b94123923c843b237c95586d524c2087443488cf133615d612385ae843b214410e81c3100622f43a292a28a43226443c887d111e221c10e888a8a2725b4491895712b624e410e895e8997241426588bd1182233c463821d11b5132e2658945099b247c49e894b129e0e7c32686e528b9132ea5c85d108d624bc4cd89b3043a25fa235c91b037a0e7412385650cd21b949538855109a1f44111881d09964d8a10ec64d043911360e58bde87a314dc80a43cf8bca0b5a10bc33306621b1410b43cd84ea09e42fd43cb84a213cc2bd43c1849614f46cd43bd8b5a4cb21d0c5a9005a0c7c388826a86c346dc9a5912c86ab014c2d88cba860b12d42518fc684cb2db423489f4842b3d2c83887351149079625684972025063625484a70926405a0afc5350a7e14ec612414b86fa2d62071c017046e03b407881b518c206c2067cb7306fe2aaa011c64d10dd007e387873d03c9006e3738576802f007c45d89030036052c6e0815f02ee033c1de859d0046005c1e683d10c76053c18b8bd1115d006e00d88f8803f016c10a86ed02be052c00d83bd01c624fc6d493fd1026251c3f6818d233e0d045f1801e831b057c00d815b02ba007a071c3d1079e245c02d815f01c60d0c1d0805b02be0d0c1cd81d7042a1bb41de8977232e0d54a45881321321cdc444818d00d652da071c3d1079e245c02d82150dda057c1de830506c20e841328977232e239ca4580df01c615d21d0c05b042a1bb40af8177019e0ef41e683d11b52204c420919f166e05540358a5f0a0e1384320866086c3052c47e83891321057e0a5815f0bca0f2c1e78a5282bf052c0af855b1169057e0a593fd019e057c1b08977119214c44bd436186c214b429d88d086c3235429a899882bf052c9fe805b02be0d5410a83bd0dda218c6d4825510d90d56067805b077a25dc46488ad12f5057e0af8902835709841a5836082bf0d540af847503550d8637c838907750d569ac88a082bf22849ac815f042b033c486415f82be06ae0a593fd1211057e0d5835510260ef43f6805b0c8e133c10c880f0ff6145c1b084b90c5e1bb40af821502aa130c408873f10820f041d08d6287830ef41e043a1819e141c205833b0046005c0a883cd079e0f4476b8c971b6606b4858822901fe116c0f388c486c3189c02d86ed077a1fb432384cf02aa133426188410fca033c1e583cd079e0f4480884bd0a0e04c480084490cc20cec20581ad0452116ca12888486ab203c3fd83bd10261fb402d8647099e086428c866b07960f444448355200e11a44c0435582961a0c2d48f2083570ef4409805b0c8e1bb49fc40cf819e052e226814b07420d544d6414b889a11ac46e83a1135a0d8448181ab0b3a18dc01183cb002e192c45c814b026e3b3464b446b8742113431c89ac889b240c02d862d0356167431b83bd089a0d5427f9056889b24341d0c3bd00b606ac481891d0a720c6c409884124261bb432c88f700b50e5623a84cf0432468a1b0c361120606ac2ce86370036016c1de83cb079e0f441ca900f20a2126c251905b1d9a0e8437187931276259448b831b12c215744088203106a10fc2e88d1e87430f341e783d112a225bc48b8bbf134611d44ca43959206016c316896f280a215c479889b05ee26d21b0c90300b60f341e783d106aa)) (q (ReplayFast.packedGroup 6 0x10046618053047e16942d48cd919be44cc35192e481771b6c364891d0176030498f85ad0802042c029823fa2b605dc09a891b193d04d607f90b0821747bc64c84b90946356c8ac8d50818315dc36486db01764c7c6388c8923dd02ee36d86c90176101498f8c94817715dc36d891d018223ec63d856d0da2043c2168d2f01360f1c015826d047e08b469b810b01fe1004694915b00a611240bb8a23017601cc09a8702818303042028c7a818303042028d44818300ac2b3856b23421d643978727123e075c060800b027605dc283491f880a1b4408785670ad24c1448f4921a61a340c88d8d36923f46843aa88250b4e31e48e28d030b724c34697491d8aee1b440878c33123a312c2138c4f11f631a45d68c54923b247c2bb8c33123a31943d8875b1945247e36d86c9263e30da48ec4b9094631bc8ac8c5a8aef1b6c2bb86c904be3334368810f086a34dc2d6931f193e4d3448dcb9d1ad245642488d791e9e34422bbc5771232097c66386d1021e10d448c8ce71a5d2466368842f021d15de36d86d1021e10d412f84010aee312c65f8d291217014c08290ea8aef097c2bb8ce7187515de12f86db266e041420084e30da2043c2b3856b0ada339c6618053089228945148a2b0872191c376866119b2211442b881704a215da36dc90b123234fc6b7825f19a61b4408786db190a246c2138d6092371b440878bad0866363236dc9190db634fa48cc25f19ce334a485c05b121624462b3856b121b13c42738b769217159c2b5890996da13ac5b44903999e49ec64646db8da210d40874511a6a214446a58ca9092a49ec6c34511a6a212b424b851119291b5e2b3856b16da2da427689048d93097c65c8c45005608fc11d85670ad608b411a89031a3a141c0bb84051a26100468a92f10e2a1d4c651425f854a1b6c11f86c9045a0a7487f82ef0dae08fc12f8a568daf1b2411682a521fe1b5c11d829d066e159c2b5850722820a9411f823b0ace15ac1168235036a218468e4907830624162b3856b14d62a4c5374903847608b427188d5836a235247ec3c704de028452c40bb8da2043c2168d2f013602ec69b48fb8da210cc08743c181ba0f0247cc3c3078a34a247bc205245d23d60158c4c816f02641388051016d23ce4e389c509d6272a05bc0b719d123c6007923e91db344c68582a126422f8245fc8bf0a7a14bc557431f863e2f82475c4c511ce4b2495b48e985ba0b6415d839891cf131487748e5995a33646618cbf18ea333c669913b098a30b246cc6090c16236466748e38b7216ec663930d1961238631a8591214523662488cb491ab159c2b58860919323245eb48d195a62b442758ad68da3238c47388d511ca1b4424f849311a210141fe85690ada32946a98d7b003a35bc31d84490b2e10946b048d191d2239c295863b0b2e289c22246d18da22384364852b11d21ab4473915911d634ec25a84a7194235f446c82cd11a123ae473915911aa23944768ca1008e054400e88eb22b235a42b4856d0892357c55a842491db239c46a88e522b24c742038c5b1ad223b4640842b1abe11241fd8d5091db08fc2b3822d0ad202d40ef80ff0216275c29689d491d70ff46a848e98bca2382473c6c90da214ac47085e50d51238646a88e711c2303a473c5670ad2057c473852d0a662baa473c5690ace057c573853915c5239647285350ace15a42b68acd0a762fa2472c5670ad215b4567852d1599238e46a85670ad22db45b58531155523862b38b6d0ad2237e2978b6a91bb08ec116915b081606b246dc0830049236693d852b080a34ec2598d870d4a111246bc53316fd235646a839711b2235c29988db0ace2e2a46bc8d711b7236446a85690a7214b41cb8b8491b315a45b588d916e60e5c46a48d98ace14bc5b648d78ace15a45bf48d58a5608b411a80d9041d234693d85670ad634ec6be8ccf0b5a00e41ec840108161ec46a8850718b61c74029817700ed233e45f8b8a919b182430588539a761244685475f89e236a2326c64d2482232c26886110ebe35aa1cac8550f32214c3f6839491971934a1648c988ca119c60548c79a663852462c4f509e62fca461c60b0b461a242dd863510661da408982b088f70464251847a862f0c5c0b684da9183119c9f148bf956214dc5bf48bd8cea4f6a45dcd9906a122e663c909b082d22d643981ae916719e4243937e916301949ba48af83aa1a04947848d06e122b6447820a915709648b38208915303c401248a7867e52ea452c6a70c2e50048a8431789b24944327831685ff0bfc9ca48a380d20092385c26d0e1522861cb8210913f011c958489d8052324a00bc0172571226e00b92469133005c6c54895802e318233ec0170cf9224e00b93ba83a7005c0e94891802e2ca2447c0172455223600b91009117005c48c4889802e2c72443c01713cd221600b93669107005c9bb4881802e485243fc017254121f600b91f890f7005c8a34059802e0162062c017018921e600b90d48427005c1094671802e19c243bc017211d21ce00b908c90df005c848407d802e01f2012c0170049168600b85a090db098c80d486b8c0642a2430d27d00b5216e34385da90570b9416c472590c21a1c3928729105a20ac31a859110b521a61c5814890cf054c1cc48578b4a42c226fc4df087d04a6125812887a30dfc1e841e58952) (q (ReplayFast.packedGroup 6 0x339447945278cfa074c293493587ca18ea498cefd1e1212d473a492f825e036a496c0fd1c7124ae1a08a7c865b060c196492984b20822493c195033e08b2492c3b70772248e114921a92430414a5845699ca6040407e8dfa865b05f475b4241851209f4120832d0ad2168248fc569246d2476168810c8f4b05fc3d291130001246e1328b6e86270c4c2d049198df240d2488c3e50b41220e9f58882920f223c116490582420092431c4e510c629cc53f490393ea26f409b89ce91f7016ca438a5491f30cfc02d48ed884a23960e9852491c7032c22080b105b12376346868b20b91876500861d16b123667da8f0d1ca2112436548d58c0604048d0927908e11b2e0c785890d9523362d385ab1dd51bce34386f2916316442d9847d0a1210920c7c1010062063c3dd46cb8202026c36587ba911b180c620485b90de136a429c60310b51eee0188cee8f0319f4293474d8b720f1c2d1860921ae434a381c02f150a33ba0e8c1d10dbf073401246db804e438a36bc57f0afa089c94f46d18da613c429c906a8d9308a488146a3874e059c116461d85f22e3a2eed16b0b8a10fa2dfd25f2392468a15ec2bd03a248022c0c6f70aaa1602103c53f040d11ee304847a8b2b0f5c0f7822c8aef15dc2ca8ee309663b122cac49b093a3b2a2bbcb0b1dd1033627a80cc8adb02b411642218cd20df4110456b8ad615b40c1817f1ce915b66de81811b5515ae58f8dc6801b00344584569801a16fa2b3c00d161914460069370892300344464415801a47b21f2c00d21bd0f8e006907887af00349c5425f801a430a120c00d0c3901660068058847f00345c4423b801a429a11ac00d0dbd08b60068240840f1b8ca25410f837a19a44f440c184b24dec0d840bb801a07bc9d4408d8c0630e202ec00b000a02f2006c0bb011a0f4c0068235016a100c11d80c10ba20174646927b040e08fc11640c1847602ec12f8207047602ec00682350806023406080330da2043c216805d047e330c6698903198e0f5c262809b08921e9c38087b307ce0f0e2c7841484bf0a9c66c4235801a023411a825f18e24acc1038c8484bf023412f8ce7001a0f8c05d425f8176097c0d1823b00ba08fa12fc6d1268a043a11fc00d011a240c24a8cd2846b08fc11a808d04be16941e143e3854e32321e1c0bb054e1b44087843919b1097e05d82a10176100c1e1825f00ba330a1e1c05d1959097e48c805d0182023466383d521b24c9211fc0bb046a0a9c63a4235a3de0232116c2a111c90036006808d006e0f5c3d290c10946081c6c991591af9003600680bb054e1e9c380823b0176337c8ac8ccf045a102c669422d8176100c66188e70459017615380ba801b02ec153823b00ba003404685a90f4e0f0c05d88d9047e336447182a1195a09bc11a423f84761c0406080bb0da2043c2168cc7264a08b61508cac80bb02ec02e9116801b081c617808d097216a43d6882d0f621cc43d38113006e354c1168d51092234343058f4f001a4b3c58a40c18182081c6b7423b99ce0232116c08d097200dc368810f0ace15a485e932316c9030611680c1098a35a4060808d22b249ec2488d791a22327c3058f4f09de2c52116c0bb0806353a09ac37f236903062b5805b12222da2046c135017602342058d3e811b34dc05d840301821444116808d0dad08d62d88594845b03042888d4b0176344c32a8a8c811b03046a586d1021e34a4288933f089234bc2168d450b46246463d930d1a0602642dd82710176159c2b581a1192a0234017822d258e2ffa116cd2911f203046a588cd098a0f8c1f2874d10a503068ac81351a7602ec2b3856b040e34fc0608c95080634a44309265034223b43c082a10f76239c67540c1826a081c69f93510ad6456469d80bb080603046944207881602ea09ac4090175042e9928449262a1eda060c4c516d102ee08580c118c602ec19d823b045a2352060c10b080a312c67380c08217030467382351a6e03046738235026a352c2d582070da2043c07f810b087231ea103d0af265a014c606410b817603046738235005604d46a585ab05061d5441287590e4e1c6c08586d1021e351411f89191a5e16e420090a31a523494978926d040e05dc0a68c94847f31ec490843e846b1014085c0c10da2043c0858ce71a7e10d4219842704bd04d60608135047e08d46738d3e846b08d436892bb021d08d60608135046a08fc368810f0ace15a42b6891904061574341802b0ace15ac200850702ee339c6a28d2f1a5234dc2dc844900a61774978456d818204d411a823f0da2043c9839265087e4c346738d031a4a351463d8cf71a1508fe368810f0866109c21a840504bd08d609a80c10da2043c11a84350866109c11f825f9b1a35846428bad1add08fe05d833b11b908d60608ce7026a02ec19d88dd1a7d04d6271810b8176060c19d823b045a06d448240c181760cec12f823b045a30ec06081b5120e334a060c25f18761b4408784011986014c0608c8d1206456c2028177197e33340858cdf026a169495d8cd8826b00b4368810f0ace15a409a8c75040610e42ae8cd90d06238c867410b805a1b4408785670ad212842d49393026a1eb463a882d04064c145b240c181760cec8b140bb84be02ec36d80c1080a32fa060c57704be02ec63a8c3b0db61b24368810f0ace08b411a8569263e) (ReplayFast.packedGroup 6 0x20f432c4be597ca3f22629cefb19ce3e52522c22f046201a251dcf5f1f323cf47cd80a11f2d28962d088931449122620a8488921b42144868a3b09ce2912627c2bb0b4128fe06b8048921b13c42728a3e9213016c4868908914702cc44388a2989b016c27884f514dd312e8f78f94988b011c4444c41a04e13148274c3b8452461a484c90900b52a367768eff11ce3c1206ec0dd15191ace8a186b29873194419b4c37a422168261ac651066513f688584fc986700b401b8dac91ff014c47f4c0f885611625facdef0d0e37c25d3c88508b1033e0678b4c92e325c449b4ba1a4d62f7a55ecba7157a2e845de4ba7957a0dfc1bc8ba6972728bc4e184ef146d2c9e5c98b26950348cc6084a4799ce303a516d00b19ce3ca2232c465145a291c2338bf4945b118c2348a2c94f729ec54084e709de29aa540ca8109d22eea53dcbc514f613d45da499d933a3bd2617cce71e4a12847964c2b98563c72616c4971cad30ae78d84971e31251e4a3843e984b17e41fc4c0fa01e3ffc7b691191d85303653d84eb150107fe0df851683eb07fc0fa822c97f340248f78f2697e739fc6738ec697c70f3410093dc8b97072c2e54a4b8cfa14924b3c6c50771144618c93eb0a2111965258c2b08ca2fe24b2d26b13e515de4b28577096e259a5f0c6f70c7d2f463bb82fa96070b6458182dc979b0e4c16e4bc98476053a5cec4c3229d2e5e160892497233e8c6738f0297131a9461e4b638bca0b6416e838d25a92cde1c292d496534fac1f2445187221142188c31106711c9625b8724964b117c4f94b1f8a3a122a58eceef19ce3d2258ad00f19ce3cb210ec45b043a11624f9cb63249a27cc23189fa961b27d45ad846716dd2c2e7818fa31f864fa47514b0385660e62460ca69118226f24aac45b08b249ac114823712a925b61d3896c80f71a340f1807a95d72bac96a4aef88be1b54367862511092bae55d930a929310fc4a48444931f263c2224ae78936418a572c93712d3339c74089691d052af655e8ad906f62afa56bd01919ce3cca569d00919ce3c9a566c87b05dd2a4e24092ae9117194444549b38b7226ca20bc779213e105a4b7c56f12dd260e1508982872b14cc1ca40e38452038a35ec6e30d7922461e68890892309642484189848a062249cc4b112711bbe2d38c7881871bbc06147898dde1e2244dd2ab113521fe417887e90f320bc43c49758dd625d2546c24b22610af607582bc8ebf1bb43af416588ce46ca040c165010101e633c8078905f20bc2354a8581160214047846b0049108e1228422950700b454143c7878e39ca35ec3411c2509c637586bc813f09c404f418982ba06223c4c4ef0f1129f629a93a28c571bac3154a7384b2441252fc0a7058e4b8452cc025062707341894971894e25c249bca59126e39c252cd019203a12dc7634a5394a63a7424c8fa492e312b44b84a559cb604048054a53892a12bc7524a4f9f463a8c25c8fc293af18644eb4a3d866a518c43b4997879a21f44944331932e09dc1984967893e259c80b436385b20d8c16e4a2b9e0647bc7d14a29861e4b52513c6e31721222ea31888a944b105426e49eb9e0e47bc7d3492b93d624aa511c38d057d0c4e1e6831306e5282e677922321a512165a9908716850bfe17082fe86270aec18983708297052c59d40ad815a0afa010c021090925968b98965231215da4f4c86f09a601a24f3cfa719ce3c1a094c37d02510496092831482a7171c217815293af185c09749d58d1238624e5cf1323de3f62286cf691fc23d1c7888fed0a1a3aca4e2c6cf0d59033612280cc936f36fc4dacce71be926ce2d28d910bb1149e947848d0d010fd61fa8526935b074c29148b3845e02cc43b45c3891a0852243c42d1166170a0a9c48702a50196032816907f126968ef9398815f02bc0e9842492ef25dc44445bda37a44722c6c4f7262502862de80a10892163499249a380a601447a249a1892e23aa4cec60b1e59266e2248cd7263211ba4ccc279032608ec023822d00d202b401247a5820a1e924cbc6510669265632891f0836308dc11486c9081606c24c9d00f239e3b0a4c8c237053e0bba4c7c54923c9263620582aa9317016c27b8b6c930f194419c45dd8b2e17724c2d16721260f8a4c1c261074643dc89a83e293030b3415544d589724b9a11cc4d5046906b61158239035925fe1f182aa92f74e342428dd681cb43d4340407f80fe03924bbc03f03651986375866092eb1bb43718c2a8cff2bdca1f8a548cf70dd433d867e92e708545354971926e3ba24b7caef0a7a14bc57246818d024f6220fc41f0ecd1a8600e80f48d371a6c350496d8ca208d24b5ce3723de395218bd0f5062d25a625a84b91e71259e25a857692cb15dc25c91728b83170433d85a092c733242d0496194de0d04599495f96720d0453a433d867a27b24adc95b142d25765ca810501fa225a4adca37067e2812495cb9712562f324acc05b165e485c5b6495790261e1402d8a7524fe2ce233fc67f0b4125460a6826107ad253e51184631465253607e8000929719f4a3a49498a3a4c2a4a3d30b0a9e11124a2c4a3097239b24a1ce2b1c66128471746a18d4208d24a0d16b087524fe924843e927b24f425a84b71f5924f67d484b91fa524ee2598ea8927312e425b9018926f12bc25884ab203d194632885a091e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49420085e50dfa141c14f835111760e9c329891f198907ee216855d0cf212049e5823481cb10b42ae81d501ca14a2092d4b7024907ce235824315ad05be52e87d713be26bc20683e109a104962f2829f024a0b242f18a5708d60ea41748231046e03bc0f991d709220e6433d923712c605ba0f9c35119c605be287840c824b52dc2f2863f02dd03b62e28259015a15441e6840d002e03b44418065035e28940f9800d07f103b612c8af507e603b436a86cf0dba115c2b38625024a0dac15c899682df295c69385e50dfa05bc12c82a505aa0ad414f9243075217141e68017081a1b6403282e7035e08b40fd844c82df0a7c1528d2706a20f3416a85c50ca20ad492183a919c6103488683f9003205bc19c92370b862b9c5ef45c38096336c43085c3125a3492694cc5b0c5a2702076c3cd0ece08c40768143057d349e52b85e5054a0b5415685d1153f0acc0a58569153d264652e87d709ee0e9236cc3a9082a342c4c886d894b30f3496a80b114b1245648a8fd89a4b245480e8f1b1c1634862d590ae922b47bc48a8dc6877b0ef47a68c2b203a382c2d5932c877b348469283bd1285349671084a11c3534867ad84a11ea9134632484eb02c213449a5946a98d331a40124d139126252a2d7c9bd139e28044f78903048a1b8c2d74975937a27b44e78a01292a27d24abc05b078234144ba8d11073a06f4443824712ae29bc5998b8b16c219240ad86690aca4c024abcd130252255a496cac719ce24b46e34d1d9562273c2348ab29a0b2a8c52692171561284e43c8dd719291dc631f8d0f1a0a1dc449c8a6b16e62db45558b3d131604a230fc61f1425325606d82e88ae7016c64a83c112ea34743f4880f0ae62bec17b89fa9a3b44b42f88a629a33262c5354d158526009235eca6f0d7a056c5994d13849615ea688cb2b14ca485c5a14c9596fa2cfc5bb8129155925664ac8a6a93630f3464a8a728d7b016c68789b116da2ccc53786bd171526c612a89b114d629d49e68a629a1f016c4fa8a0113da26f423089fa953f28044fd89cf153e27ba32ec6ed0cb9221e4f689bd242e27ea350c263110e10b42bf43d7a22a0f5c35081509a1b1f5c4d784e71381079620a81e49a174434177483b90020414080883b23de368a682cdb701fa38c25ddcbbb05f2304212ec25d0aae495a681c4ef135d33e612e8557015933de0a68b70815b083c8a680ac99e3099c0734ceb829e047c1074cc3858a330a4b5c007150520064b5880099cb2d4c17c8b8699bf26f417c8a6699b707ec47840d3818e034c0124cd9965218ea66aca71287a2cd2669c0cf02960dbc2bb4ccf89663aba666cebd096a3f7245dc8bb0a0d25ae07e896a999732f465c4987a5d6261c1a8492f85d208c411b892e998f08c4114820899870d441438299062350741884365845e0d9419c4cbf85d621e417486d50d9e036c0908a0897631b4c30e4a158472053c43b812106710c4643c82e9046e0c4406d446388c611a450a48019b8647bc703414b9002052c95a4b2788ce2ec24b7c46912dd22a607688a89327402c8f78f28910f221c0d746d98db213724a1cf2f09423cda28fc193045907ee0fd81f3045908e6008917e8143250c5ca8b2719ce264c05080ff120507968af851f04720792652ca1714720dfc4e94c9d99ce316c6e38e391de616a404c8a8294db139c27a8a6c8c4313c402d41c9994a3272043d253010e18840e44cb990ee0ce265ac675267932c65de8c1305f228e2656cf1519ce3f720f2c41522a506360c681e495cf42fc9bf48df91be2dca509cb6d155614f42f28b72831b063457384b314252b9e0c68ae7203932a6296931a994b329425384a91fb932967f984b31fb1324e12c8c9292c705a426e86c512c5328685c8860993f372407f8e3a86df4394096836e83cb4fec0f2901f092a419264ecff11fea12b47ed461f8c3e14ec29c85e5156d187e558853f0bca2e2a1b7c36f06da187ca004c999b023ae264bd04f20b612848054ad7882a005a4a2c861128a272c62d868b15ad258e36686d512c52c5e58b8a3705ee304264ac20f038e21f2645cc8b0259324e108914d262d32365b782f713e90f065c38ab312262e3c5a2890f0781322e87291209913339c7c2477d9fae3db47c18fff0efa401a050cec31d0e3a4c76080a11d7d321e0198e3698b73cdc673901c98532e2c558837d16851b6636686d50db2258a58cc90915a5284e24e90108d7b093435e49db95662e3c1be8b44928b2c6451c82f7182522ae509837913b5176662d85d88adb15b445545298cfa14a24a1c943128a30a472e4927828a051c0f980db124d32166e893790b41320602d8b53067e2cca63ecde101fa391263dc6ed273a313e3768658847f016c5a6833f165d050e11f8c4f028531d601b802d1b5d31c633886aa98df03f470c45698ad204040828da098d321cc0344c658ca2475261bd3b90bb515b606980c710e64552055c0ab0ad9050e11f8c3681ab3acc7888fd702863f92064c0d5019221ca631d0c71c9d0fde71e8ce71cb905c60b883f6958f382c07e8e5893bb0b844ee47df8fbe02322c6c6490b190fde07883f6940f281c4f8493b927a3a7449d8eac9573490c9854a518b322ae45288341158d31860198c5e98bb16ec62f4c5ba19a0f62459c2371165271e12389c69373095412589b898ab) (ReplayFast.packedGroup 6 0x52c1b787708db339bc77281dd1a3914360e380b289b7052c1bac61f13e63fa21b5c2f9153907ce0b7836b08d6008414f81f3059217942198437085202441ef83fd080a475c89c8a73002e1b6445141f380420a7c0b7836b086621b40f9837514ad07ce7ac85e50c3e3d445d8905a80bf116c02f829682df05bc6618a5682df2204010816f05920f7c0f9835082df008421b836b08663d6444083fd0bc60aa42028e2506a20c7467184db0a1a05ba440c35110770a4452b44db9b4e240c7458db518d63b3a26cc4d909b61b149f941af84c614140d747718ee2413c2528eda8efb2cfc60e8b4e8ee33b74828849f20b51b86772906b094a417a36ec0ad05a916366378e6886d700840238433080a16349128193033a179421b829f05520ff41b586dd059232fc368c9c10fae1b4407246dd936241ec034436b804211ac2c68405008e005c21992250bca10dc15282a90ba205441b582c90db347ac1cc458d8bc60084235829f008e16341a846d18da2297235ec29311011a864558a1e8d2f048c42d46798afa248c2bf460da0a6415c24e904c80430aa401045df8dee45e22e1c4570295170667b89ca8b5f12dc667458d8ca22852293c8a908bd1436536805a89a31f5c68183a48917074c2944487856a325220fc0251152107a092c1251439118e4f98ad286271b3c16a8a5908b6255418988a886c308a42ef4311805601c210ac649166106a65388a79137903964f2860c814333ac108404990f247ac64a4021a96e039401080490142441c14f836122e902862ab80d90bc60b2467c8aff056a10045d04049854a012416482d308d600842f280e50a0a10040a681a9070a212c21686fb074618fc23585d1053e005c10a82df0486105405089f504e2200210ac84b0a5618fc02d85af04e2291c9df41a98a0a0b242f193d50ca20a7c0d4801680930084072804905aa035c89293d5053e07ce1888a5680930b2c07291250bc611ac01085e508024f5431f922f0ca2012414f80170332052c6568569136e268c8758b131e1d0086010904701c90086a5b85e50c7e11ac072833b053e07cc16582d3224a178c21c80cb01ae005c436840d0afa008419c83e10dc208520f9c0e50b0a07ca1d9c58727621c4a0f9c0e50bca0a7c23581f30592178c00b83b310da15f436281a9873206a41a843b3881a0a9414f846b07660124350802113821f5c1d284f51b4e327478d8f6f06b63962010c2eb192a143c36a802087670a7c183917b06c31b1c1758a56842b0e943eb8361135d07ce07282a5053e11ac16a85c50b4207cc436843d0afa15fc36186c7044a08a417792d5293a0dc20f9c0e50bca0a9416a82ad053e174429581f3042a27043709205157a15a465889d30766283a10ac2d5042a115e1598a56842b052c5d88cac83e70b542e2846b0b4245ec2ef8229045607cc0a680491382103416a846b056a0acc1778339157a30940b78569009624520f9c457029a07cc10a445785aa0acc0a6814b16e1113e114858286cb30bc3be416f94f62e4c53582f91501039607280d101ca03641b2834f01ca10c406b80cb0872178c2f282d105960d9416983cd06760a7c1a6801702de069431f8cd3195a14345d8891a82df0f3420683390a1e05ba1b2c0e50bca035c06584390bc60b4c1e682cb05a20a7c00b83650802141c6eb802502e227cc30f8a2c889b0ba422782ea86cb0f3420683390a1e053431f8ae512890ce6449897a81cb52dc072412993f628044e7812913dd09c608281011b3a339c6d141fb917e2802072c46b01ca0e8c2f2833b06920d3c14f82a506721004283827105920e141da8391029a012450985e3002e224c6eb81fb062a18fc12184150aee20ec4fa42718a0e100423585d105aa17142d088931bae0d940eb9287190a1b1c138838721ea26ac31f844c863730bc18d444d93e60c6c61783bd900227d218dce071e2e395480785ab01fa4b32138d2870d861b8412d850709c618fc23583150c4a09c418d4375a48627ca18dc049198e3d5c4f4889084e304c411c92f924862f7c295805b13e61af418d827119a90d9623582d50b8a16846eb814d00920d9415c886f004a13842898a9286cb053423582d50b8a168431f83151296343c30f855d14aa25a441d433988d617940728349069e0a9400b863f053e0cec1b282c9070a0ed41c8814d067201241d1852b085a157433c8079192a090c664841510c225cc10a844c86cb18fc1b2928704b61b1c1ba9185070e487487a852b077a29ac4c5844d925a2c5c502858d14650ef6626892d07790dd61ba8cc71eae0bbc97c437584724be492183751a1e27cc626880086eb24b4687436585aa11ac00b814d00920d942e082b906264e34430892d12062fca1b2c46b002e178c1b283398ba2187c19c43658c7e11ac216855d00f20c546878da71a26218219cc14d0ee1039608680e4835317041b2830f06e906661878cca824b118c50d40e5824a0ce42818199034a06a4200846b0bca138c19d829f054a0d347128049089a0ddc16480e5002e295c31f846b0ba2020492182e9192a22b40758115090e14ac22b846597623d4222bc45708ca1a5c5fb4457963a3dcc815903d00ae16c447e40e5859218fc235839901ca149c00b91eb192a122c2bb89c0889b01242e8836b24aa01a4448436b94ae0b541568a9e8673)) (q (ReplayFast.packedGroup 6 0x17140e4816e80cf02442068067226a06cc144827d0bc6168421680ed00ce0a2413e855d0a52120424681e5132a309414b40ed859602440d9907d10fa0ad4076405f8bc6168415582d501ae032c2068575067222ea00bc0871aaa07cc048846b0bc61684282840100be005c2b682f114ad005e0438d5503e6024423585e30b421414200805f0596005c21e82ab033e06541b2818d05e2445414b42f1856649ac178418d831a1b721b2c5e30b8a1944514833480bf35540f982ab05aa10e406b80d9019610c42ba805f06ea27cc0a8909502de04841b2437586ea3d42294c42d0a521572232c259028e41fc23280830369188e27884e715b9187e38d800900ed172e5ed8a3708ce3042119c23319ce327a119ce0d01fe396a045c08b1952235c5c541ad854206b205dc23301751706271897080bf1ac402f4595905e2b32078c0f1168d14361c48cd0894b20bc44c427b84f62412231c1610c990dbe13c8a5e862706844cc41ad835a2612120c27b0481083e01f85948177089405d40b7804e02da0ccc3a312a1005e04385050bca3554235842d086606642ae820f08ba4e1400b807905e20b14143829d19290bc60a589f30a19083e0438d5514ad06660438d5503e611ac52b83a9124e247a0c6c09104b241fc0c6820f0526144c2e5418da2c241fc248416f819e08fc43b408b91be2db2043c18d08520f7c21b808705e2022c0cc816f0b0a0a94162846b076e221c112822901660c4c2ba801682df021c0cc846b02de118a0c6c199031a161404382f1011611ac2f182c500420edc443822706de0c4e288892d06250dbe14e8c388627187c7e6418d8332022c17880870bca0b140a68cd319ee3d42043c199208e0bc404582d1010e084402283a304b61292043c2f101160b4410882c50bc61794022907f20f60664235816f031a10a40a7801902420cc4368808710fd0636178808b05a208440228199256206347a842f185e20c4c0a68437011606642e0858508120dba2e0c2f10626053421b808b0332187c4968ff10db2414a189c46b05e20f7c21b808b0422053c00c846504b606649be842902de295c496891508ba27cc7de42f18116066417885c10b0a0534572892d06251706178808b033205345728f5085e30084045819926fa452c49685e503320bc22b9d3470ee2253a252d07b1792084220fc88f083d0c4e48d8bf88117022c21c8433085a14ac0cc85d108d617942f18021058a0a1c18985851d920ee41db8881110e1b14361822504520dcc05984a513e60a9c00b840d12f60f844308572894b0a744594313886600840cc846b0626411c231c05b06661292189c08b0866008421c842d033211ac52b845d122a27cc7de91c7054e1aca045c08b08660084216888103321614496846285e305bc23586230b8a1f5c69480e4811710e4219842d033211ac2f282d505e2021404588c9208e016c2e08403119e0c4c58684f511450c4e22e831308b1233e2e1850c8b830b542e185c0919324b40b78433033211ac52b85c50c450bc621c816f0bca10cc0cc846b1192411c0a682f0919324b46d38adf13cd188e569862313cd22ce4598c38911f0fcc2934887877248e41db488187720edc363929c900339546738e368ee311a4464462392562a54234921e8a1b3f5c6738f1088cb223c10741fb919e25bc0fd43a793e6293a0ccc40503310dbe0f985e508d63d64178c2f10667245452b42f18d66240c5038e9a83330664199814d04720364178855715fe45d45ef86c70802117a199c19900420dbc1998881052a008402d85e511460e9c1628045171a32fc4f98289110e339490b89e316590e9e232892286df0664010846b06de0a5448a436f83320cce0108a57052b452c0a64087a0f6021c28682ed004a1b543678a08833300842f284e3033244ac205833305a20b14143829d052a45043598a5705d2012492a814b12063a6a199c0210bca016c1d391410ee2314c16580d906dd0a562358021033244ac19941998042179427185d1052a0b44162819907720edc8a586c50d861b1c112822704520dcc176840b053a0cdc28886b30251144647d93df05ee4f820ccc295050e0b1416880210bca138c2e8846b0dfa102c200829d002e06648a086b314ae0ba40249255025106662f185c503310a5601085e509c61744235805b0a220ee41db914b0d8a1b1c11382290816100400b82ab08be0a244f98b0b12ca28fc1558819052a0cd42ba862312a6032c094895d100125964ab8887240a262a288c02108020e9c8a08b0b12ca295a1d3c02108d60cce2e28a5683330e9c4458651033200749c485110665262e9ef82f711f525ce2568ba892d300a493684b922264e4a4aac2511371252e72391ef1c6925161488e08925b313468c49239e1a339c7d6491f84b215b47ab927711b7022446d49158b8a450247ec25513e121de6258efa8d9b0954a2445c590ee46748d486cd0daa17144b648bb8a1e33ca455cdf31bc612846f5436f8296033c1b78b9e91072c140df81bd067e2e8a252c8a314ae05347a884f51fa23a9c44184a505660dbc7e248a399be29c2441c14d1f3a3a9ca57936b05f2240a43bd19d05220ad416282ab066e022c43b4881a33a0a44162898c8f072d541a18a708ee30aac3598289143226f43c189ec889f116422d86c7089d0dd630f837513e6) (ReplayFast.packedGroup 6 0x3e143dd80750e261c543808753264a3e24214842b1f26468472147bb8ee21eec6ef47eb820a42ba0d1c03d0346528a36fc7eb1c861dc436f8dde8ee310243b847eb8fd60a846ef47eb842e3be43ba8f8700a61fac7c9843719111fae10b8ef90b4e42bc3ddc1051f191dd610b8ef907fa32223b9c2c705d91dc63b38f848767131402990af076601d23b3c21719ce3be2392c05308c91c8639390da8dbf085c77c8c890e421b7c7c980fd042e3be44a687170e461eec2148f888e4303f43908f85080a3e3c0c1829f1efd1c860bb82171df216b48f792cd026e075c0a68e988dbf03f410b8ef90056169c8d087590e4e02f42a5c007215d085e10b82cf059a0b047c98e431eba0a9c6ef802701fa4b7438f876919d21c9210bc54b1c860b0c14e82a51efe3d7479d82e10dbe4a64443821711f51b7e2a58e4305860a741538f8100821b7c0688a568dbf377c1528f7f075a32fc1748e990d92387a2a5c6df054e377a1fbc3ad00a2314417083f70a961dca36fc7250e420b147c986df1f0a03f4a6746df81fa009c7c0829d1e761d9c38b8723017e33bc0f186de8ecf014497647219eba009c07e92dd0e421dd47c082a51efe3144392c29d1e751b7e7c484271f2117662d285d88dbb00dc0198e32868729ac02d834316991b6673a8efd09463c12358c4590ece0ffc1fd91d6866f27ec57c89f6815b3dd406c83970ab641fc83d88a10bca14a491382db0d620a7415282ef066e42046e08ab501591b4600b82dc8d6b2d4c59d80ed16a24d6c5a74443872e110a358c5e501b233fa11cc05108c902b605682bf04b208e2356c6710d591aae0188c7705090bc61788f348bc7182400580030942469c1ed43618bc60d82326c1bf23550d8627f83f118b20d8422f421b8c8e199c23a92830fd61fb43fe881f0436468a2f1c3f10d8e1b5427f8a988b8b00fc01e810c8b870084216458d8b5616b47d643658b620d922b6d0831f523f1c24a8fcc8a531b1c4e2451f8726246226dc1b304c63112232c02b2529110e2ad8210825f08c409742f197a60bc472e443d8d8a498a216c39105b90fde96282e117a21d821e0c26723b50ef64628bd684e32b0413843758d6e4dba1b6cab1026e29ba1b2c2e100ae1ad21adc50b117107c60f8851e86731b1c36786aa8667124c254905085930b244a18c2a8637294c5d7431782464afa178ce6b18590b4e2d28a82859325cc615428f8bca2d8c221427d9f520c147544271978e2b0a119c89309c108762d18c5683f7016c19f8aa283f323e459a41f39f463d3c7bd41e580420b620e4d28f10cd06b62d18724833f0314084412f846e04bc454415f848a271a094d251062d0496148924282030fc45d340b3824a2ecc2348b2680cb07c40a440178bca005a02fc49f1f49005e31f8017059e07cc02f842902be0b4c164846b00ca02440d991351876040402380b3111207e40238399180619ea032c017059e07cc02f83fd08520b4c1648065033e04a40d6419f833e23647dc419f83f604a61df819e80cb005c16781f300be0ff40af82d3059201940d68385077e04a495e8861051e4f84204858c8253398c7b88f2706b610246d340659ec63c0c725835b08121aca02fc15f03e6005c16982c9059e11ac032809103ca09c408081fb12462a842e287d104861bf42f1805e8203024415581c9036501960af81f3002e0b4c16785d1043a01940d68391070a0efc0948c5b07ee04048e3412980b61954094810125824aa2032c21d02be07cc00b82c9059e248c0fd81f3002e0b3c4f382d3077e313403291c6843b057c0f98017059e079656981e5257a2c520f2c923145612b47d1415f82be005c16781f3080a0b4c164846b03ca07ec49181ad0122141413886fd154217142f1824300bd07ee52b8bb1171a2c320f2c15f002e0b3c20282d3059207940488505162a295c5d88b8d03f507960af801703e60b3c20281ad04662ec449141ad88d60cca0afc017059e07cc4c68401080a138c16982c90ba20e441c283bf03ca0244281878b04c209f45c6821d035a10b491d90e902be09c4094415f877a0c6c0af8c9684fb07cc1df89f3002e0b3c16981f3080a0efc0f2809107220e1427185d1025220049df80fd19ce381a0fdc573077907960f98017077e0e141c882cf131a0a24200840509c60b4c16485d1029a141c14781e5171a0874216851103f624c449e824199ce3a720fdc3bf09c607ec0f2423383e6005c167846b066628aa0fdc4e300b604a41e0841b03f6264c17b88bf160107ee0fd840b046507ce31f8241004210a400b82c9059e07cc1c8834f0b0a053414f83fd125a510c4f98b8d13510906202802083cb27cc4ab41c9851209f41c8814d012244d461d878b04c243dc36382ed07c5017e02f8c64833f08744f940178bca18fc00b4107849a041a0c6c6e30d1d05be76c8bf92012128c8264143a172514a076c8fd16a5005e2f2801680cf0db465e86de80cb04044a5405f8482265200bc017058a0a1c0438d5503e60a7402f81b105d2295a02fccbf14ad005e0438d5503e6024423582ab002e10dc214840507fa10cc16a81b3187644d4436846508b61bf42e4814309b5005e0438d5503e602441558017081a017c43687d1232610b4679845d00c9017e2358017010e35540f9809100be0b2c0d982ab0dfa019c23286d10b86))) (q (q (ReplayFast.packedGroup 6 0x14f409a430d80260c3451e42b9895a12bc000427984b2224210ec6890439023613c82b9004901ce6018c9325f9017602e8eaf1d660dcc75d832d1d6216e40398e77081202346d7432d80ba3abc215805d1d5e38a419684091b5d0cb60398e7706e63aec8d083731d7601cc73b85a70eb21c9c75980ff0a96436a039c05d1d5e478c1b98ebb08120a946d78e9b1d66180c082840503660cb44e4405d80ba39dc01c8ca30eb21ebc1b9911d1d75017602e82a71b5d017675983731d76339c73b802d110616ec748805d058638a202ec3731d7600b444185b91d6216ec74881050b4a210c3d487d30c0611bc223930b0a1202c43d588250bb611c437385b70f621ca43d387d907a602d436d807319f601744a480971d6a178c21188b087a31a1c63c43b3896600021cdd1dd002d0dce1b98017011e4e021b9c0171d5e339c4348e7683d700ac1d94049856601220e0d1f503d640cc0e08ad505f22afa0e0c1eb251a07045de82f9182507060f5824703820dcc6088bb90dc60dfc1d887d117350dce0f582f9169907060f5837303820e6c23383d126ca2daa1e8c70317a90e6e3818c0683831e7441a87a10f321e6c8f181c1037e199c29b91cb1422103c22e85cb0dc614644be8bb917b20e6c1bf83d10896497c40e86450e99146623382f9175507ae946903323c605dc4e98a390e0628c48fa8a17194a07ac8f18a3913a6329428c47038a9221b228cd1e3142e092442487d112b507ae29b8667037e09243d087430f3240fc0f591cb0a3204643814373a3c647d44e042bd97c2160a0e6c3cd05660af41b982d5039a0a1c01282938526325230fc5ab0c3d1c1e04d8706916f169c1fb43af875e1b4232ec6490cb90a2e14593949167478c55048af822e04ea456c49311d5228e4978a5688b722a422d48a181fa277237fc0d10165027602985b125890136026809d0dfd22661fd85f2911f4c2c2204847946e32945178a1714ee270a290cbf1108e501a180c3010a4212dc24f9062911324dc49c85c1096a41aa3fbc6890b462382262d353098a1f6c31ac7f709f5087631a8591043920de2778f4e8c6b168c31a8837227501ce07f80270e3a1ca4039800721b50ac634485a30b7631e441187690226182c15848838c061762331c0530cc5171e367842f2952171a002c0050505187e01a880d216a187c3ac428ba12e0a2a3b5c49716c9167e2cb859e841f08ac10745e38b52178a366c02d0ed5193629a864c817708c405d401b8a72006a1c4c38917d9057e125815e84af095c8f186cc91034d3c4c3487b86ee334a231c46306510c4e0ce83128b3f167c4bd452f879a31c228ac6670a5e1452228c55101b211423bace3519ce391a350c5551ec1083628c820d25050ebe16e83af05a90fe62a6838b115d006e12884f300350f0e0239094875f023c165810c875332e41a843a385ba288c16c43378396106c3c043018a421b82000c33700023b2c43b8eeb0b4a0f643d8871d075e36e41d48e8306023b9c19b829d054a0e8a1d4c00107510e8e746876b1d590cde0008ecb005a0f0a180c40110ee3bac0008ecb1dba169476883af1b7200b442180530f621c741d14001866e00041d78db907fa3b440298edd020a0a94741802b0fd601d42c387130e020c0219bc00107fa3b4476e83af1b720cdc1528e82866f014c46687ea80030ff47688ead080a3b9c1d78db900023a0c0158cab0e261c040298edd0fd6161c466830187d611241fc4001880a3b9c1d78db91d5a060c76e810500021c5c3bb8337021a10dc775860306020b341d68ebc866f3b741d78db9020a10147738ead030606cc4e483370c063baa331c09b004e03fc11993c68c4b014c85743f988523b521fbc18308c90f0e6dc83af875e0a9c74143af88120ea66738eca8747041403a433785a20b1414e82cf1c663a547468ebd01fa02641fb420b846208a410542338f661c04029844907860faa0fdc86f0465031e1a48967147902ce16680b31aaa4caa059c2a5058611ac52b80b30d06031c090812303f60a7417541fb8daa1b3c43d863f0c49031e2358a572656031c83b40b38196295c161846b007e07ec0598231023e345417441fb94ae0b0c1148153853a0ba2059c29d0586295c995803f08d621cc115822d01de0ea416680db02420e8c063919d171a0b4465f887905d6284c048803f08d621cc05a8131036a138c202863f232614a40a9852b0a9e07ec51d8337016637a47d18fc1005a2f3c8674337890a52bc37883af231a0be440986a113da0cdc331935c83f72a8464083f90eea0be45a289f3161e07ea3bacc81154e02cc5878b2311062e921fcd4af075a1bc42348aa700b6220c85d43a9971a0244a5283f8818f08ac0f781f7018e21f400680808747019c0778774847b2b141b589d084570e8c11e822b24d10e8e1d483a314ad21de8f1801690d3023c48e42e7825212320fac2e705b1065e12c91e308d60224041819703ea22b2433c25923c611ac494927711b644e2427c4270d6120be8f1846b019101668f1846b00b2222240fd1ef1b7a3bfc47f8f0c80cb047c03243bd877a2a1a400c4dd07f11eee090886924a51d9e1ce87668eeb482c4274771873a14d43b3c66f0ac222da3a9c5a704711c562d586df80560a0a10bc2170eea3e1a10bc6df1e761dc46ef8051042e3be40158f8d0ece) (ReplayFast.packedGroup 6 0x1c34074849b0c0201f430b83fb0c6e179431e43fb81d20f4c8e643f5a73618ba074c51d0c721cd43a283fb01d21c340ef85650ac2158c2af83df080e2b3c4698ae315ba106c1fa9202880f1c3403e85650ac61e6c61e8601093e2b241b08ad081d31d142b2855f080e2d84213807d093246fc1f880e908b22efc23586171109126621380f107be01f43a285610ac6157c5ff8c1515ba262424581370c2e2a44442884e880f01f42b085630a92101c1b08bfd20da2b6c300813709322a3c28285ee880f15942b08b5e87f7075c3a285410bde0fec38684070e22134c402870108e22262269c07d0ac2157c2a285430d06127c26943fb80fa109c2a8855b07f630f42ab85650ac2158c2af8be9177e30522a0c74500fa138c2a0870d0bf61c4463686010ab630f22fdc07d0aca15842b1855f07fe411c2a8855b17d2305461e8c168a83150420487108a83138c295937d0e8a12ac2af806b02fe29cc545451d8c7214741fe87348a4f158c2af83c30a4e053430087db02ee124c31a451d8be6147439a4527808e15842b183c31806054430086bf022a33f228ec0470ac2101420485ef0e2211c43dc87b70f6a20243e193030c5e109c386851d03ae0f0c60186010d7e124c64d451d80fa15842af85430a8a124c34184d3987a1802256c61102363bda1eec7c308d90b2e0bf910b09f5068e05480a70e9101f61ee82cb0bf618dc31c807d09a6147430085270e6a12b425c85ef0e8a080c0d191e30e2202cc217864b0c5e11b486287148a4f0f7431c843500f9147625084f889a701f41ee863909a613e621a873489a701f42fd82cb0c6e168c1ee863909a6192c01c84f889a701f41ee8639059618dc2fd84d30e2200b42d184f989f20f6a269c3dd0c7201f42fd82cb0c6e134c3a290c109f31e9c3d9846d085e18ba269c3dd0c72023c059407d8bf60b2c31b85a307ba18e438684d309f21cd43ee8d590c02201440487b30f5a11b41ed8cb7218218bc016864b0e8a02a438882750166048c03e44f987ba18e438684d3059618dc2fd842b25fe18ba269c5fb096612a43df873487bb0b2c2fd863707ba1c34343868b0e6a134c25487be89a717ec165863707ba1c3434384d30c9609d42b285611ab220244138c490cd60b0426686af03c62f74604833715b1134e27c85ef0d0e1a2c39a84d3113113e62548d5910161d6c3b744d38d0e1a2c39a85650ac610142f784a91ab22014204870119ba1c421eec5fb059618dc1ee864b09a6339c39a44d3884e1dd431743dd8bf60b2c31b84f90bde134c1ee84050e690f761ee8601016a15842b1855f07a612e42a0851d17fa4fd41b08c0489a709d42fd82cb0c6e0f7430084f90bde168c05a85650ac21d1409187c1008a13343448cc10c5e109c28e8d95163e1afc26982b10cd62524293926b06722c848f18c2705ee290227cc5a30f8a1cd401984ad07b61eb43fc87d509f2192a3eac7c50e6a12b401985a31b620f6a27cc4ad0ac6157c27c8655054a1a523e2c3dd0c0215942b1855f084e18bc2dc8cd70f8a1ecc3fc88230eea192c85184cd0f821d1425884f909f619540bf869505461c423e0c12327211dd62b28cd70f921d6c39483dd0c0200c44068c8f0eea1d121eec3dd0e6a1f0431787dd084e1c323e0c3dd0e6a159466b87c50f6a352424b87bf880a17ba1eec03307b91dd60eb83c287df15942b183ee8e9334049b68d2c8e0b15942b187c10f661c143d3934307d1150631c862f0e6a16a425c85408d1715842af87490966201a165c2cb0735150698187bf272d0b2e2fd82cb0ac2157c2188439086e19ac31787350e1a4db425987c50f6620243d38541196e1a2c32582cf09991896218862e88e315942b18cdc83d70434359862507fa10140f58f031e0e36f477f8e351e16180c0298027149228d403a84f10e2e1f5423841eb83d637c46f68de91b3e235430193d3149107ae3ba8fcf1f66014c0f58d211f924b0c7ea47758056169c8578283000e014c3ac8faf0e423922312c7751092189420089e710ce339c7d58fa30b4e180c46a929309ee2922433cefd1e1616944b594b08fd7014c3f546258c4a3bf477f93a71e1518966738fab1f3e169c31248499bc620766738dbc8fa7478c23580db056a1f4a0e3c929038e219a225d2df05b106468f1846b028e064422547d390e608b229bd0e923ae14da3d7c02105b91ea619d8ec88627031403e8cf083eb1b1436a85ca83931794204810d08d60a7c93283fd07be0a9405682d905ba0e4c961863b156a084c353869f07ca11044718b630f5232e40fa81c906a20c4c89c46e184ae4372331cfc31f72198c7da43018dc20c045e180008f532ae45b146e186021b84000849d1dbd1e6e2aa86f7080a15f200fc17902fa007a115c14d00b901661158058832f08ac0cb40ab845602aa3a6c22b12211af61158cd883e308ac0f8469b845625fa322c22b12c50f5e11583d6891308ac24445cb845624d22b3c22b16510c4e11583128a9708ac34d400d8456003229bc22b0acd1056115841487cb08ac1f243e384560f8a28cc22b1ed5097e115825e847708ac11d4235845608d2116c22b0459121e829904520d2223479943b3896a0eca122c2452815108e008842288df0e2c15982d705320a1c024444b845609644834423803a121a1b9c6bd11350cb61f08a7e826b)) (q (ReplayFast.packedGroup 6 0x2032162cab7026e29d213cc035141909063f880e8846700bc0148da0803f007c54b82f911e50646199904f092e416a0c7c5731f7903fe3438fe880f7064413c40759d46090474e80751c4e01ec2158ea080f7090474e80751c4e010c207807b1d5210dc20484051d5636b40d98ea707fa15c474f844901fe0ef497a818f0d0e00049a78c3d1d2e3a9408d850b092636220c7cbdd151213d45fd40ffa9ae03c49c48459089e11ac01288851bae218203dc2411d3a01d421a8e2680eb01d46d682410a3901d61208e9d046610a40c78e751d5601ec03a800080f7180c07f823304823a742138ea900f63a6c0c78e75004e168c3438b1105823a3a119cea101361b6c38f82411d3a0ff41198e9e831f090474e818f0b4e3aac2148ea10d9611241fe8e9e831f090474e818f1d4210a42668eaa8483090427d8dac84830904755810519ce533c2938e748483090471382d106a909062908dad01fe0f4c1208e750a823a3c1628eab299e149a2a0d02d05c2149e14e8e848a4313ec28ec4091d3913ee153835599ce39d2198d237066101d61538dad053a3a1402880751d560d54753840509f63a7203ac05105a2389c01380fd00ea1c4c3b4875d0a3a0b14747451da58a0b849ff4355854e36b414e8e8500a20d5474e8c33223a1ec438e8075020a3a8a1aac2a71b5a0a74742805107fa4b0c7518e9f1d4a041430188e706aa1ef4747871d058649bc71344fb92423a8a030c1370a76018227cc4f128c113b62588a6a89a727bc4e789fb1406280220cd0ff077208a420c44cd81fe169c14290af0eb2001c39044ad815a18fa253d0590d12416a24cc15d283511fe0118b5088fb13ac51044798c063ef223bc4ab096e3f42238c48d1c1243d2236c6f716f5110e022863d015a054221cc0470c32300c2ad863c800b16ac304939f0a1620cc41c87d90eb6001423e44319056090a20cc2c105d1105e252888a8827318c7278fcf1f9a01ec7ce441185ba0b641c5820526610d8e1b18398880f0a7c92143ff8eae16443844235908208d21fdc05b1a2225846828a0312bd0fd613186a287df04b4452436b86d627321f4c41d174d0f9e2718ca08387070c33783d8803f2c2460684ed09ee2f12005c00b003d0f7600585208437002c10d43d9801645921d9c00b24610e3e0058bf08597002c94042bd80164ab20c2c00b030908d600587468447002c111420f80161c3a0fbc00b0e9507be00586c08373002c42e41a380162162074c00b104102ee34f86990469029606c8442814716bc666407d8b8224dc44483b31dc901863789415179501560058161073e204c40787ed0e1e06e4465404b83260674107400d85c2105a005c00b0bde100402a400b80160a94025864a8017002c09883ef09c606cc00684af00c2310c0c08a6a80c3002c00684af006e158c2af82ca80970fbc388800b001a12bc0bf83e8801b0f642f98735001603a42b1855f086a1c3425583ff0e2205fc27d87f5086e10ac3d9863708da18ba005c745001603a400681f70096007483b80e8809703a40fb814d01d2089402a803f23c6066c131819d08d6028c025802502461cd42158060809703a4059804b0e6a10dc38886370c9622dc34a400d8016015427180e90176478c235807d014a07bc006887c814b002c05187350a4e1c32051c4f901d101f6074807d014602a405286a30a32420497482bd086a068c69c838f1a110af62b085630abe148c2bf8c1481770154074803f09c602eca518735086a10ac2bf935717c623c44d640bb80aa03a401f81ef04064ac439a80e900fa10ac15e80618a464d5a02ac3d90be5002e005874501d2048c030805503ee41da030c0e923c611ac091803f07b2028c01280610be501560748055045e083a02ac0e900fa185c8a991e308d600fc1168519192221ba005c74509c60f9c02a817707ba32dc3d387d900160f6407485610ac618042f98479095a4d1408a86bf16ea515c573935680170f9c1ee8cb70f4e1f643d9807d00aa05dc074803f0aca15842b1846b0c0211e423b84ad001604542c886070d7e02ec8a484190b424c242e6862e87bb01540bb80e9092a0f721f7c3d9080617ca02ac3e70072015430043e98ac6157c9718cb680ab158c2af849500aa13ea1f3c0e90dfe192a02ac5610ac61fd43fc87d90f5a015423b43dd894e4d146bf43d987ce0f641ee80e90e6a17bc31b85a507f60fd4317842f0e1a129c1ea87a70e020fbc15086f487cf0f641ee80e90aca15842b1843908621cd42f7870d0c5e129c1f485890b0e104485283e687d315942b0856326221c141f4800708250fee1ee87350e2216949d0847087eb15942b185a508da4c443d983e90f4e4f921ecc40b07ba1cd4388802d08e21edc38087c30f4e03a42b2856107b216242d284110c4a18da1eec40901d21c44238843708561edc31b83dd0c5d0e3e85084ac80e74c2430c8c0300e60e3c31f40e980fa03a493286be81d318e4203863707f601f407485a508fe045408d86011b0a0fd223fc639080e18dc03e80e9006615842b1863b0c0e185c300847f0f6a1eb488e440780fa4aec1fdc0e900fa15842b183fb0c6e101c24c84cd0d4a0b3c5c4864b0c0232dc3d387d908ee181c31e4499880e0fec31b870d01d218e401985610abe078c2a1880b10121ca43d69333196e19ac162864a880f) (q (ReplayFast.packedGroup 6 0x11402381e50bba011c0af8021007e011420885c5067600447fc83a30fae2974072825709f227020afc03d007e0434007803d008a0aac14b803f002e07ac16c82b302be4f845508261028e2faca52890d13ea039c4fd415f807a011400782ab052e00fc00b82d905c621fc00982b3062a20ac0f586d1008e00540af8bcd190208fc31084450d4e152c30d8167128e1004577416785922c6c1788d07158d057e01e8045001e0aac14b803f002e0b64171887f1056011c0af84150dfa3b2449f803f002e011c222415f807a011400b803f0da207ac00782ab052e0b6415982e310fe004c18a82ad0512011c222805b040a44cc1cc843d0f160fec9ef846912c105062e18ec8825752ac1eb403996a22d645088aa6806304ac01c80311ca904ae6438f168253064c0ce822c824f535c235845a80e710e403940f381e6383a08bc181216904460918617088504260d28105895a0532079c7b10e3a1b32073c9cf140227bc3698220817718fc369800081272e0c492851080c7018c6f6809308123e9a049c3d313ce018c1538dec80c702ec031809305a23f3a049c0931f4e169405d829d1e864f5c0828fbc8177279c049c0631f7a04141fe8fb100a6024c78390af0b4e02ea049c06301760ff47d8829d1e8616c402980631f7a04143018cbb05863d92031c39b00c63c1c7278fcf099a3ef2031c06307363f3a031c06b18c6018c7d394cf053a3d0a031c0e700d6318c2e88e4f02123d941608f9d08f2104c0318fbd13363eda031c05300d6318c2e88e4f004e346c7d380f30b4a215c42185d90126025c04a81770f4e1ec42c785b300c61c0439483eb07da02fc223815d131e057c0ee83b28213393c2dd8099053a0d947a140f39c9e0b4c7d340e787fa3ec205dc4371f9d018e047910e809b01d414e82a1009a018c05d851d1b7a3bf407384011dfe28ac02981051485039e14e804d0176018c77e82a11b7a01d478387a5145502ee14e82a1009a018c05d40d38b4e3eaa05dd1e323de3e8c06991ef020a28d430180171f55018e03192c300c60ff400c829724d60a8400984050366013400e827710b6478c05d879b0c7d02ee430818e80c70134150829d00c602ec51580e7020a034e0698dbc81cf207c6f18efd1f3e16343f540d3a3de378a05dc29d05420134031840113d606cc03a8a6b02fe2122031c2a1053a018c08681ea80c70a7415083fd080a06cc026806303e629ac21a80750ad605fc6f983551bde182c19984371be1018e0d9812914d607cc02d84ef16d101360318019053a0a8414b80d301ce01d405d8b99009a06cc281840102cd02ee2158405086e10d424384b11fa5013600c8063052e02ec0698075173224ec095804d03fa240c93a8527149e10bc2348467077e11745b0404d927601d4026822d01e6293c4f983bf0aae149a069c0bb0a89018e05d82a1053a07ac31d8019052e02ec02682a113ae089411881c522ce018a02fc27d060a017a05dc2a1296d0136150946d009a08bc11383e305420a740698111053e08dc05d80d903d502ee03a80bb0a4d018e2a0852700e90136069829f022201d40318237044e09dc0b582a10522067c02681a914ae016c09b83bf076e24cc7648ab706ee474c55840e780ea14ac23b8405127502ee2a081ea809b0a7406982a101760a7c088807500c608dc113822f04ee0f8c18e817302d60cac02d819f0486295c0d483bf076e2184073804d058e07aa073c2370ad610045928f02809b00d413f87510eb2044c397804d1be64d546ec404d806a09b40aa817b009a085c7be85ab08023de43f58f7a809b044c08b935504e60c240a08d231ece197c2c981bd009a08d205dc0bb08120a7c0698237044e09dc14e81090812089c2028437086a010c471857f07fa21bc43081f281770a7c0888063044e08bc13b80bb02e605b414e82a107c6039c0f580cb147e21ba05dc29f0222034c0318237044e08bc05d829d05420f8c0ba887f024e0b941f2832f06362f84283432fa3c607ac2a08f5085cb0a7c113806301761b1c87f822f07c60b940698175024e0a8414e8111065e138c283946d0b06005c0f5842f08960b5c3538b91109204144238be50db2339c3ef432f853e089c03180bb0d8e43fc0698175024e044418d811da3c63d4205dc0bb0522090a062c9bb077e134205dc32f02d6018c13b829d06e60474062801705ae02ec31f437382d6018c14f822704ee047416380c5076e20ea08ec2a1023907ce6f68f071f62242c7de411d853e08dc1138109821207aa088c2a1053a0474069829f046e089c088933b03d5059e03a91e302ee2b2c202848d24d627cc0f98fc281a70e9c14f829d045e089c15081670d3608dc43f861902c6018c13b83730d8e0b942fc90ff0cf6185c8f181eb002e034c16b839921ce44cc8b48f51036601d44f98305080a3e8a1b9c29f053a08bc11382a102ce1a6c0b191e306e6035c0f543a7853e0a7411782270542059c34d91e3046e150c0d984010a8a1504565840524d60e9c7a8454585420a740f5454385420a748f1829f03d6065414f8227054209dc065897681cf031407341eb802e07aa2a0d0ff076e1b1c3b9452792064dac17c92748a43106c57a451d806e00d49d744fba2820d4403a422ba85608aa227c0ad171d10a63c1805a877b4dec8aa43559bb206046ee433390be) (ReplayFast.packedGroup 6 0x13431d863f156a084c30b92f507ce21841a884dd044e448a068c42b207102be15280af072618fa057d26506a20a7c05780cb01a2035c23581f5197102be14f82a906a249942569133029a21dca5c804d0c7e07241478a3f094a108c3288cb880bf28fc3d7836f05ad013631f91e308d621dc961840508160134200926b2712017c057829d054a0a1c082859703f6186461a80ad17d6053427d85072282240c5f085550d660b340c941058c3218542cb88730a26009408286ff023e11148998aec820b459c4eb40afa3c611ac200804d00be184c30c926b081602bc31f80ad245e053488a91f128cd03569f093df08d206d2057d1e308d61004026805f0c3249ac20592c3080a28fc097824308bd017e1f485a0809b18ec085810901b203540a680d7019602bc05392c3080a478c23586190c26057c2ba914100be24bc0268d1480bf05342b38be700be28ac08289f28217042406c80d5029a035c06580a708164b0c202840110ee478c235829d0c76165c30a8619021624bc2b38be70876109452285248217165c30a8619125e159c5f388ed0875035608480cb081610048f1846b0c76035414e82a5050e02cc43981b122ce275c6344109814e101443b844522660b6a06ac05b23c602bc282863f015a27cc31d8619014e102c961840508d603545c8922f053e28fc45140d58a06141427186270676050410a8c8104ae31ea057c0a710ee18fc1c98beb054a0b5a053c63f014e02bc34e86bc814f02bc295840b25861014200887723c611ac313810b087e029c169913301b2035c15982b705860aac0fd85a1021249943098cb90c7e15542838177225e27cc06a805b1ea20854370848485a702bc2e4863f045f1a742e5410b815e320c98540af88164b0c202840110ee478c2358941088a10ec2cb86150c32029c1638aeb084a149406b822f04625164057405f80be01d2082cbe10d7900ce6f488771be204141fe84011bc60b4c0318d9f006639f43d8872923c61acc085860320e616f42b78dd3088e25242b984951bd5042e6cf85a51bd21acc30189a4820b0bc46f1840500c637a40858def0ae237949328dd905e601d410b8deb092613140bb810485e70bc46f18405021637bc03184ab10ee37c48568de882170bc46f18de510ee37c46f48427086a379c6cf84490216335c6e687c90eb610d46cf829d234236f2178c8771be237a41e982d31b3e39f43d588250c7e180c67a42d587fa1b5a169cde305a60b548f78dbc85ab21dc6f882cd0dfe378461982d51bde1a3461b82e58c0637a216ac42f1bce21ac6f442d39bc60b5403a84a305a50b5637f884885a74b0c6f540d38b5a034a164d0e105050ae617b8af6852f053493a807484d33ffc8b78f48842f227c00b83c2827b0ae497940bb8d0602ea09dc5fd28b9022613490fe8107005c539407b8106022403d408f84c6140494d40778eb6328c01b873102760454004813d094612bc25c8297115e1c7409883d300ee023c164829d054a0b4c10b847117290b4e96192651bb50b261e98dcb1b8a36ec61e848f0bc248da047c0910816100c04782a7150a3c9c7998f2f1e6e4e24460855518790a5e25a813c8527005c6a040c1802e030213fc3e124d509d628093b30d8a45e211ec275047909f62f586f124b509d61b582f284e719c437c90f884db49ac4d441c7802e071a135c017183109163118ae909ca2b8211ac1bd0cd20f62116cb87168a2acc4fe8b8f12264832110c9bf13f5086e8ce82b5082d07f61278cae8283050431d41f9802e05420f9c341048907c627f904683d74904465811b08c506d64b0805a834b14ec29f8b8a832b44d461d83f48323193435b81c482bf0a7c1d44147832218320a2c01d0d2d036e72886631be503265aa837b1689005e00b8059869e3b2200bc091032a05140a3825923c611ac52d80db226a01640da80c902be081400b829d0845005e0ca809104b244d40a2814700b2478c00b88e282bf05140a3825903d5036e0a2814701b60a940af804b075d06568f18195080207c452b81a51d9107c68f1846b010212420f5c4230fa60a7416a41e5805a0f6a0e2c4e90931003e0078292833f193c2cf419d803a0c320c9c2750d59063e2a8833682f714cc10d417584ea1d32033c3cd00cd057e0ce81f08283165c30c899481eb16ac2d3905c81cb018c2578074807f3d241358ff680433204234801583f22d52009c24904a6273a008c01100260d340a68011008e011401f87af00424322008c013008a00f4023803f002a00441558291048603941cd82d90bba0b7416c83691ff225b41d186fc81cb004c01e804505560a44023803f01ca0e6c20840e580261f440a64013808a00f401f80150026004400780e501ea050415583bf22820a5c18981ea8283039407a8351220e053207ac0e5028e011401e803f001e03d4155829704c647d48f180170a0a160458140f5807e01140d2819301ca098c0a3803d002a0044007858123c6005c16c86d104c647d431f8b0306c623a41cc85a106ce08b407a917b06c210f42bf85490a6d03960af8045008e00fc14f80210f5e07940729243056605041a78147128e0e620b6cc0b05f22eda0b5cbc105f2306a0b3c25702ce2be42788c0105f22ed20b3c16709ca2eea0b3cbc505f2307a0a0c03f008e057c022835102820532072c15f007e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c00191e30806100470382ab2012260c0c181a88063000c0b38fa30552381c0058f1710ee010c0db86df0eb21c6c14f8f4900a22274761932d01fa395406c860f0471002e00582a51f45002e14e8f490006100c70391e314ae002c16682c11caa22847b6400b867635541dc83b700961442001c03b0016000c1548fa2800700c419d800b00063fdc1508f490b62015c01f83b9076e012c049403f854e3c5c0b582a11e920cec1df8ec917d6478c1c2803f1d860044993814924ba144201fc26f006a08b421082f705c2134a018c09100173fdc703805300160a947d1803f0eca1c6c018403f80160a947d1803b053a3d247038ff7007e027418e8f6d05823554049403b8006296a005c877201a3fdc70380531e2e169c00580fd215d002e43b900d1e2e169c703802b05061d5441287590e361d443ae87691fee014c8f18e5500760b1c7b6809d1e920a7c7d18cab20120134807808100161b4c6464081a01e40341638f6d0b76169c703802b05061d5441287510ed2175c87582f7001500ee43b900d1e2e169c703802b05061d5441287570f2e1d443ae8ff700a6000c8f18fd705ae1cb401d8fa3053e010c7a4900f0b620a343448081057e0d4c1c083ab14ad02062d385b30bae0bdc996403b8b4e00ac1418755104a1d5c3cb87590e36000c7fb8cab075a4024026900f0d120e041a992e10b66428a001c003054a3e8c001926b05be3fdc8f1846b050e0a741538f490846086c70380511ad61d943b0871b0eda1ddc01d82c3192a0ba443c82eb04d208c42e3403ba3c6395488880fd02de01c2018d1e324da3b0c05992ed1ca9000e78b82df1fee05ac0018fa3053e0aa47a48e0700a22fba001cf1702d6000c040817700623fdc19d803b0e4a381a04fc2df056a02a404f403b9e2e05ac16f91e308d600ec1508f49084616c402b8873084202ac01a819b1d85027e7b687791ffd002e1638f6d0ef23ffc1638f6d085e0f4480540039e2e0b7c43b900d0b4e000c7d182a91fee381c0c986de80073c5c43b900d0b4e00c493582df1fee000c7eb82d7075a0a043a887570eaa1d7441687970eee35ac17d8f490542381c206805325de119407c8103014e3b0c0bc900f0022069a001c33b1e2e21dc80685a700620b7c7fb82c71eda46742dd800b1c0e0a847a485b100ae0d940018420801721dc80682c71eda16ec1bb833b1e2e169c05a8ff7078a34c401580530dbe4bbc23290af07ee1d44761824d02f203e404f8201001607dc528859910360efc17e940d1561069e7618f17201a02d46988fd7075a1a241c1838101b206f4a51820f200e1cf49cf81e680633c5c72a803110ee403416f8ff72342064e3a8875d1ad60a7c7a440319e2e3e8c0188e551fee0b7c8f1816b05061d443ac87550eba1c6c3bb8d6b1e920a841488e0700a603f4188816f867a0bea0b5c5a702d505b694990af0306014c80484011fed05ae43b900c82cf100480440ab85be478c2358f171e923e8c15584031fee35ac3b1875d0efe1d449528ec3002202ac44a8f83063e401a0afc4b90439050e0b29259223d05065a291d9170104be1ba820682170acc340402184c6048c8f18aa1121200848128f8b209a1dec7a940ab824209ec0558c9480fb35548958c4d2296042c6aa814d00fa44ac1dc83b724e61b143618225044e0cd41fe82e7060231fc2ae410b9aaa018c5c1912b27be4f845f5805b12c2257c23486d320ad01f614a807c820b3b2494c814c80fb3b24895807d17062fac2ae83b9076e1b1c11480d7211627ca06bd2f3027a403c2588ec2815f27cc03fc40124d501a61e782ea80bf00b42d28d2a80971b14a634043809618fc02f80690c7e010c15486d5053e013403f92c328ee02b488a8243248651e203fc0690486010c02680690552475c14f85950c2e478c23585f70c8a490c36382a522f627cc58c40698c7e08bc025c04323c611ac026807f25862ad43228069002e44540d0840d28f221dc222843b08aa012a034c043009a01fc31f846d2586478c2358ab50c8a18ec30a834f002e445414f82a502ee21dc19d83fd008e072421588e504da27cc03488c71ea641543a98f2680d324340348167188205aa034c90d00d2059c0b5816d09ce308a03fc29f10ee013403f80af0c7e035c17482ef0a520b1c0e440d780860d3c52d40af8086478c2358877009a111421d80a9015e089411381a7081a18fc31d8ab50ce2185c4eb8525084a114c06b841e815f21dc222843b0152010c8f1846b009a0aa406b88b480ff010c0268229046e32ca034c24511a1017e02684350391010e152805f015e21dc02682a905ae0ebc021807f055202bc43b82d7075e010c026840d016a017c89283cd053e01a492192210b42185c30c861302860d42034c04d015e041402f829f00d214ac89284ad0676189c11e87d7074a197c42287430e7227045788219019901a689283cd0afe15f411386f71101010e154805f009a0ff402184350afe15f414f822704521b0c37b867900d24bac1b7407fa66a0f049448267081a51b43628c3d00fe200202fc2a5015e21dc1d7872d053e017c0218435079a21dc31d86150c32184c31f8cb9224e0d4202fd1e305520134206829f054a041405784ad10ee18ec55a814d0c2e18540b789f307e6490c02f410987fa37da080c597083a0402082c0af079a) (ReplayFast.packedGroup 6 0xb62138de68057365421f4029808a04840fc91fe804f4b6425084b91dad0026004802a80172ad40ba4009854a0a740138e2d1c7e00a4734800b0012013473184af006e014444e871d0f620f6c2d288771ccd00a671f800b0012392c0138e2d01e6398c4b484011cbd009e725800907a60a9c6d280291cc601347348027112e100472f829d1c7e0e842388e40804f0a7400482a71b4a00b40138e3f00a231cc72582a7001200a4731804d1cd216a40f28da480530a9c6d28009005239a414e81111c7e398443b86cd092a017c7334029854e369400480f3053a38fa013c02b004e398c01482a50055009e01582a500560a9c0bb802b00e201cc183810d009a009a039c02b02ee00241e98445059e102c086804d010d01c6716802b054a392c0be800a804f01147258e53075a009c00483d32562225c5a64027808a452c9398026805738dc67380088053392c0c1800b854e3692004ce5500e6398c0048e2d001605fc038400b805238dc0398e63001238b40058e6909623954204861f1b4900a672a84091b4a0024716800b1cd201cc73182a5036605fc276400b9caa002c2048da5001238b401480731cc6010c72581b323ba1f1c65587130e021d7414e8e3f21de35ac26182df0189002e72a80091c5a00a40398e631c6e010c72592a50eb21c6c2048da519561f1a004c00b10ee0b7472a8009005639040888e6100860a743e38e4b0ef638fa004c0091caa002c43b8e671ca601cc7318e690b46024c7258655081236940c180810c6220e43c792da8103182404040938012395443b8e670b4601cc73182a51c6e0a043ab882d0ed6020610b8e6080e7101472a4029805201c62048da480cf19a410340658bd243f202bc0170779014e6f284491bcd013e14382910435012e316927080932d44a288b3a808f0e640a5805c807f053403a803b86da2db2018ce7d1086367a015c04700e5009e6018105222a052c22b8066804315a408689fc80130024341800b10ee008431f801d01fe3fb2010cfeb00760072004c00b000600ac2198009004200ec1fe8fdf0d1240aa010c3fd205100262198683008e002482a8409086a109c70b903b004218fc82e40219cce009c0298feb00420a947e081831956195438c87170f1a1c8c1a3837f191d00867338f2b0b5600843554009886600c401d8409001100ee341863e80631a0c21a8427007600c47f086890c7e40f201dc6831ca61a2431f8e688063109c21a84330d060b7431f82a50136009c03583e1007600fc0188caa807f3f9c344905680773e6c34480da80631c5c39186da8043119401083c680571014001402182ee0454865401d91ba129a005c00300160074202829d1e4e102470a802b004218fc96580310d0641542188ced01a1008620284091c2a0ff4812805320ae4a5c69081772682369a00ec021003a138c10b83fd0c5100c631f869f0b9500760108017008e054408f801d09c609dc018812904be136c48440318042138c204829f187500861fe8277008e138c0a7814d0042138c0a28860804308149be400b8016000a00fc49716dd002e005801f080a008491291e308d6005c10b80470812300c1fe8c3b226a50448be8199149600c411f8909002a2a8482982f904e100c67a080631f763efc7bd88ad1f5d008600b8217080a011c2048c0302a20ff48998c3b282245f411d819900423d040318fbb1f863dec4d08fae803f002c018803b060e011c10b840523ba11ac20482ab0582007c16a83fd1426216c4c88ec927a1007e8ee8405018a01a433c801e8063002c018803b88122602018c4051cc6102410b8405209a0f247a9800b008e0aac70a82cf0582014482a8f7105c202dc145811b063a1eec7c5400b842e101419d8877054a010c00588c71e4e3d4c82b9055209a00ac0188307028e1bcc829403186761014463804310ee0a9479380f50dbe1d6438d87510eba0144015840902ee01c41fe8da7204a0b1c04e8f708017010c8f18047054a21dc10b840507fa002c00b8629069e343465f82c71606177c484400b842e0ff402191e308d6011c2028065060e292c00580310b0a1364268403188d626ec4c88145076a4a1c0a4400b90ee32fc93582c7111d002670b89d51bf5001e008827a80070024001800b0806381c0038fa310ee010c0db82a51e2e1b7c3ac871b053e12942118f4923c611ac20085a111ea402401d817f00223b0a004c00b05be001c7d1829f1e9221dc02181b7054a3c5c00184031c0e00ac02884210b1e1b7c3aa8825201e403428790af01fa395416390a31fad001e001800b0806381c16f91e308d634c419d8031053a3c5c0b5802b0dbe1d443ab81130f1a001c5c682b710ee10040b685a1201a402407e810301f2181c0c183f71caa002402782c71fae0eb41a2834705fa192432a86570bfe403c30c8f8306160d641ab83d8800f000c00584031c0e0cec018829d1e2e05ac36f87590e5e1d443b4802b232210040b6900901fa0fdc72a80070012027c01f803b00223b0c6188117200e185c06b403f8006002c2018e07053a3c5c0b586df0ea21da416f91e308d621fc2d082e30b660abc7b640318006002c20191e308d60aac9218423094a0a1c2d08049006200ee200819e806321dc00584a50846000c685850f0d8e0b0c16089470832137c0a58fd68017478c52b80310676)) (q (ReplayFast.packedGroup 6 0x3de5aa855916b21b942a681cb00f617ac04e8523081e05943e781ef01db191c02d40e981822d4402b8a6709d202745aa807b0bd6119c5a986f104fa0f2c207880f0aa61f2c5ac936301d211cc2638917057a2cea074c07b16aa02745a98a6708ce48b402d40c180b611d402b8a6716aa01ec2f5809d08ce48b40bd8b53010715645ac407b96aa02745a5807b08d22d4c1b09365169e2d4402d86eb0c8e020c819855914ce2d645a68a7b0cce14cc0bd86d3072a3f2a041cb4d154e2d2c03d8b55013a11a45a98361169e016c32386eb26ca2d44273853508ea020c8bd8505251a2f845ac80390cce1b4c1ca87990d1e363c2fe80e881072d2c03d8b55013a11a45a98361169e4d945a884750a6a016c27381bf048e191c533936902ba071410687f30d761cec0fb80fb030d01ee03d8b4b0182020c8a040e3928a296a060c33b01822d3c1f8850302d2504407191ba8183016c52d809d00ae0cec5aa813f16a611f427588130fda0494596827f0be101ee02d8b4b01820d845a78a5b024a490c9358b2d05120f8419487870fe201ec2f840c19696016c5a980c114b6490c5a6828900ae2a9c5a9875f10261e141488b2d065244a45a740c19696016c5339177165a020e0928a5a80f70d845a784e71699015e819805700f602440a8407b80ae2d4c07b80ed038e01ec295855b16b21b9c9038811106a03040418b4c818314ac1bb86930cce15445a8408380f6156c3698b5880f7005c060820b00f6020a02bcb5301ee03b4271850300b62d3c5a686ed0c8e15ec409884100ae0cec9b78147815a2d6202bcb5300b61bb427180ed01ee15ec40987ed01b22d342818b4f09c6024400b82592126015c596855108fd03de04e846916a901260d0809d016a2d5452d80f724d62d2c0d18b4d167606f41ce85eb013a02d45a980ed10ee14ec88f8143101e103c02d84f1041e0554024854f088101265a9809d0a76447c40787fb16761bc42348b51028e0124a4b84730c8213820d1c38d0cee07320d0c09d16a62d54378846901da0f8407b81a303422d2a0d1ca5b16a602745aa846907e239948e08147023906862f593830a762d320cfcb6d16662dfc0118b7683270bdc038412b845204aa03dc19300f5066e672809280cf0df4033416f90ee05ba0bcc8770859010e2f2850c8067140c0bc4019808600ca007c019001d066643b89e0832f05dc115410f86fa043a0c9c1a1032d001624e8004830321dc237417b8dc605ea0b6c59702d9058e2d391a107fe47120a8c82f04d504fe04891931596058c0088150827b4dac05d40a38146326208cc14d1db503765c7890f12262acc06e8b44822b0454021804d08120a9c08c80031722339c5698e7b027e3bd208cd265022b100c2048003022a102c09e8877036e0a8c61083db0f4e1c048f78f1f02320a8426190ef1ddd04662048003022a102c09e8877036e0a8c61083db0f5a20b43d387011cf63c9c78f82a11dde239c8778f25091a3cb44ce8ef5106e18ca08ac40b0812000c09e91ef0812000c09e8193054e30847968e7b1e4e060426a8655022a04648ab84fd1e4a181c5ce4193854e1024585418f8192113ca574183a84629c20bfc3fd181d05e6130834f012219ca027c74f014d00f601e804e815f478c0574101807a040206ad1e301a905d68f1822082df00f41394013a3c6004a095d1e3025505b601e83e881cf478c073416ba3c6149a0b3d1e308ad053e01e81d0829700f40c74149807a07ea0a3d1e30d6903b68f180ec828b478c2884129a3c63472090d1e312e9047e8f181a8823700f42454117807a22a2089c03d112504468f18954821b478c5034109a3c627ca082c03d0f01040e8f1861c81ff478c48140f5a3c60992071c03d01c503ce01e889481b700f433e40d7807a074a068d1e315bd031601e8884816f00f443940b3a3c621d2055d1e310e102a68f189f4814f478c4f7409fa3c6280204ed1e313e1025e8f189ec812b478c4fb4093a3c627ea043d1e31379009601e8024810300f42d04073a3c627f2038d1e3139d017e8f189f8807b478c235402b85921bba010c123007a0a4c958400d80be36fc1528021001a017c6df8de1053a00ac8be83bb085100ae00a929927bd003600680219bf6180c038400d80be36fc00686ff0041003643b8dfb079a380c0398df518ea003430c86030bb216cc2d0400d80e637d463a800d00ba381425c8081085e01cc6fa8c751c0a017425c8e031bf64304040840f0f621ca4006852b188e36842b48603017202fc62f8097012a076c2db808703ee200c41885e3005637f2043ce031c0a01746fd80731bea43043d58825001a31d425c87a70102180c2ed868518be16dc2da8da10ad202e404b840f0fb214ac623802b1bfa11ec35c84c90a361ff40d140819c0637ec6fa886b1bf101ce0068e0300ba37ec21a8da1046615a42138df921661124084400d9c06017c6df8dfb1c0201cc6fa80810c0637f4043842b1bf2142c14e8dcf058600346ea40819c0637ec3018080810f0784108810d0ad22762040ce011c064b0c70286af0d0e2e3a039ce031bf6380402e805f1b7e0f4c63a84b5088a180c62e82c31ba9017e4da805f00e321dc701405f880a37fc6fd805f1c0215c444688d51bf210ac6d0405f886a109c6d08bad1bf10146316864709ce32ba01bc47303fd) (ReplayFast.packedGroup 6 0xe37f8a5b054a0ee41db807d0d8a089c2028003149e009c0a28c8b0669011637f82d1059a0b0c06c8029067200d452d82a517d500d601682eb02d60a64148914100e900c60188339006a00b4175816b06860a6403a4035806a2dba018cb6f006200b401acaf705ee02a2018c16b019e0172016c44d0532221a014c2a5005100ae3698102805302441668d550dfe1b2452d82c302a5009606c82cd00564494161802504862e340844025859a00ac89282c300820b440168109006205fc012802880631574217908b022e036c03c8057010100b60b7802b805a296c1618b8d00560422016c0290586010437f80d914b62e340658103021202ec0b58091016e06ba015c2cd0d4100a6166811d16de449407a40258586010416686ff10ee15dc0518c8b0052009442580cb018e0354152893a804b0b3435782c30dfe0092014c0a310ee1abc6aa80259eb221ea00fcb01013e0bdc5c7401981ca0036002800d0032007c012809110ee3eac06c80030c060a5a012c09110ee3eac012802b009a4f3c031402590ee3eac01280290057180c00140299c8e3bf406982850eaa209416c82dd1f56434c7d08b3714b5007e0068019000a000c0148877009a3eac8238603003d00a61df8a5b004b3bf42c682a11e7e0b7c2018f9f1ad61d743a88280803f024414b4019854e0012006c409000b37a4006800500320b046de4019804a378c43b801f003237cc5fa8def1be200a46cf840500c612a40b14029801a0b1c002400d803e37bc0128de310ee37c46e9800d1b7a169c0148d9f005601d42158de7003237cc10b8bf506b637aa015c019001a36f401a88771be2169c6e9801f1be62fd40154029801a36f443b8df11ba616ec00f80191be62fd48e2400d90ee37c46e9800d00ea1bfc6cf86b30c060bfc14e8dcc801b007c6f780251bc600a46f3800d10521c9c016842b1b3d00b60ef802f25a50036006807a8053001400f8877081e0b34220400d90ee37c400f88531bdd001600f8def10ee37c4006868d005a379c00c8df30b460014018802900ea374c25b88c311720d6c6ec8509025a37aa002c0191be600946f188771be200b46f3801f1bde00346de827900ea001410b8dea805300640188075058600a2018c02d003e21dc37f8440805b00340128de30856007c6f78d9f03c600946f188771be21a34202801900c637cc25485710a8e202c39486b3017d00a66f988771be2007c6f78d9f0d6606b200fc019004a378c21a801f1b7a367c0128de310ee37c45d6802c803f00946f180291be621dc6f886ff084e011400687c11bd600c40318603003d01166f38d9f004a378c43b8df10b461a2466083fd00a500a60148075004a378c43b8df11be6168c6cf802f084e379c3598603141500c601284051bc500a601284351bc5009601288771be10096014881d07a60092014c0990dfe2072012c029058200341e98849053a026402285a507a6174401887ab104a00a400c8df3214616e46f380b1011e22ac25981231bde009458f81711291023e1e980291b3e00640478df281330f4c03d80990172003404e82c1005102e603a8de302be367c04ec0991bc601d400c8df3097243043d687ab105a209416687f70019026603a8dbd1bc600649f48df2811f44ec3d58825011e0b04006408f85ca4342014c02900f700646f940299b3e374c6f1932f1bde023c03a807b0052212203dcdd31bc6367c04c85bb00f644ea047cd9f1ba602642dd8de30972430403dcc6101721e9c3b482f7272900a631388ab00521f046ec82b10019015e2fa85ce80931b8c32381c50fd23152003c36103aa02441319033011e146409580eb01de001c085403980b6002603d809d16aa038c1f093630f9a1ff40248b5300122d3402b80c109ea139c5338b4f01d200e48bd84730d8a51da074cb4d00922d4c00484f50e06299a071c04916a600245a6805b09ea139c5338275169d012600486211699002602b8aa7169a038c5a9853b16aa01ec2f5809d08ce091c30280e916b201ec04e8b5500ae2a9c5a680e316a614ec0a1840f08ce1bc407088770b7203b400180490012101482940ed87a610fc05a93b50b3903a60718b5301d203b45a68057154e2d3c14d8b510a7602745aa807b08ce091c3788579101e1e440a1840f060612349458917167503b602b8aa7169a038c5a9853b013a2d5403d8467048e1bc42bc80e9169e0a6c5a88811106a016c0338b3b0216296a074c0e9013a2d5403d84670d062d3428186d30c7e415a074c05726d62d340a680ba81c72d3402b807b013a2d54233805b01822d6431f86d320ae14140a6813c81832d545a6807b10ee027423386f722f64bd43cd85550182000c21d8a6709fe126c20787ef169d030602b809d16aa01ec2338555251a4dac08c4009886a002202bcb4d01822d3c04e805714ce2d5403d846701d22d4c37884f3079609f4407840f0f964d8c1f080e30aa62d6402d8461165a331452d848109064e1c18c8ca681c703a45a9807b00ae299c04e8b550de2119c1e5880f0f964d8c1f080c1169e016c076855b16b2118459680e3198a296c0c09121194d03b6256814716a62d44296807b013a2d5423386d320b503a606081f1169d0306074855916b203045a884c307f22cec334839d16aa1b9402b8a6709d2057403d85eb01ee11cc0768241099d))) (q (q (ReplayFast.packedGroup 6 0x34192832304460d7a006c669073a06e400d879506424a2a002c005001a2d842038174801b00140cd834f14de0d24599815b073e016c3248b870dd6024c12685eb01c200ec5a1800d156211440e18b7e8077066c018d18502e9003604980e1000a066c1a78a6f06922ccc0ad839f00b609340de820f0e6603345b64005800a066c764803e800b066c7648ab1170e016c3758093048e00340028b6d133e4a645c581a5070a1b4c5a180fd021d006e1238234801f0be401c400980b6003c01880950036006404f86eb0076138c28280a90c7e021c369804900be152443b884b00120344127878925ee180c24f906e8077003c01880950036006404f90470b0a01c40868009049200ec3cf8051010e0cec4598d3d032900ee00d85850012003c8238071049200640868031012a191c0e0808701a213bc2c54031803613fc007801b0032027c05486eb208e1614038810d001214fc3cf8087244a45e42a486c500be44f40df84730c0616fa00dc00f01261bac05484f10076017c296803107a60f7c021809f0da6006c04a864708ea12ec3f38845189d006e08483f102024e240898149294e11cc02084bb0fc6006a021c3d30152024c29684f1021221dc05681290ebe06fc1258813101e20443f287fb0e7e010c20780472692079c1bb813101fe2bd43588095067211d431384ba808f103c3af88130fca14b4278809b009a077402384bd0d8e11d422c83f1012901363af88110e7e203c3fd824b037e14b4223918303d2021c09c8af5017a025438f84750f6619b2023c24b06ee07742978627098100c6007804700620134023800f0152024c01d805f0a5a13c408486d30176005c02080490036118404a8813012e0fc43f284bf19890136026840f008e075c007803b00be024c05484f110ee02cc05586eb00a602b431f809f0cce1b4c02b85fd0baa174c02e8d471cba0b2c32180be80bb04c436e84a3223a14543d887fb00ee203c00d40578cce14b4810818d094621543cc851480a70364023404d808e21dc06c843e808f003c05480930076017c296810910ee1bac094875f037e092c40788110ff61cfc021840f08ba10fc05a81e701fe2bd404a847510c60f844d44043837e024c296810910ca145c04a847307e25044662804101aa51a404b403b801e024c05484f1021221dc375841b007610fc21d85510a9e04a404f80e70ebe245c4098317108202ec07f8af500a6025201dc109083603c404984f107a60f7c06b814b020a046c3c981290a5611cc04f875f0da6204c3f284ba801f1bac23480470212003c20d80f116da010c1e983df01ae052c082811b0f2614ac2398217171602ec369803b15ea1ac45bb8909018a12ec03c87e1024e1fa4196404390ee04245b6841b087e10ec05a852b0aa2153c0948b8b048e1b4c0878b43122e0c5c05d803b15ea269c24682c70d01003e0238109001e44a42348174801f0be401c8469008e2ddc5bf88770dd624245b684750086189c3698b8b0df202b42868129001e14d43b385e70bda17f42448afb015e4182021c04708d22db4484803916ee2dfc02180ad1716012402c80408087011c2348b6d121200e45bb864716fe1bac094853500ae2e2c02e804310a24fe43ff404388d2011c5bb8b7f16da11d4484803910ee2d0c1c4804307de0134830405d808e11a45bf8b7712122db40948057171611d432386eb0bfa19643b8884516861fc4941819f0356010202bc5350c8e1bac34183950c7e157468f8d970275011e17c805726ca017400c86eb0072161488391f509c6053431f804714d62da45558b6b049a06fc1df833b069242ac59780fb07b9011e00c804700c62e1455781370175018e37d801900c62adc5be864708ea062419d808880c702ec369813700922ab2023c019008e29d202bc05d0032119c5b38b5d00ae14ac2ab854915522d7c5ad8667037e11d453e820d06fe29a48fa803880af212c02b405da89a015e17c800880a7191c36984e70cb1011e0a680bb029a00040b54025829a02ec1b68539022203fc36990dd05ee192433f88190049000600c800101fe02ec04f400180320efc892838506ee016c19d834900021b4c53a8ab716922ce40ad81370309000600c80270dd60ddc19d8001004a192432d883d107e20d402980470589014e53281371549011e33482bd0bfe1a42012d42714c5008601282da80334bd427f928d0ab205343cd855510ee4bd437b8019009a1aa465a857680331e6c2aa8877088a006416391b104524bd48e1804d26be0bb488440198aaa1bdc43b85290b961aba006c06b001a00648f782a70042006443b8f0b215a0452010c06b001a00648f782a71e0601ac00680210b4a00641ea87ab104a1e9c38080850816018c15386031366319c7808ef10162100c15080f31519008600c806b001a0a9c43b91ef1e150066035840b00320034031849507a60a9c43b80211f9215b47828091004201ac006814d0406341c7264045972e01a2020ca6f14c2021a01ac0dd170d00c6056809e805b441c04180ad0053002c5c74027a4ea02ec5c7402580060b5a005c2f9013d000e001863f000600941218a5b0df2002a012c0030c76186430b82c300821bfc14e892e801f2d1405384691685000e02286ff05a20b3416180d9005200c401280410006003c016803502d61b3c023814f0e81) (ReplayFast.packedGroup 6 0x66428f402181b205e41528ec88023036412d805907223d6400880a080170034002852b0a7214b4005802300422ada005c0050a72003400180390016009617c80708017000c01c80ad0015008e5838675015a2aba010c4510115007e16f8a5b000600340c9800300b6001417b825b00b2021c764893304a20cec1a4809f279a025a00dc03905f2000a006c00d00b5005e1598020801b005c19d800d000a13c40eb80030012006c04b801f0072296c06883ad052246748be82ad02ce0c0c1ae80a6803f0014278800317d6027c07380230049006e00b833b001a00141258003001214ec9338811106a075c17c82f700722fac00d801f00ce00940118af2803720648c28b3900ce2caa00bc017000a092c00d802709f2027a013c00d000a13c41258003001214ec9338811106a204c42081d70056009c1a78d550f160ddc0978b392352007a013c0270005006e00b800d000600240028beb225e006c015811f1032298a015c6f12862018200dc00d0692025a00bc0050496000c004853b24ce206c3d188770072006ca5d82f9002d006e0018009000a04d4014400d83ae003400d8649000a13c41258003001214ec9338813108200ac19d86608057000c004800517d645dc013c02514e9003600d912f001a008e1c28d54801b003400d8649073e0014278853b03ae000c378800901ce008c5a48b67037a038485b816100662df2011c4f1049618b463d401b800a13c41258003001214ec933881b0f46204c42088770072030c45382f90056005e0188379014d003600284f10496000c004853b24ce206c3d1881310821e143f681d710ee003400b8039067e030c45382f5005600c43be837903d5005e6aa800d000a092c00180090a76499c40d87a306ee229c01c84f103ae0e141c980e7002e01fc4088835003e18b4033804b227e2cfc5a08af30cca106c06f8054802f18fc00284f10006002429d81d720a627fc82b91c10c5a0bdc580400d800a13c429d81d70006002428191290a42414c52d855d0726465452d4003800a000c084802700b6003459a801716de008c559853b0ebe006c40785030a422bd426b87fb1702103c01b402396de005c0068b3500b60014039825500b202b400a93cd171d006e5bc8b6f09e2075c3af88130fda008c2f88b8107c2106c4d392030a9e037200bcb6f001a2cd4538815b00b6000c06a80050dda11848cf8b8f015a2aca006c003021200341f881730ca605b427080811c220a7c198400d96de016c002801715661d7c40787fb10261fb429d800d0036053493a8a7109e22de428381911dca153c5c04017801a001402d8b6f00e6095400b80ad09f22e3a00bc33b1d921e0a006cb6f00b6000c0848005005e00345598059002e096406c8039014a466c5c7874f168900be2818ce0801b075c002805b16de13c40138003021221dc5bc802f1702106c4d380dd001a153c91d402f80b62dbc002875f101e1fec29d8877053621445c78b45035600c2013c05b000a00bc01c8377000604240398255004e1e8401a402780760e5c5598027000900ee017837700060424002807304aa2e3c02d803b0f42205c2658b6e8077016c01c8035a976296c0928014805f00141c283930722037402d803f0009009e40b8026800700ec01c8005007a2e3c017800300b500be4878913070a0e445a291e11565000e002803b007200f443b8d5514e213dc9de88150e56010401a80030086060a001c005007600e401e8b8f005e355453884f700e6010401a8ab3277a204439f891300d603f4037806d278a07b49428b8102fa04cc0dd8abb0e160c0c2cd8b3506923bec0018c7c8083001401d8039007a2e3c0178d5514e23b2419d948c805f00ec01c837700b600bc6aa8a70805f21dc1bb8021007a00ec01c800500e6095427b93bd1026206c39b8785005e03e40238ab313b6010415d83b7077245dc11286c3166a0dc41878080808f3b2419d8349166a056c193838f06060d5c1c38b44805f00149de88150e56203c3fd88130e6e13dc0bb887706ee00f45c7803b0072243c48980730306010c4ed81d71d92096c19d940f0316087c0ac81570262041c05a802f0422082429581cb0e0e0502021c02100e6461457e80df0692041c1dc80b50d8a0b749b9819d050e023201ec03b00720014039825517d644bc056833b00b629c455986ed09ee4ef4409881510361cdc395803d008247cc0c5821f03ba041a020c07301f20d2459a81f303b20e3a01ec0ad007600e48978a710726065a01dc3ab007629c452d80410676005401e829111dd01061d58041171e02b443b8031295e2acc00291b50a760472018c38d006101061d5887700862acc020837700620322021c3ab14b6243c4898005026a478419d8015168a059c8ce4041875600ec5388005002e096402091b5067600540489092808314e408e403f89e22dba01dc05b0756001443b93ab06ee063c018c1670041009e3af8b6e80370534013400d88362d5c45e854f1a2e073c4bc8c3e800b066c5c380050676006c4cf8b8b00762ac4018800d16c2024c94c805b070a2d0c17b8afb171a0ab48fe8791109a019c5b6401b800a006c0da403b8f520012018c093048e0934558805914dd003604980e1170e17ac002833b00622d0c7648ab117d62e2c61486e5001a2ccc00dc81902e9003633481bd073a)) (q (ReplayFast.packedGroup 4 0x1c001801900160d3c0108120801700141df8002800f000c1a483be800b00e402d80030032027c002810d0026002c05486d3001a0cec0288a27012a199c334805f000e029a006c05b0072004c0018019013e04343e88091116647dc0288094801700e4038805b010e000c00c809f0f3e02a2002c039000640cc0688a5b000640cc043824f00b601cc0048019013e02a431f86d31f860604053866906f6289a001c00b0152001400582b900050016006852b00360044295800b000a2aac298853d16d62dcc33a8b06801b00340018819001d00360058b2f0006003c0068017000600240058958802f46140028003223e204441a873f101e0b7c12a8059225e355402d83770c921e44005800500061bc40048b7312022aac59e8d430cd24a2c95382bd140618ac89f860b00c9003614480050006016c0068017069e01144774017801629aa006d11f1026210437884f7280d002e0058a5b001a21dc00f838b002d007e00680ad00b6002c01c8005003e013c04f401f8006002c007400d801a002c01c80250005002e00f800d000600140108071153609548c28aa5001644bc02d8ab7293219a4927837725320cec1a594b48017016c002800d00422934279800b000601c488f88131082007c54d800910322a8c6828461068219741448ab70c4e) (q (ReplayFast.packedGroup 3 0x1bac0df8b2f289a2da412690ab01f20f72004c007007247d40014007800a0be40018007156600645c7800900b61e7c5b74009800e001412983ab0006006417c802914e22acc37487d106fe005402d83b10f3a20d4436854916de2e043338206800f000c016800505f2016c00380032066001412983ab0f06411c27f8b6f00a22de2003c003005a21dc1d580030032155c31f801d00120974064400580060014295800710da021a003c003000e411c00180050032027c038853f0151001e2718177000a016c03980090006006404f84ff015218fc04a86d30a7e191c038917510ee1bec46e803901a207f2002c05b000a) (ReplayFast.packedGroup 1 0x18007007216144259125077e23dc19d80190c7e138c02d80050aae1524004800114d62dbc5558b6b0692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30851 : (runProg 6 (evenMask 217) (s30851,get4 s30851 0) p30851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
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
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h84 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7743,(R u1 Z3 1)⟩,⟨Z714,(R (R Z4825 u26 26) u90 90),Z714,Z714⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5840 u106 106) u120 120),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u24 Z2874 24),Z6835,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u84 Z175 84),Z4008,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5010 u124 124),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2121,Z6080,Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7049,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4395 u26 26) u90 90) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5430 u26 26) u90 90),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2275,Z6311,Z2275,Z2275⟩,⟨Z3318,Z7230,Z3318,Z3318⟩⟩,⟨⟨Z581,(R (R Z4664 u106 106) u120 120),Z581,Z581⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5578 u26 26) u90 90) u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2503,Z6660,Z2503,Z2503⟩,⟨Z3560,Z7587,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7768,(R u65 Z31 65)⟩,⟨(R u15 Z737 15),Z4858,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1905 102),(R Z5861 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2956 113),Z6877,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4068 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5100 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨Z3219,Z7110,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5502,Z1344,Z1344⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩,⟨⟨Z605,Z4706,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6720,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3618,Z7644,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7804,(R u65 Z67 65)⟩,⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5982,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3018,(R Z6964 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4142,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1107 86),Z5143,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2162,Z6198,Z2162,Z2162⟩,⟨(R u63 Z3247 63),Z7129,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4490,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1404,(R (R Z5527 u26 26) u90 90),Z1404,Z1404⟩,⟨(R Z2369 u38 38),Z6555,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3454,(R Z7336 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z630 15),Z4740,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,Z5739,Z1659,Z1659⟩,⟨(R u113 Z2731 113),Z6754,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,(R Z7671 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,Z7835,(R u65 Z127 65)⟩,⟨(R u79 Z790 79),(R Z4964 u124 124),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2029,Z6011,Z2029,Z2029⟩,⟨(R Z3096 u52 52),(R Z7016 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4320,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1130 24),(R Z5181 u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5562 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6612,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3501,Z7426,Z3501,Z3501⟩⟩,⟨⟨Z690,Z4802,Z690,Z690⟩,⟨Z1765,Z5824,Z1765,Z1765⟩,⟨(R u102 Z2787 102),Z6818,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3707,(R Z7705 u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R Z7749 u104 104),(R u1 Z9 1)⟩,⟨Z718,(R Z4835 u120 120),Z718,Z718⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5846 u106 106),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4024 u106 106),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z917,Z5035,Z917,Z917⟩,⟨(R Z2130 u106 106),Z6100,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3195,Z7062,Z3195,Z3195⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4404 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),Z5458,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6411,Z2295,Z2295⟩,⟨Z3324,Z7234,Z3324,Z3324⟩⟩,⟨⟨Z588,Z4678,Z588,Z588⟩,⟨Z1530,(R (R (R Z5582 u26 26) u90 90) u124 124),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6675,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3579,Z7611,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R Z7780 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4879,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),(R (R Z5869 u120 120) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2971,Z6890,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z227 65),(R Z4096 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5107 u26 26) u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2148,Z6168,Z2148,Z2148⟩,⟨Z3224,Z7114,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z449 65),(R Z4444 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5507 u120 120),Z1366,Z1366⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨Z3380,(R Z7274 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z610,(R Z4716 u124 124),Z610,Z610⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5700 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6727,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,Z7648,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z7811,Z87⟩,⟨(R u15 Z761 15),(R (R Z4901 u120 120) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4164 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u86 Z1111 86),(R Z5165 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2205,(R Z6206 u104 104),Z2205,Z2205⟩,⟨(R u127 Z3251 127),Z7133,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4500,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1425 84),(R (R Z5531 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u102 Z2376 102),Z6567,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3462,(R Z7355 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z647 79),(R Z4748 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5745 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6760,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7676,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,Z3955,Z7844,Z139⟩,⟨(R u79 Z794 79),(R (R Z4971 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2050,Z6024,Z2050,Z2050⟩,⟨(R u63 Z3128 63),(R Z7021 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5188 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2246,Z6254,Z2246,Z2246⟩,⟨(R u63 Z3268 63),Z7169,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4640 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1482,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R Z7437 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z694,(R Z4811 u124 124),Z694,Z694⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6822 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,(R Z7714 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7754,(R u65 Z20 65)⟩,⟨Z722,(R Z4846 u120 120),Z722,Z722⟩,⟨(R Z1892 u38 38),(R (R (R Z5850 u106 106) u120 120) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6851,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4032,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z948 84),Z5043,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2135,Z6122,Z2135,Z2135⟩,⟨Z3199,Z7071,Z3199,Z3199⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4410 u26 26) u90 90) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,(R Z5485 u120 120),Z1277,Z1277⟩,⟨Z2304,(R Z6424 u104 104),Z2304,Z2304⟩,⟨Z3328,(R Z7241 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z593,(R Z4688 u124 124),Z593,Z593⟩,⟨(R u86 Z1540 86),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2518 49),Z6686,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,Z7629,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7786,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),(R Z4884 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1960 102),Z5954,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2987 u26 26),Z6897,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R (R Z5111 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2152,Z6176,Z2152,Z2152⟩,⟨Z3229,Z7120,Z3229,Z3229⟩⟩,⟨⟨Z459,(R Z4460 u120 120),Z459,Z459⟩,⟨Z1388,(R (R Z5515 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2352,(R Z6541 u104 104),Z2352,Z2352⟩,⟨Z3420,Z7282,Z3420,Z3420⟩⟩,⟨⟨Z614,(R (R Z4724 u120 120) u124 124),Z614,Z614⟩,⟨Z1629,Z5728,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6738,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,Z7655,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7822 u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4910,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R Z6002 u104 104),Z2002,Z2002⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4172,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1121 86),(R Z5172 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2214,Z6214,Z2214,Z2214⟩,⟨(R u127 Z3255 127),Z7144,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4512,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u124 124),(R (R Z5537 u26 26) u90 90),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R u102 Z2383 102),Z6580,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3488,Z7365,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z658 79),Z4757,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5751 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,Z6774,Z2753,Z2753⟩,⟨Z3686,Z7681,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3993 u26 26) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6032,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3151 127),Z7030,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4364 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5418 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2254,(R Z6267 u104 104),Z2254,Z2254⟩,⟨(R u63 Z3272 63),Z7190,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4650 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),Z1496,Z1496⟩,⟨Z2465,(R Z6639 u104 104),Z2465,Z2465⟩,⟨Z3525,(R Z7469 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z703,(R (R Z4815 u26 26) u90 90),Z703,Z703⟩,⟨(R u100 Z1796 100),(R Z5832 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2824 63),Z6827,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3722,Z7723,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7759,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z4853,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z5856,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R Z6868 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z998 84),(R (R Z5054 u120 120) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2140,Z6136,Z2140,Z2140⟩,⟨Z3210,Z7106,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z5493 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,(R Z6467 u104 104),Z2318,Z2318⟩,⟨Z3355,Z7251,Z3355,Z3355⟩⟩,⟨⟨Z601,Z4696,Z601,Z601⟩,⟨(R Z1549 u90 90),(R Z5605 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z6700,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3613,Z7635,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R Z7798 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z752 79),(R Z4888 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1970 102),Z5962,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6912,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z258,Z4120,Z258,Z258⟩,⟨(R u86 Z1057 86),Z5116,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2156,Z6188,Z2156,Z2156⟩,⟨(R u63 Z3239 63),Z7124,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z477,Z4482,Z477,Z477⟩,⟨Z1393,(R (R Z5520 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2360,Z6547,Z2360,Z2360⟩,⟨Z3437,Z7289,Z3437,Z3437⟩⟩,⟨⟨Z618,Z4733,Z618,Z618⟩,⟨(R Z1654 u88 88),(R (R Z5735 u106 106) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z6747,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7666,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7828 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4955,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2024 u104 104),Z6007,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3092 u52 52),Z6996,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4184 u124 124),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5177 u106 106),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2236,Z6228,Z2236,Z2236⟩,⟨(R u127 Z3259 127),(R Z7153 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4624 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1454,(R (R Z5541 u26 26) u90 90),Z1454,Z1454⟩,⟨Z2390,Z6599,Z2390,Z2390⟩,⟨Z3495,Z7390,Z3495,Z3495⟩⟩,⟨⟨Z677,(R Z4765 u120 120),Z677,Z677⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5820 u106 106) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6806,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3697,Z7692,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3998,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4988 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,Z6062,Z2105,Z2105⟩,⟨(R u127 Z3162 127),Z7043,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4376 u26 26) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),(R (R Z5425 u26 26) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2263 u36 36),Z6286,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3294 127),Z7226,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z573,(R Z4658 u106 106),Z573,Z573⟩,⟨Z1503,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1503,Z1503⟩,⟨Z2478,(R Z6652 u104 104),Z2478,Z2478⟩,⟨Z3553,Z7569,Z3553,Z3553⟩⟩,⟨⟨Z709,(R (R Z4821 u26 26) u90 90),Z709,Z709⟩,⟨(R Z1817 u115 115),(R Z5836 u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 Z2852 127),Z6831,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3729,Z7736,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,Z7744,(R u1 Z4 1)⟩,⟨Z715,Z4827,Z715,Z715⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5841 u106 106) u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u24 Z2875 24),Z6837,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u100 Z176 100),Z4018,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z887 u20 20) u22 22),Z5030,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2122,Z6083,Z2122,Z2122⟩,⟨Z3177,Z7052,Z3177,Z3177⟩⟩,⟨⟨(R u24 Z370 24),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1235,Z5432,Z1235,Z1235⟩,⟨(R u100 Z2277 100),Z6312,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3319,(R Z7231 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z585,(R (R Z4668 u106 106) u124 124),Z585,Z585⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5579 u26 26) u90 90) u124 124),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2504 u104 104),Z6669,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3572,(R Z7590 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,Z7775,(R u65 Z32 65)⟩,⟨(R u15 Z741 15),(R Z4876 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R Z5864 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2958 113),Z6880,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1010 84),(R (R Z5102 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2145,Z6150,Z2145,Z2145⟩,⟨Z3220,(R Z7111 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),Z4438,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R Z5503 u120 120),Z1345,Z1345⟩,⟨Z2343,Z6489,Z2343,Z2343⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4708,Z606,Z606⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5658,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3619,(R Z7645 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7807,(R u65 Z68 65)⟩,⟨Z758,(R Z4898 u120 120),Z758,Z758⟩,⟨(R u102 Z1975 102),Z5983,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3019 63),Z6970,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4144,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1108 86),Z5144,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u127 Z3248 127),(R Z7130 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4492,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1413,(R (R Z5528 u26 26) u90 90),Z1413,Z1413⟩,⟨(R Z2370 u38 38),Z6556,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R Z4744 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5740 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6757 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,(R Z7672 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7836,(R u65 Z128 65)⟩,⟨(R u79 Z791 79),(R (R Z4966 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R Z3097 u52 52),(R Z7017 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4328,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1167,Z5183,Z1167,Z1167⟩,⟨Z2242,Z6242,Z2242,Z2242⟩,⟨(R u63 Z3265 63),Z7162,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4634,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3503,(R Z7427 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z691,(R Z4806 u106 106),Z691,Z691⟩,⟨Z1782,(R Z5825 u120 120),Z1782,Z1782⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6819,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3708,Z7711,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R Z7750 u104 104),(R u1 Z12 1)⟩,⟨Z719,(R Z4836 u124 124),Z719,Z719⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5847 u106 106) u120 120),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u49 Z2921 49),Z6843,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4026,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z938 u20 20),(R Z5038 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2131 u106 106),Z6102,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3196,Z7063,Z3196,Z3196⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4406 u26 26) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1260 u26 26),Z5460,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,⟨Z3325,Z7236,Z3325,Z3325⟩⟩,⟨⟨Z589,Z4680,Z589,Z589⟩,⟨(R u86 Z1534 86),(R (R Z5583 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2511 49),Z6676,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3581,(R Z7613 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R Z7781 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),(R Z4881 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1957 102),(R Z5870 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2976,Z6891,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z232 65),Z4098,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z5108 u26 26) u90 90) u106 106),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2149,Z6170,Z2149,Z2149⟩,⟨Z3225,Z7116,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R Z5509 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2348,Z6538,Z2348,Z2348⟩,⟨Z3395,(R Z7276 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z611,Z4718,Z611,Z611⟩,⟨Z1606,(R Z5725 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z6731,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7814,Z88⟩,⟨(R u15 Z762 15),(R Z4902 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1980,Z5992,Z1980,Z1980⟩,⟨(R u63 Z3036 63),(R Z6975 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4166,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1112 86),Z5166,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2209,(R Z6207 u104 104),Z2209,Z2209⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4502 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1426,(R (R Z5534 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2377,Z6568,Z2377,Z2377⟩,⟨Z3463,Z7356,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),(R Z4749 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5747 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6763,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,Z7677,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,Z3976,Z7845,Z141⟩,⟨Z810,(R (R (R Z4972 u26 26) u90 90) u106 106),Z810,Z810⟩,⟨(R (R Z2051 u36 36) u38 38),Z6026,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3136 63),Z7022,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z5189,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2248,Z6256,Z2248,Z2248⟩,⟨(R u63 Z3269 63),Z7172,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4644 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6634 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3519,Z7445,Z3519,Z3519⟩⟩,⟨⟨Z695,Z4812,Z695,Z695⟩,⟨(R Z1788 u36 36),(R Z5829 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),Z6823,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,(R Z7716 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7755,(R u65 Z21 65)⟩,⟨Z723,(R Z4847 u124 124),Z723,Z723⟩,⟨(R Z1893 u38 38),(R (R Z5851 u106 106) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6858,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,Z4034,Z194,Z194⟩,⟨(R u84 Z949 84),(R Z5045 u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2137,Z6130,Z2137,Z2137⟩,⟨Z3200,Z7072,Z3200,Z3200⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4411 u26 26) u90 90) u120 120),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,(R Z5490 u106 106),Z1280,Z1280⟩,⟨Z2312,Z6456,Z2312,Z2312⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨Z594,Z4690,Z594,Z594⟩,⟨(R u86 Z1541 86),Z5593,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2521 49),Z6688,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3595,Z7632,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,Z7789,(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R Z4885 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1967 102),Z5956,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2989 u26 26),Z6900,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z244,(R Z4110 u120 120),Z244,Z244⟩,⟨(R u86 Z1051 86),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2153,Z6182,Z2153,Z2153⟩,⟨(R u63 Z3233 63),(R Z7121 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,(R Z4464 u124 124),Z460,Z460⟩,⟨Z1389,(R (R Z5517 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2354,(R Z6542 u104 104),Z2354,Z2354⟩,⟨Z3432,Z7283,Z3432,Z3432⟩⟩,⟨⟨Z615,(R Z4726 u120 120),Z615,Z615⟩,⟨Z1644,(R Z5729 u120 120),Z1644,Z1644⟩,⟨Z2700,Z6742,Z2700,Z2700⟩,⟨Z3642,Z7658,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R Z7823 u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),(R Z4919 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R Z6003 u104 104),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z6985 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4174,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1122 86),(R Z5174 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2217,Z6216,Z2217,Z2217⟩,⟨(R u127 Z3256 127),Z7146,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4544 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1447,(R (R Z5538 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2384,Z6584,Z2384,Z2384⟩,⟨Z3489,(R Z7378 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z5817 u106 106),Z1712,Z1712⟩,⟨Z2755,Z6781,Z2755,Z2755⟩,⟨Z3690,Z7684,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3994 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4977 u26 26) u90 90) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R u127 Z3152 127),Z7033,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4368,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1190 24),(R (R Z5419 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2255,Z6274,Z2255,Z2255⟩,⟨(R u63 Z3273 63),Z7197,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1497,Z1497⟩,⟨Z2475,(R Z6640 u104 104),Z2475,Z2475⟩,⟨Z3545,(R Z7473 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z704,(R (R Z4818 u26 26) u90 90),Z704,Z704⟩,⟨(R u100 Z1798 100),(R Z5833 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2826 63),Z6828,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3724,Z7726,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,Z7761,(R u65 Z27 65)⟩,⟨(R u15 Z733 15),Z4855,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u102 Z1899 102),(R Z5857 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),Z6869,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4048,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z999 84),(R (R Z5088 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2141,(R Z6142 u104 104),Z2141,Z2141⟩,⟨Z3213,Z7107,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4418 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z5495,Z1287,Z1287⟩,⟨Z2319,Z6473,Z2319,Z2319⟩,⟨Z3357,Z7252,Z3357,Z3357⟩⟩,⟨⟨Z602,(R Z4698 u120 120),Z602,Z602⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5635 u106 106) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6713,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3614,(R Z7636 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7801 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),Z4890,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5964,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124),Z6913,(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124),(R (R (R (R Z3015 u90 90) u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4136 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1058 86),(R Z5125 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2157,Z6190,Z2157,Z2157⟩,⟨(R u63 Z3240 63),Z7126,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4484,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1394,(R (R Z5521 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2361,Z6548,Z2361,Z2361⟩,⟨Z3439,Z7331,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z620 15),Z4736,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1655,(R (R Z5736 u106 106) u124 124),Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6751,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R Z7667 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7829 u104 104),(R u65 Z116 65)⟩,⟨(R u79 Z787 79),Z4960,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2025 u104 104),Z6008,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3093 u52 52),Z6997,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨(R (R u86 Z1126 86) u88 88),Z5178,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2237,Z6230,Z2237,Z2237⟩,⟨(R u127 Z3260 127),(R Z7154 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4626,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6600,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3496,Z7391,Z3496,Z3496⟩⟩,⟨⟨Z682,(R Z4766 u124 124),Z682,Z682⟩,⟨(R Z1736 u36 36),(R (R Z5821 u106 106) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6812,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3699,Z7693,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4000,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5006,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z6064,Z2107,Z2107⟩,⟨(R u127 Z3163 127),(R Z7046 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z360,(R (R Z4378 u26 26) u90 90),Z360,Z360⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R (R Z5427 u26 26) u90 90),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R Z2264 u36 36),Z6290,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3300 127),Z7227,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z576,(R Z4660 u106 106),Z576,Z576⟩,⟨Z1504,(R (R (R Z5575 u26 26) u90 90) u124 124),Z1504,Z1504⟩,⟨Z2479,Z6655,Z2479,Z2479⟩,⟨Z3555,(R Z7571 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z710,(R (R Z4822 u26 26) u90 90),Z710,Z710⟩,⟨(R u100 Z1846 100),(R Z5837 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2855 u115 115) u120 120),(R Z6832 u104 104),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3733,Z7737,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,Z7747,(R u1 Z5 1)⟩,⟨Z716,(R Z4831 u106 106),Z716,Z716⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5843 u106 106),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2880 u52 52),Z6838,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4020,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z5031,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2125,Z6084,Z2125,Z2125⟩,⟨Z3188,Z7056,Z3188,Z3188⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4398 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1248,(R Z5440 u120 120),Z1248,Z1248⟩,⟨(R u100 Z2286 100),(R Z6323 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3320,Z7232,Z3320,Z3320⟩⟩,⟨⟨Z586,(R Z4672 u106 106),Z586,Z586⟩,⟨(R u86 Z1528 86),(R (R Z5580 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2505 u104 104),Z6670,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3575,Z7596,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R Z7777 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z742 79),Z4877,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5865,Z1923,Z1923⟩,⟨Z2961,Z6884,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5103 u26 26) u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2146,Z6152,Z2146,Z2146⟩,⟨Z3221,Z7112,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z446 65),Z4440,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z5504 u124 124),Z1351,Z1351⟩,⟨Z2344,Z6496,Z2344,Z2344⟩,⟨Z3376,(R Z7272 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z607,(R Z4712 u120 120),Z607,Z607⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6724 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7808,(R u65 Z69 65)⟩,⟨(R u15 Z759 15),(R Z4899 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5984,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z3023 63),Z6971,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4160,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1109 86),(R Z5145 u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2191,Z6202,Z2191,Z2191⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,Z4494,Z486,Z486⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5529 u26 26) u90 90) u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2372 u38 38),Z6564,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3458,Z7344,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z645 79),Z4745,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5741 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6758,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3666,Z7673,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,Z7839,(R u65 Z129 65)⟩,⟨(R u79 Z792 79),(R (R Z4967 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2039,Z6016,Z2039,Z2039⟩,⟨Z3124,(R Z7018 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4340,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1168,(R Z5184 u120 120),Z1168,Z1168⟩,⟨Z2243,Z6246,Z2243,Z2243⟩,⟨(R u63 Z3266 63),Z7163,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4636,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1479,(R (R (R Z5564 u26 26) u90 90) u124 124),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6625,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3505,Z7429,Z3505,Z3505⟩⟩,⟨⟨Z692,Z4807,Z692,Z692⟩,⟨Z1783,(R Z5826 u124 124),Z1783,Z1783⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6820,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3710,(R Z7712 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7752 u104 104),(R u1 Z18 1)⟩,⟨Z720,Z4838,Z720,Z720⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5848 u106 106) u124 124),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2929 49),Z6844,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4028,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z940 u20 20),(R (R Z5040 u106 106) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),Z6104,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4408 u26 26) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1273,(R Z5462 u124 124),Z1273,Z1273⟩,⟨Z2301,Z6416,Z2301,Z2301⟩,⟨Z3326,Z7237,Z3326,Z3326⟩⟩,⟨⟨Z590,(R Z4682 u120 120),Z590,Z590⟩,⟨(R u86 Z1535 86),(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2512 49),Z6684,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3585,(R Z7617 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7782,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4882,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),(R (R Z5872 u120 120) u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2977,(R Z6894 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z237 65),Z4100,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,(R (R Z5109 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2150,Z6172,Z2150,Z2150⟩,⟨Z3227,Z7117,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5510 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2349,Z6539,Z2349,Z2349⟩,⟨Z3417,(R Z7277 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z612,Z4720,Z612,Z612⟩,⟨(R u24 Z1617 24),Z5726,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2551 49),Z6736,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7818 u104 104),(R u1 Z89 1)⟩,⟨(R u15 Z763 15),(R (R Z4907 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1983,Z5998,Z1983,Z1983⟩,⟨(R u63 Z3037 63),Z6976,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4168,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1119 86),Z5167,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2210,(R Z6208 u104 104),Z2210,Z2210⟩,⟨(R u127 Z3253 127),Z7139,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4504 u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2378,(R Z6575 u104 104),Z2378,Z2378⟩,⟨Z3465,Z7357,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),Z4753,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5748 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6767,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,Z7678,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z146,Z3980,Z7848,Z146⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4973 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6027,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3138 63),Z7026,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4360 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R Z5190 u120 120) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2249,Z6262,Z2249,Z2249⟩,⟨(R u63 Z3270 63),Z7176,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4646,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R (R (R Z5568 u26 26) u90 90) u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6635 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3521,(R Z7446 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z697,(R (R Z4813 u26 26) u90 90),Z697,Z697⟩,⟨(R Z1789 u36 36),(R Z5830 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6824,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,(R Z7717 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7757,(R u65 Z22 65)⟩,⟨(R u15 Z727 15),Z4851,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5853,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6864 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4038 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z951 84),(R Z5051 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2138,Z6132,Z2138,Z2138⟩,⟨Z3201,Z7081,Z3201,Z3201⟩⟩,⟨⟨Z406,(R (R (R Z4412 u26 26) u90 90) u120 120),Z406,Z406⟩,⟨(R Z1282 u90 90),(R (R Z5491 u106 106) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,Z6460,Z2316,Z2316⟩,⟨Z3352,Z7247,Z3352,Z3352⟩⟩,⟨⟨Z595,Z4692,Z595,Z595⟩,⟨Z1542,Z5602,Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7633,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,Z7790,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R (R Z4886 u106 106) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1968 102),Z5958,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2990 u26 26),Z6905,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z247,(R Z4112 u120 120),Z247,Z247⟩,⟨(R u86 Z1052 86),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2154,Z6184,Z2154,Z2154⟩,⟨(R u63 Z3235 63),Z7122,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z466,Z4466,Z466,Z466⟩,⟨Z1390,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1390,Z1390⟩,⟨Z2355,(R Z6543 u104 104),Z2355,Z2355⟩,⟨Z3433,Z7285,Z3433,Z3433⟩⟩,⟨⟨Z616,(R Z4728 u120 120),Z616,Z616⟩,⟨Z1645,(R Z5732 u106 106),Z1645,Z1645⟩,⟨(R u49 Z2701 49),Z6743,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R Z7825 u104 104),(R u1 Z100 1)⟩,⟨(R u15 Z767 15),(R (R Z4952 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,(R Z6004 u104 104),Z2016,Z2016⟩,⟨Z3087,(R Z6994 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u102 Z291 102),Z4176,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z5175 u106 106) u120 120),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2229,Z6220,Z2229,Z2229⟩,⟨(R u127 Z3257 127),Z7151,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4546 u124 124),Z512,Z512⟩,⟨Z1452,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1452,Z1452⟩,⟨(R u102 Z2388 102),Z6588,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3491,Z7383,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z660 79),Z4763,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5818 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2764,Z6782,Z2764,Z2764⟩,⟨Z3691,Z7687,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z3995 u26 26) u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4978 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2084,Z6036,Z2084,Z2084⟩,⟨(R u127 Z3153 127),Z7041,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,(R (R Z4370 u26 26) u90 90),Z349,Z349⟩,⟨(R u24 Z1191 24),(R (R Z5420 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2258,Z6278,Z2258,Z2258⟩,⟨(R u63 Z3274 63),(R Z7220 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,(R Z4654 u106 106),Z562,Z562⟩,⟨Z1499,(R (R Z5572 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2476,(R Z6647 u104 104),Z2476,Z2476⟩,⟨Z3546,Z7481,Z3546,Z3546⟩⟩,⟨⟨Z707,(R (R (R Z4819 u26 26) u90 90) u106 106),Z707,Z707⟩,⟨(R u100 Z1800 100),Z5834,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2846 127),Z6829,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,Z7729,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,Z7762,(R u65 Z28 65)⟩,⟨(R u15 Z734 15),(R Z4856 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),(R Z5858 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2953 113),Z6873,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4052,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5091,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2142,(R Z6143 u104 104),Z2142,Z2142⟩,⟨Z3215,Z7108,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4420 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5496 u120 120),Z1341,Z1341⟩,⟨Z2326,Z6474,Z2326,Z2326⟩,⟨Z3359,Z7256,Z3359,Z3359⟩⟩,⟨⟨Z603,(R Z4700 u120 120),Z603,Z603⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5640 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6714,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3615,Z7638,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7802 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),(R Z4891 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5966,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),Z6916,(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4138,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1063,(R Z5131 u106 106),Z1063,Z1063⟩,⟨Z2158,Z6194,Z2158,Z2158⟩,⟨(R u63 Z3241 63),Z7127,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4486 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1400,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1400,Z1400⟩,⟨Z2364,Z6551,Z2364,Z2364⟩,⟨Z3451,Z7332,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4737 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z5737 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6752,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7668 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R Z7832 u104 104),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),Z4962,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2027 u104 104),Z6009,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3094,Z7000,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z305 15),Z4188,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5179,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2238,Z6231,Z2238,Z2238⟩,⟨(R u127 Z3261 127),(R Z7157 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4628,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1468,(R (R Z5560 u26 26) u90 90),Z1468,Z1468⟩,⟨(R Z2397 u106 106),(R Z6603 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3498,Z7422,Z3498,Z3498⟩⟩,⟨⟨Z688,(R (R Z4799 u26 26) u90 90),Z688,Z688⟩,⟨(R Z1737 u38 38),(R Z5822 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6813,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3701,Z7696,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4002,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z864,Z5008,Z864,Z864⟩,⟨Z2108,(R Z6075 u104 104),Z2108,Z2108⟩,⟨(R u127 Z3164 127),Z7047,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4380 u26 26) u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R Z2266 u36 36),Z6291,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7228,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z579,(R (R Z4661 u106 106) u120 120),Z579,Z579⟩,⟨Z1510,(R (R Z5576 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2501 u104 104),Z6656,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3557,Z7573,Z3557,Z3557⟩⟩,⟨⟨Z712,(R (R (R Z4823 u26 26) u90 90) u120 120),Z712,Z712⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5838 u106 106),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2862,Z6833,Z2862,Z2862⟩,⟨Z3735,Z7740,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7748 u104 104),(R u1 Z8 1)⟩,⟨Z717,Z4832,Z717,Z717⟩,⟨(R u100 Z1859 100),(R (R Z5844 u106 106) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2912,(R Z6841 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u84 Z179 84),(R Z4022 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u86 (R u84 Z902 84) 86),Z5032,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z2128,Z6088,Z2128,Z2128⟩,⟨Z3194,Z7058,Z3194,Z3194⟩⟩,⟨⟨Z375,(R (R Z4400 u26 26) u90 90),Z375,Z375⟩,⟨(R Z1256 u26 26),(R Z5457 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6336,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3321,Z7233,Z3321,Z3321⟩⟩,⟨⟨Z587,Z4676,Z587,Z587⟩,⟨Z1529,(R (R (R Z5581 u26 26) u90 90) u120 120),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3578,Z7604,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R Z7778 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4878,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),(R Z5867 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5104 u26 26) u90 90),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2147,Z6156,Z2147,Z2147⟩,⟨Z3222,Z7113,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z447 65),(R Z4442 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5506 u120 120) u124 124),Z1364,Z1364⟩,⟨Z2345,(R Z6507 u104 104),Z2345,Z2345⟩,⟨Z3378,(R Z7273 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z608,(R Z4714 u124 124),Z608,Z608⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6726,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,Z7647,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7810,(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4900,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z5985,Z1977,Z1977⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4162 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),(R Z5146 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2203,Z6204,Z2203,Z2203⟩,⟨(R u127 Z3250 127),Z7132,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,Z4496,Z496,Z496⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5530 u26 26) u90 90) u124 124),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2374 u38 38),Z6565,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3460,(R Z7346 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),Z4747,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6759,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,Z7674,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,Z7842,(R u65 Z130 65)⟩,⟨(R u79 Z793 79),(R (R Z4968 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2040,Z6022,Z2040,Z2040⟩,⟨(R u63 Z3127 63),(R Z7020 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,Z5186,Z1171,Z1171⟩,⟨Z2245,Z6250,Z2245,Z2245⟩,⟨(R u63 Z3267 63),Z7166,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4638 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1481,(R (R Z5565 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6631 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,Z7433,Z3506,Z3506⟩⟩,⟨⟨Z693,Z4809,Z693,Z693⟩,⟨(R Z1786 u36 36),Z5827,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6821,Z2806,Z2806⟩,⟨Z3713,(R Z7713 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z7753 u104 104),(R u65 Z19 65)⟩,⟨Z721,(R Z4842 u106 106),Z721,Z721⟩,⟨Z1871,(R Z5849 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2930 49),Z6847,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4030,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z941 u20 20),Z5042,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),Z6106,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3198,Z7070,Z3198,Z3198⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4409 u26 26) u90 90) u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,Z5463,Z1274,Z1274⟩,⟨Z2303,(R Z6423 u104 104),Z2303,Z2303⟩,⟨Z3327,Z7238,Z3327,Z3327⟩⟩,⟨⟨Z591,(R Z4684 u120 120),Z591,Z591⟩,⟨Z1536,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6685,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3587,Z7626,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7783,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),(R Z4883 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),Z5918,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2979,Z6895,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z238 65),Z4104,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R (R Z5110 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2151,Z6174,Z2151,Z2151⟩,⟨Z3228,Z7118,Z3228,Z3228⟩⟩,⟨⟨Z455,(R Z4458 u120 120),Z455,Z455⟩,⟨Z1387,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1387,Z1387⟩,⟨Z2351,Z6540,Z2351,Z2351⟩,⟨Z3418,Z7278,Z3418,Z3418⟩⟩,⟨⟨Z613,(R (R Z4722 u120 120) u124 124),Z613,Z613⟩,⟨(R u24 Z1620 24),Z5727,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2608 49),Z6737,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3639,(R Z7653 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7819 u104 104),(R u1 Z90 1)⟩,⟨(R u15 Z764 15),Z4908,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨(R u127 Z3056 127),Z6977,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4170,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 Z1120 86),Z5168,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨(R u127 Z3254 127),Z7140,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4510,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u84 Z1437 84),(R (R Z5536 u26 26) u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u102 Z2382 102),(R Z6576 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3467,Z7361,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4754 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5750 u120 120) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,Z6768,Z2750,Z2750⟩,⟨Z3684,Z7680,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z152,Z3992,Z7851,Z152⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4975 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6028,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3140 63),Z7027,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4362 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5191 u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2252,(R Z6266 u104 104),Z2252,Z2252⟩,⟨(R u63 Z3271 63),(R Z7181 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4648,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),Z1495,Z1495⟩,⟨Z2454,(R Z6636 u104 104),Z2454,Z2454⟩,⟨Z3524,Z7448,Z3524,Z3524⟩⟩,⟨⟨Z702,(R (R Z4814 u26 26) u90 90),Z702,Z702⟩,⟨Z1791,Z5831,Z1791,Z1791⟩,⟨(R u63 Z2823 63),Z6825,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3721,Z7722,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7758,(R u65 Z23 65)⟩,⟨(R u15 Z730 15),(R Z4852 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z5855 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6867 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4040 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z969 u115 115),(R Z5052 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2139,Z6134,Z2139,Z2139⟩,⟨Z3203,Z7095,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4413 u26 26) u90 90) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5492 u106 106) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2317,(R Z6466 u104 104),Z2317,Z2317⟩,⟨Z3353,(R Z7250 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4694,Z599,Z599⟩,⟨(R u86 Z1546 86),Z5604,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2534 113),Z6697,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3602,Z7634,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7793,(R u1 Z44 1)⟩,⟨(R u79 Z751 79),(R (R Z4887 u106 106) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z5960,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),(R Z6910 u104 104),(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z249,(R Z4116 u124 124),Z249,Z249⟩,⟨(R u86 Z1053 86),(R (R Z5114 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2155,Z6186,Z2155,Z2155⟩,⟨(R u63 Z3237 63),Z7123,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1392,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1392,Z1392⟩,⟨Z2358,(R Z6544 u104 104),Z2358,Z2358⟩,⟨Z3434,Z7286,Z3434,Z3434⟩⟩,⟨⟨Z617,(R Z4732 u124 124),Z617,Z617⟩,⟨(R Z1653 u88 88),(R Z5734 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),Z6744,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3645,Z7662,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7826 u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z768 15),Z4953,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨Z3090,Z6995,Z3090,Z3090⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4180 u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5176 u106 106) u124 124),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R u127 Z3258 127),(R Z7152 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4622 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1453,(R (R (R Z5540 u26 26) u90 90) u124 124),Z1453,Z1453⟩,⟨(R u102 Z2389 102),Z6597,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3493,Z7387,Z3493,Z3493⟩⟩,⟨⟨Z671,Z4764,Z671,Z671⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5819 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2775 u22 22),Z6788,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3694,(R Z7690 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3996 u26 26) u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4987,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z6038,Z2104,Z2104⟩,⟨(R u127 Z3154 127),Z7042,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4372 u26 26) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2261,Z6280,Z2261,Z2261⟩,⟨(R u127 Z3293 127),Z7222,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z565,(R Z4656 u106 106),Z565,Z565⟩,⟨Z1500,(R (R Z5573 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2477,(R Z6651 u104 104),Z2477,Z2477⟩,⟨Z3547,Z7485,Z3547,Z3547⟩⟩,⟨⟨Z708,(R (R Z4820 u26 26) u90 90),Z708,Z708⟩,⟨Z1809,(R (R Z5835 u120 120) u124 124),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6830,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3726,(R Z7734 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,Z7765,(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4857 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R (R Z5860 u120 120) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),Z6876,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4066 u26 26) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5099 u120 120),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2143,(R Z6144 u104 104),Z2143,Z2143⟩,⟨Z3216,Z7109,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5497 u124 124),Z1343,Z1343⟩,⟨Z2327,Z6476,Z2327,Z2327⟩,⟨Z3372,(R Z7258 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z604,(R Z4704 u124 124),Z604,Z604⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6719,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7803,(R u65 Z66 65)⟩,⟨(R u79 Z755 79),(R Z4892 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5978,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124),(R Z6925 u104 104),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124),(R (R (R (R Z3017 u90 90) u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4140,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1075,(R Z5141 u106 106),Z1075,Z1075⟩,⟨Z2159,Z6196,Z2159,Z2159⟩,⟨(R u63 Z3242 63),Z7128,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4488 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,(R (R Z5526 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2367,Z6552,Z2367,Z2367⟩,⟨Z3452,Z7333,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z622 15),Z4738,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),Z5738,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6753,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7669 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,Z7833,(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R Z4963 u120 120),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2028 u104 104),Z6010,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3095 u52 52),(R Z7002 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4314 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R Z5180 u120 120),Z1129,Z1129⟩,⟨Z2240,Z6232,Z2240,Z2240⟩,⟨(R u127 Z3263 127),Z7158,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4630,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1470,(R (R Z5561 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,Z7423,Z3500,Z3500⟩⟩,⟨⟨Z689,Z4800,Z689,Z689⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5823,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6817,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3703,(R Z7698 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4004,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5009 u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2109,Z6079,Z2109,Z2109⟩,⟨(R u127 Z3165 127),Z7048,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,(R (R Z4392 u26 26) u90 90),Z366,Z366⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u100 Z2273 100),Z6310,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨Z580,(R (R Z4662 u106 106) u120 120),Z580,Z580⟩,⟨Z1516,(R (R Z5577 u26 26) u90 90),Z1516,Z1516⟩,⟨(R Z2502 u104 104),Z6659,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3559,Z7577,Z3559,Z3559⟩⟩,⟨⟨Z713,(R (R (R Z4824 u26 26) u90 90) u124 124),Z713,Z713⟩,⟨(R u100 Z1848 100),(R Z5839 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u24 Z2863 24),Z6834,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3737,(R Z7741 u104 104),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30851 ok30851)
