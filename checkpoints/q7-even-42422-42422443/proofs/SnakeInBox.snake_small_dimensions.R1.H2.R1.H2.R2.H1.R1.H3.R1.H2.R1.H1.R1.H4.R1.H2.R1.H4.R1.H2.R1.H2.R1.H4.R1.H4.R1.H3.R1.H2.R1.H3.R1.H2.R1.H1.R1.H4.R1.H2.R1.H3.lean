import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666875920) (lf 57349) (lf 57349)) (node (lf 102816082649227) (lf 119852807913496) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 1135043453861691470) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 15570108476) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 1135006073083625524) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 1134992876326518812) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 990873288258060308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606910172)) (node (node (lf 98966516703378) (lf 837755296490422288) (lf 98966516703378) (lf 98966516703378)) (node (lf 136352328261814) (lf 981880382318870574) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 778255) (lf 85768349646872) (lf 778255) (lf 778255)) (node (lf 1459212463387459588) (lf 100061195911222) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911023) (lf 115458653700116) (lf 16040911023) (lf 16040911023)) (lf 3457359))) (node (node (node (lf 1335435) (lf 100066497314840) (lf 1335435) (lf 1335435)) (node (lf 15906218125) (lf 136347495825432) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 981902372954128470) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283625) (lf 129757136912476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537246853) (lf 105564055699520) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 810742496564248620) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861204) (lf 14966931530) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056439)) (node (node (lf 1677910037) (lf 95663954444304) (lf 1677910037) (lf 1677910037)) (node (lf 35738222026805) (lf 819754095744565300) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 93467615510536) (lf 15503777959) (lf 15503777959)) (lf 3326251)) (node (node (lf 2214830097) (lf 95662746484760) (lf 2214830097) (lf 2214830097)) (node (lf 1908935) (lf 7896071256936496496698) (lf 1908935) (lf 1908935)) (node (lf 7718199347) (lf 1044916484390223892) (lf 7718199347) (lf 7718199347)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 7516741656) (lf 2617319431) (lf 2617319431)) (node (lf 12886327468) (lf 7896017197248293535772) (lf 12886327468) (lf 12886327468)) (node (lf 118211661586583) (lf 122606687084582) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 909828284765143096) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971768328) (lf 136350381572180) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 864785692898099244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034785)) (node (node (lf 14698127515) (lf 864793387331960848) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 9298023803242437673012) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091)) (lf 3473719)) (node (node (lf 1466531) (lf 1116991671687872536) (lf 1466531) (lf 1466531)) (node (lf 14698504331) (lf 1135009369001033786) (lf 14698504331) (lf 14698504331)) (node (lf 66528305913909) (lf 111061815083046) (lf 66528305913909) (lf 66528305913909)) (lf 3309933))) (node (node (node (lf 1140924423) (lf 810742501865848876) (lf 1140924423) (lf 1140924423)) (node (lf 102816619585683) (lf 9297996768450533867548) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967193) (lf 1004413776973873164) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419804) (lf 990900775847247932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 94560952975376) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 94565516967980) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 121506572230797) (lf 1117010363385823248) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 9298140896832749518900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484331) (lf 108861046964236) (lf 16980484331) (lf 16980484331)) (lf 3178821)) (node (node (lf 7046750217) (lf 1116994970222805016) (lf 7046750217) (lf 7046750217)) (node (lf 15906611397) (lf 1116998268757999680) (lf 15906611397) (lf 15906611397)) (node (lf 9298276040563618513076) (lf 127555295051826) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3449251)))) (node (node (node (node (lf 90119) (lf 105564055535632) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 138546787287064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981902380672499858) (lf 1117010363385823316) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 115461874925636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944059559947) (lf 981884785264377910) (lf 15944059559947) (lf 15944059559947)) (node (lf 93091568025198314593337364) (lf 981870488190664732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 14966636582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056879)) (node (node (lf 1237015) (lf 85768349646864) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 1135002771931168814) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (lf 3408159)) (node (node (lf 1319055) (lf 810742494416699416) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 981884780365381686) (lf 1876165) (lf 1876165)) (node (lf 13577380161132323242088) (lf 134150351650836) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 10939383832) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 6862963500321660567580) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241820693) (lf 1117010363385905238) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284712) (lf 134156257230956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1171471) (lf 10939433038) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 9297969755648862617644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853149) (lf 14967079004) (lf 14832853149) (lf 14832853149)) (lf 2023663)) (node (node (lf 3825475609) (lf 98961281417232) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 837768492375031860) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584161893) (lf 107761266884616) (lf 7584161893) (lf 7584161893)) (lf 3408175)) (node (node (lf 4362346521) (lf 95665028186136) (lf 4362346521) (lf 4362346521)) (node (lf 1613961) (lf 9298023806540972556346) (lf 1613961) (lf 1613961)) (node (lf 16443662515) (lf 8707745989688981749780) (lf 16443662515) (lf 16443662515)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 4765048839) (lf 4765048839)) (node (lf 1573036) (lf 9150395794262824747036) (lf 1573036) (lf 1573036)) (node (lf 1108007568553951382) (lf 14966390792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 7748515317645549535288) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 1117010366271782998) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 94564443078700) (lf 1515577) (lf 1515577)) (node (lf 942187) (lf 1099000915765919782) (lf 942187) (lf 942187)) (lf 8657838145)) (node (node (lf 14698111115) (lf 105559559241744) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919687724) (lf 1116991671688085556) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16846250187) (lf 1062924286098374664) (lf 16846250187) (lf 16846250187)) (lf 3440955)) (node (node (lf 6912598055) (lf 100060793061400) (lf 6912598055) (lf 6912598055)) (node (lf 1941707) (lf 105559559356480) (lf 1941707) (lf 1941707)) (node (lf 112434676557187077582258228) (lf 134151559610406) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3441009))) (node (node (node (lf 9195012228) (lf 1116987273641295907) (lf 9195012228) (lf 9195012228)) (node (lf 8929061901273753084066) (lf 864776896805077020) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956256280) (lf 14966489108) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 114852565098911132447113276) (lf 1098999263142838332) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 46731190542357) (lf 102258473893904) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119897) (lf 6715425586424339398702) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990819) (lf 990899676537126980) (lf 1990819) (lf 1990819)) (lf 3375377)) (node (node (lf 121506572181645) (lf 136347495694352) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559289) (lf 1116991671688364084) (lf 17248559289) (lf 17248559289)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573)) (lf 3293509)) (node (node (lf 1333122668064718856) (lf 963875879145439256) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 61028197556295) (lf 9298276011418640646208) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982748852) (lf 108863999754296) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 10939531280) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 1117010363385823256) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820755) (lf 1117012562409111636) (lf 6241820755) (lf 6241820755)) (node (lf 8121131113) (lf 134153572876356) (lf 8121131113) (lf 8121131113))) (node (node (lf 9887580933094851559428) (lf 1135007172595253302) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702591025301) (lf 1134992876326617116) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332555816989) (lf 12348809272) (lf 53332555816989) (lf 53332555816989)) (lf 974959)) (node (node (lf 5838675991) (lf 819749693805658128) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 1116988373153349678) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463)) (lf 3522847)) (node (node (lf 1564827) (lf 94563637493784) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 1135007169977679926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657395039200706664) (lf 801722101559345172) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277145))) (node (node (node (lf 4630683653) (lf 13086916632) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 774704904257503260) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045637) (lf 119854284406874) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315186360) (lf 990883183661121574) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301985295) (lf 136350381572174) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 9150404810258172526636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 15838576735) (lf 1826911) (lf 1826911)) (lf 1958079)) (node (node (lf 1946378259) (lf 1116991671687872528) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 837768494254080052) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712016101) (lf 127552476479496) (lf 16712016101) (lf 16712016101)) (lf 3522863)) (node (node (lf 6510092321) (lf 837768490630152216) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 981886979388637242) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 9003001981259928535060) (lf 16846315699) (lf 16846315699)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 864780749122306076) (lf 13355786375) (lf 13355786375)) (node (lf 92484965266054652776169490) (lf 819740900531290140) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120885333) (lf 909801897895477256) (lf 8120885333) (lf 8120885333)) (node (lf 2072701) (lf 9002920936257845018680) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 10939662432) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 94564443127852) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (lf 141304157634752)) (node (node (lf 33537050976269) (lf 136347495546896) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 98962489638964) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613)) (lf 3350935)) (node (node (lf 127005338427527) (lf 100063074762776) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832722061) (lf 105559559405632) (lf 14832722061) (lf 14832722061)) (node (lf 139104933028083) (lf 111062083518506) (lf 139104933028083) (lf 139104933028083)) (lf 3539313))) (node (node (node (lf 5033271307) (lf 95668451147822) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 85767544750108) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 828743701672427540) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 9003002007648207601732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980840616371656237074) (lf 117653515730960) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639513) (lf 9150395804158429397038) (lf 8120639513) (lf 8120639513)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 990879889489084556) (lf 774704900767711256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 837769591886659638) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999)) (lf 3227975)) (node (node (lf 90068884532267570048622626) (lf 1135012667535654936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12322920488879339913230) (lf 136347495596110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986798647) (lf 127555697705016) (lf 7986798647) (lf 7986798647)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 89620666875928) (lf 1138823) (lf 1138823)) (node (lf 1351139265865949196) (lf 1135026961187029016) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51132995625029) (lf 138546787385428) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 127556905664586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 95118293049483) (lf 102265521045562) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098979476296319124) (lf 6715425585324827770924) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057749) (lf 14966882372) (lf 68725987057749) (lf 68725987057749)) (lf 2105591)) (node (node (lf 12282159239) (lf 1116987273641295888) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 819754093462863924) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 666607515668217864) (lf 16040911047) (lf 16040911047)) (lf 3506473)) (node (node (lf 1826967) (lf 94565516541976) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 1135007169977778230) (lf 14430036103) (lf 14430036103)) (node (lf 7852679219) (lf 7748461254658811691028) (lf 7852679219) (lf 7852679219)) (lf 3178845))) (node (node (node (lf 13221601413) (lf 10939531288) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 6862999529118679597084) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 136347495825504) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9002839868166017318962) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 119857706909780) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 9150422824656682041388) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 1004396186532397094) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 6107389979) (lf 100061195714576) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 7896071253637961613364) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763)) (lf 3326259)) (node (node (lf 352291) (lf 963869282075574296) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 963872581281824826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 101166210285606) (lf 68727597867123) (lf 68727597867123)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 981874339434151964) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 7896044218846057807900) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120885273) (lf 9396019212) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366109) (lf 9003074058645175894072) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 136350381572208) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 963864884700430380) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 122610311200828) (lf 1925351) (lf 1925351)) (lf 3260675)) (node (node (lf 85837127663781805736280084) (lf 7516880912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 963869282746941492) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 97865930522636) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729)) (node (node (lf 1035923583015338118) (lf 102260219002904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613965) (lf 963875879816708160) (lf 1613965) (lf 1613965)) (node (lf 139104933028021) (lf 101167015591986) (lf 139104933028021) (lf 139104933028021)) (lf 3342709))) (node (node (node (lf 11476770955) (lf 98961281540148) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834773) (lf 981870486714220572) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 1004410478975811604) (lf 138003542139091) (lf 138003542139091)) (lf 139104664527069)) (node (node (lf 99516339626131) (lf 136347495104528) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184565) (lf 864786792409727022) (lf 136902151184565) (lf 136902151184565)) (node (lf 15906709733) (lf 1099000917913403462) (lf 15906709733) (lf 15906709733)) (lf 3375385)) (node (node (lf 778273) (lf 864776894657298456) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 864791190456238134) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991)) (lf 3195211)) (node (node (lf 96218878664843) (lf 7516831768) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222141603906) (lf 119853210615886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 13288128572) (lf 16712130791) (lf 16712130791)) (lf 3473791))))) (node (node (node (node (node (lf 90117) (lf 98966985670672) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 6443139096) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 981902372551442516) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 15838576700) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 1135006070465912884) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 963856088607408156) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 1004423673115541524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1139548161054703836)) (node (node (lf 98966046916740) (lf 864776894657298448) (lf 98966046916740) (lf 98966046916740)) (node (lf 136352328261812) (lf 95663954755630) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099008067021611204) (lf 1099000918181838922) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 85769423388696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 100062001217590) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407344877742) (lf 120956211920916) (lf 131407344877742) (lf 131407344877742)) (lf 3490127))) (node (node (node (lf 1335443) (lf 102265520603160) (lf 1335443) (lf 1335443)) (node (lf 129753983303820) (lf 138546787516440) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158293) (lf 981902374027870294) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 134155183489116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11610988677) (lf 105564055797824) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 8043591158634331406380) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839366271999406669852) (lf 14093639762) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2056431)) (node (node (lf 2214797333) (lf 1116988373152940048) (lf 2214797333) (lf 2214797333)) (node (lf 35738222026797) (lf 9150404814656219037748) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076870068535266164902) (lf 97865662087176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375405)) (node (node (lf 4362346525) (lf 95663149137944) (lf 4362346525) (lf 4362346525)) (node (lf 1630345) (lf 864793389479493690) (lf 1630345) (lf 1630345)) (node (lf 16577896691) (lf 1098959680723976212) (lf 16577896691) (lf 16577896691)) (lf 3408225))) (node (node (node (lf 4764803079) (lf 136350381572120) (lf 4764803079) (lf 4764803079)) (node (lf 1425580) (lf 8043591149838238384156) (lf 1425580) (lf 1425580)) (node (lf 135804116164759) (lf 666607518017028104) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 945857082320977976) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 136352529055828) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (lf 8658034753)) (node (node (lf 12550627475) (lf 102260219002896) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 98961684283444) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059)) (lf 3522871)) (node (node (lf 1368103) (lf 1135006070465789976) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1135009369001164858) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329300533) (lf 120957419880486) (lf 68727329300533) (lf 68727329300533)) (lf 3285391))) (node (node (node (lf 1140924421) (lf 837764099630121004) (lf 1140924421) (lf 1140924421)) (node (lf 133603213631667) (lf 864776895999770652) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956272724) (lf 1004418175020449804) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658419772) (lf 990907372917112892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944596496403) (lf 95660598820880) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023605) (lf 1116987273641721900) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925315) (lf 1004413780731969604) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 88521223348365) (lf 119853210615824) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 98963563479092) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127639725) (lf 115458116829196) (lf 139104127639725) (lf 139104127639725)) (lf 3195205)) (node (node (lf 7046897673) (lf 1135009369000722456) (lf 7046897673) (lf 7046897673)) (node (lf 14832672909) (lf 1135012667535917120) (lf 14832672909) (lf 14832672909)) (node (lf 1135043461982863540) (lf 134152364916786) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 10939383824) (lf 155655) (lf 155655)) (node (lf 8633913990596238000266) (lf 981902372551442456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089988771729391762) (lf 1135024762163740756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 120959433146436) (lf 2039929) (lf 2039929))) (node (node (lf 24740152582155) (lf 100066497658934) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716973740181) (lf 9298140883638609985564) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 14966669354) (lf 1810525) (lf 1810525)) (lf 1056863)) (node (node (lf 1677910035) (lf 1116978477548142608) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 963865984212058158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 1099000919389798492) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 1826977) (lf 819749693805658136) (lf 1826977) (lf 1826977)) (node (lf 1613957) (lf 100062001266742) (lf 1613957) (lf 1613957)) (node (lf 1657386792662171752) (lf 6567788569145960087572) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293523))) (node (node (node (lf 4630585349) (lf 5637431320) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 7084324429206577840156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852433477) (lf 1135024762163822678) (lf 7852433477) (lf 7852433477)) (node (lf 9445854497302812360888) (lf 6567806593440074252326) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140973575) (lf 119857706909774) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 7084369473998944649260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 15570108511) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 3825410057) (lf 98961684070416) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 7896044232040197341236) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121098345) (lf 111059801817096) (lf 8121098345) (lf 8121098345)) (lf 3440943)) (node (node (lf 6509830169) (lf 1116988373152940056) (lf 6509830169) (lf 6509830169)) (node (lf 15637979273) (lf 102261024473146) (lf 15637979273) (lf 15637979273)) (node (lf 16577880275) (lf 9002893894868871446548) (lf 16577880275) (lf 16577880275)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 810737553593761820) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9297969746852769595420) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1004393985495842824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 8117450199120411656248) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 1135024764781297750) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558581) (lf 1116987273641574444) (lf 35737953558581) (lf 35737953558581)) (node (lf 942115) (lf 122607492366386) (lf 942115) (lf 942115)) (lf 17249050873)) (node (node (lf 14698373275) (lf 1116998268757737488) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1135006070466002996) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 1098953083654209544) (lf 16846250155) (lf 16846250155)) (lf 3506491)) (node (node (lf 88859811120685952352403462) (lf 100061195714584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663117) (lf 1116998268757852224) (lf 1663117) (lf 1663117)) (node (lf 112434528969722038816768052) (lf 101166478721066) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 1116987273641484332) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 864776897878818844) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 747678908379611156) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7453376426261984362564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801155093) (lf 105557411430416) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 810743595673223214) (lf 4362543129) (lf 4362543129)) (node (lf 8929278100447367282850) (lf 1044942872669577284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408145)) (node (node (lf 720662262378037388) (lf 138546787385360) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 1135006070466281524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909)) (lf 3342661)) (node (node (lf 162734700691464) (lf 105559559241752) (lf 162734700691464) (lf 162734700691464)) (node (lf 43435743043599) (lf 117653516222542) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 111063023042616) (lf 2023543) (lf 2023543)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 10939662352) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 1135024762163740696) (lf 59927477723179) (lf 59927477723179)) (node (lf 5704933445) (lf 1135026961187029076) (lf 5704933445) (lf 5704933445)) (node (lf 8121131065) (lf 111063962566726) (lf 8121131065) (lf 8121131065))) (node (node (lf 9887652997286160605194) (lf 864793393975787578) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101167217918100) (lf 1134992876326748188) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718605909) (lf 14966784056) (lf 68725718605909) (lf 68725718605909)) (lf 909407)) (node (node (lf 5838921751) (lf 864785690750451728) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1135002771931267118) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 630578718649188360) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 1826971) (lf 963864884028997656) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 963870382258569270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 117658683621400) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 9297933718055750565916) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 1117012562409160794) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410180968632) (lf 7453313361573549899818) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11745222795) (lf 138549404860494) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 9297978762848117375020) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 15839518828) (lf 794719) (lf 794719)) (lf 9445859000902036996286)) (node (node (lf 3959660571) (lf 1135006070465789968) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9150422829054728552500) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355080093924) (lf 129751499767816) (lf 136355080093924) (lf 136355080093924)) (lf 3162419)) (node (node (lf 12953329821) (lf 864790088797028376) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 102261024522298) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 9003074038853966594068) (lf 16309182643) (lf 16309182643)) (lf 3260771))) (node (node (node (lf 11208351879) (lf 89620667285532) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167513) (lf 1004418174752014344) (lf 5839167513) (lf 5839167513)) (node (lf 68727732084845) (lf 8117513249515194957880) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 136350381572192) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 94565516869676) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 122608700391484) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 51129237020685) (lf 117653516222480) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 98963563380788) (lf 1581247) (lf 1581247)) (node (lf 62129722712109) (lf 7231790286609372577804) (lf 62129722712109) (lf 62129722712109)) (lf 3375425)) (node (node (lf 127005875298439) (lf 1116992771199516696) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906463885) (lf 105560633147456) (lf 15906463885) (lf 15906463885)) (node (lf 136905641320629) (lf 120957688315946) (lf 136905641320629) (lf 136905641320629)) (lf 3178869))) (node (node (node (lf 5033517067) (lf 819754099167117364) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 85768350056476) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 1004403881905946644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 9003074065242245660740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840614172431630340) (lf 119852807421968) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 9297969756748374245422) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852630117) (lf 1004413780866187334) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 990878240020267148) (lf 810733698323546136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 837769592691966006) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 91269397528596) (lf 7584211051) (lf 7584211051)) (lf 3260743)) (node (node (lf 90068884478223274941366282) (lf 5637783576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 138546787287118) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 94568939094040) (lf 1204359) (lf 1204359)) (node (lf 11611234445) (lf 7516979224) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 136347495825492) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 120960372670546) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246859) (lf 1116994973108994106) (lf 10537246859) (lf 10537246859)) (node (lf 134152566751380) (lf 6862999537914772619308) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555767837) (lf 13288333382) (lf 53332555767837) (lf 53332555767837)) (lf 2105583)) (node (node (lf 14429642887) (lf 1135001672419213328) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 819754093865517108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 8117233999950018412552) (lf 16040911015) (lf 16040911015)) (lf 3162411)) (node (node (lf 8191210140627507527822) (lf 1116987273641295896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503777927) (lf 1116992771199991862) (lf 15503777927) (lf 15503777927)) (node (lf 7986896979) (lf 8707691946493453205524) (lf 7986896979) (lf 7986896979)) (lf 3244381))) (node (node (node (lf 13221666949) (lf 13087014936) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 7084360458003596869660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 138546787516512) (lf 5839151175) (lf 5839151175)) (node (lf 8255135803) (lf 990889780730888242) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224988445433233416) (lf 10939531348) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 864785692092792876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 801731999512805414) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 10537361555) (lf 100062001020944) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 864790090944610356) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 8560054936911655288840) (lf 7181262891) (lf 7181262891)) (lf 3424565)) (node (node (lf 417827) (lf 981883680853491736) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 981886979791339578) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329415221) (lf 11140562982) (lf 68727329415221) (lf 68727329415221)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 89620667432988) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 837755299040804892) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967253) (lf 14966423564) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366077) (lf 945863679390810172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 138549404860528) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 9150548925446248644652) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 129757338239036) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 136347495596048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 963869283820683316) (lf 1581121) (lf 1581121)) (node (lf 110016824881924623630630956) (lf 101164465455116) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506497)) (node (node (lf 1035927981061849222) (lf 963872580610506776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1941725) (lf 981890278326222912) (lf 1941725) (lf 1941725)) (node (lf 136905641205941) (lf 11945869362) (lf 136905641205941) (lf 136905641205941)) (lf 3252619))) (node (node (node (lf 11476787339) (lf 98966986031156) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 85768350105628) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345131228)) (node (node (lf 99516339626117) (lf 138546786795536) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 95663149400110) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443580645) (lf 1004418179181199434) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 221199) (lf 85767544340504) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 864791191529979958) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 9932603412) (lf 7449927727) (lf 7449927727)) (lf 3244363)) (node (node (lf 129204361732267) (lf 136347495546904) (lf 129204361732267) (lf 129204361732267)) (node (lf 102157552558725185994768402) (lf 7516979278) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 13556596796) (lf 16712130775) (lf 16712130775)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 100066497314832) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 7516880920) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 117654187327572) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 16375513148) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 837769597188259894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 9150548916650155622428) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 1044916484390510612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609204256988)) (node (node (lf 810733704834072708) (lf 85767544340496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 95665028497454) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 990907373118521426) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 1319067) (lf 1116978477548142616) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1116992771199713334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084186217) (lf 127553281785876) (lf 70926084186217) (lf 70926084186217)) (lf 3162451))) (node (node (node (lf 7158066364012550996100) (lf 105557411520536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1135043453861691416) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 9298140915524447191126) (lf 6241820741) (lf 6241820741)) (node (lf 136905641238713) (lf 129757942218856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611119757) (lf 105564055928896) (lf 11611119757) (lf 11611119757)) (node (lf 65424767508503) (lf 810742497369554988) (lf 65424767508503) (lf 65424767508503)) (node (lf 12839492372788973043740) (lf 14966997074) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2056415)) (node (node (lf 1677893641) (lf 819754091852234768) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026781) (lf 9297978767246163886132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908841) (lf 101164197019656) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 6509830173) (lf 963865983540641816) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 864793390553235514) (lf 15637995657) (lf 15637995657)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 136352529055768) (lf 4764852231) (lf 4764852231)) (node (lf 12886327468) (lf 810733701276532764) (lf 12886327468) (lf 12886327468)) (node (lf 1108007568553951430) (lf 1004384089891045384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 990893079265771576) (lf 16846315739) (lf 16846315739))) (node (node (lf 1543675923) (lf 117658683703382) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (lf 8657969249)) (node (node (lf 14698111123) (lf 1135009369000722448) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 981883680853704756) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943819) (lf 882780298319200264) (lf 16040943819) (lf 16040943819)) (lf 3359035)) (node (node (lf 3691372583) (lf 837769590141796376) (lf 3691372583) (lf 3691372583)) (node (lf 1663173) (lf 9298276008120105762874) (lf 1663173) (lf 1663173)) (node (lf 68727329169461) (lf 127554489745446) (lf 68727329169461) (lf 68727329169461)) (lf 3375473))) (node (node (node (lf 1677860873) (lf 94568939372588) (lf 1677860873) (lf 1677860873)) (node (lf 133603213598867) (lf 7896071240443822080028) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054145634328) (lf 1004423672578670604) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672658288700) (lf 1098993765584617532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496389) (lf 98959536357392) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639449) (lf 1135001672419639340) (lf 3825639449) (lf 3825639449)) (node (lf 1925283) (lf 945863680263340100) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 121506840682645) (lf 1135026961187029008) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 1116991671688233012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726061) (lf 120955675049996) (lf 15906726061) (lf 15906726061)) (lf 3227973)) (node (node (lf 162731479318536) (lf 105558351282200) (lf 162731479318536) (lf 162731479318536)) (node (lf 15906414733) (lf 1116998268758130752) (lf 15906414733) (lf 15906414733)) (node (lf 1117027414004498612) (lf 12348522552) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 10939432976) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 117654187327512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 119853210615892) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147509) (lf 127556503011396) (lf 8121147509) (lf 8121147509))) (node (node (lf 24740152582149) (lf 100066497790006) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702591025331) (lf 85769423945756) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555817045) (lf 14966734898) (lf 53332555817045) (lf 53332555817045)) (lf 1007727)) (node (node (lf 1677910023) (lf 1134992876326060048) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 9150548926545760272430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 5460866824533992112136) (lf 7449927719) (lf 7449927719)) (lf 3473695)) (node (node (lf 1269911) (lf 864785690750451736) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 100063075008566) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723052) (lf 8560036929110215540756) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 10939432984) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 774704903452196892) (lf 11745452199) (lf 11745452199)) (node (lf 5704818709) (lf 1117010363386036310) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 8117333095634495160358) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 10939531342) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 819749695819005996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 15571083368) (lf 16980353181) (lf 16980353181)) (lf 2023615)) (node (node (lf 84626873552489231146975240) (lf 963869282075574288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860085) (lf 8043618184630142189620) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044900) (lf 115457848393736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457327)) (node (node (lf 4362346513) (lf 1135002771930857496) (lf 4362346513) (lf 4362346513)) (node (lf 1908873) (lf 1135009369000886330) (lf 1908873) (lf 1908873)) (node (lf 16577880243) (lf 8117513229723985657876) (lf 16577880243) (lf 16577880243)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 32439284441139) (lf 7084369465202851627036) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 1004403881100640264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8707746009480191049784) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 119857706958938) (lf 5570453523) (lf 5570453523)) (node (lf 3825655861) (lf 963864884029325356) (lf 3825655861) (lf 3825655861)) (node (lf 106994141370981130044981282) (lf 882803389875388466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050817)) (node (node (lf 8043618171440365453450) (lf 1135012667535654928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 963869282075836468) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 8707745983091911983112) (lf 15772246187) (lf 15772246187)) (lf 3522875)) (node (node (lf 100617059360903) (lf 963870381587218456) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 963875879145603136) (lf 14832722117) (lf 14832722117)) (node (lf 112434676543674628493180980) (lf 11408998442) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3482023))) (node (node (node (lf 1812045835) (lf 1135001675037114412) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 9150449837458353291292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 8117513256112264724548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801187861) (lf 5234688016) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705081) (lf 810743596075876398) (lf 8120705081) (lf 8120705081)) (node (lf 7315726437) (lf 1062957271447494724) (lf 7315726437) (lf 7315726437)) (lf 3440913)) (node (node (lf 8117288054694580748428) (lf 136347495825424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 9298276004821570879540) (lf 565315) (lf 565315)) (node (lf 16980484269) (lf 828739301277106188) (lf 16980484269) (lf 16980484269)) (lf 3162439)) (node (node (lf 1400875) (lf 105560632983576) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 6443139150) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147479) (lf 115461069619256) (lf 8121147479) (lf 8121147479)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 136350381572112) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 119853210615832) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852433491) (lf 7516979284) (lf 7852433491) (lf 7852433491)) (node (lf 8658034793) (lf 120959567364166) (lf 8658034793) (lf 8658034793))) (node (node (lf 9887652997285959254020) (lf 102265520767034) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134152768102578) (lf 9298275991627431346204) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398294557) (lf 1826876) (lf 51133398294557) (lf 51133398294557)) (lf 115457138689183988937637950)) (node (node (lf 12282159251) (lf 94563637493776) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1116988373153480750) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 8117197971152999383048) (lf 15638257863) (lf 15638257863)) (lf 3424553)) (node (node (lf 1237135) (lf 981879282806915096) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 100063075106870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986913395) (lf 828743699323617300) (lf 7986913395) (lf 7986913395)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 117660831105048) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 783712102706954268) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 1135026961187078234) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 8117396148228301717546) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 117658683621460) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 7084387488397454164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 16375513183) (lf 778331) (lf 778331)) (lf 2105473)) (node (node (lf 6107144219) (lf 864791188308672528) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 9297996781644673400884) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925227) (lf 134149546344456) (lf 1925227) (lf 1925227)) (lf 3277107)) (node (node (lf 12886220956) (lf 98961281417240) (lf 12886220956) (lf 12886220956)) (node (lf 50033081278475) (lf 102262098264122) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224480056519836713138) (lf 93469628776486) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 89620667334684) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 837755297832845340) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120967255) (lf 1044909887320743944) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084829) (lf 9002956965054864048184) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14161191059) (lf 136352529055840) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 1116987273641623596) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 122609103093820) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 51131384569877) (lf 119852807913488) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 1116991671688134708) (lf 1564859) (lf 1564859)) (node (lf 62129722662957) (lf 91268860657676) (lf 62129722662957) (lf 62129722662957)) (lf 3408193)) (node (node (lf 819750800901554310) (lf 1135007169977434136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810629) (lf 1116998268757901376) (lf 1810629) (lf 1810629)) (node (lf 139104664576181) (lf 127554758180906) (lf 139104664576181) (lf 139104664576181)) (lf 3277173))) (node (node (node (lf 9597722763) (lf 837768497676632116) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 1134992876326469660) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 122605479100436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 9003002015344788996178) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980840616371454885892) (lf 6442647568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614297269) (lf 819750796135940142) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 990879889489035404) (lf 819740897712504856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1614019) (lf 864791189248278582) (lf 1614019) (lf 1614019)) (node (lf 7584211047) (lf 93468420816916) (lf 7584211047) (lf 7584211047)) (lf 3342663)) (node (node (lf 90068884532266470469812234) (lf 117653516173336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 117654187327566) (lf 50033618231379) (lf 50033618231379)) (node (lf 113038991888536552793096246) (lf 134152767569976) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 95668450738200) (lf 1335431) (lf 1335431)) (node (lf 15906218155) (lf 136347495694360) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 138546787516500) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554745) (lf 134154512400466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11610988683) (lf 1135009371618508858) (lf 11610988683) (lf 11610988683)) (node (lf 134152768102548) (lf 7084360466799689891884) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057693) (lf 14966898758) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 14429905047) (lf 810743593928343568) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 7896026217641687826484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 1318945) (lf 1135001672419213336) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 9298276005921082507318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986896947) (lf 9002839851673342902292) (lf 7986896947) (lf 7986896947)) (lf 3277149))) (node (node (node (lf 882786900221427845) (lf 7516479512) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12953444525) (lf 810733700068573212) (lf 12953444525) (lf 12953444525)) (node (lf 7986667591) (lf 1135043453861691488) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 1098976173398392882) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784716) (lf 13087014996) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 10537361547) (lf 1116992771199516688) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 864790092018352180) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 801715504489578504) (lf 16040960235) (lf 16040960235)) (lf 3359031)) (node (node (lf 1368227) (lf 98962489376792) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 102262098362426) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867093) (lf 107763280150566) (lf 68727597867093) (lf 68727597867093)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 89620667564060) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816485367955) (lf 837755300114546716) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510256153) (lf 1004393985764278284) (lf 6510256153) (lf 6510256153)) (node (lf 68727329235005) (lf 990899676335603772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 1135043456478969976) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 981879283209945132) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 134155384815676) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 86322065875085) (lf 138546787287056) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 981883681256456244) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429734148749317144620) (lf 9395732492) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881)) (node (node (lf 3825524745) (lf 102261024309272) (lf 3825524745) (lf 3825524745)) (node (lf 1810573) (lf 981890279399964736) (lf 1810573) (lf 1810573)) (node (lf 139104664461493) (lf 107764085456946) (lf 139104664461493) (lf 139104664461493)) (lf 3277175))) (node (node (node (lf 13624270987) (lf 98966986162228) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 85769423847452) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 945837291984273428) (lf 138003407855819) (lf 138003407855819)) (lf 1153060609606975724)) (node (node (lf 810733704834072708) (lf 810733698323546128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 95663954706478) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443613413) (lf 990902975072010314) (lf 16443613413) (lf 16443613413)) (lf 3473689)) (node (node (lf 778267) (lf 963856087935844376) (lf 778267) (lf 778267)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3293515)) (node (node (lf 102815948431499) (lf 138546787237912) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 136347495694414) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 14093533244) (lf 16712130743) (lf 16712130743)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 102265520603152) (lf 286725) (lf 286725)) (node (lf 8633913991695816810658) (lf 136347495596056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970954113218) (lf 117655261069396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 111063828348996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 100066497511478) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136882) (lf 981870487116922908) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029609626) (lf 1099000914557960212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056891)) (node (node (lf 98966516703364) (lf 981870486713761808) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064487979) (lf 1116988373153251374) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079)) (lf 3359007)) (node (node (lf 1319063) (lf 1134992876326060056) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 963870381587464246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242088) (lf 129752305074196) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987))) (node (node (node (lf 872488965) (lf 105564055535640) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 6641602571436743295004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852499029) (lf 117655261151318) (lf 7852499029) (lf 7852499029)) (node (lf 141303956185273) (lf 134155988795496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 774704907278172292) (lf 1135012670153392192) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258007) (lf 9150395803058917769260) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353243) (lf 14764728412) (lf 16980353243) (lf 16980353243)) (lf 2056383)) (node (node (lf 3825410069) (lf 837768490630152208) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584161895) (lf 9127297032) (lf 7584161895) (lf 7584161895)) (lf 3359023)) (node (node (lf 2214797329) (lf 95663954444312) (lf 2214797329) (lf 2214797329)) (node (lf 1908933) (lf 9150449853951027707962) (lf 1908933) (lf 1908933)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 138549404860440) (lf 4764917767) (lf 4764917767)) (node (lf 1573038) (lf 810733702350274588) (lf 1573038) (lf 1573038)) (node (lf 999917328870719638) (lf 9127583752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 1098979471933276216) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 117660831187030) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 94563637772332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1004423674323501094) (lf 942181) (lf 942181)) (lf 8657969217)) (node (node (lf 12550627467) (lf 105558753935376) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 98962489589812) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 990866690986704904) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 3154436103) (lf 864791188308672536) (lf 3154436103) (lf 3154436103)) (node (lf 1810635) (lf 105558754050112) (lf 1810635) (lf 1810635)) (node (lf 112434676557187077582389332) (lf 129753513033766) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 94568939520044) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 8043645193033766928412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248285167640) (lf 9932890132) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852675792889672121417788) (lf 1044956066809086012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139004497941) (lf 100059182202896) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 121506840682637) (lf 7516979216) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526433) (lf 1135006070466150452) (lf 12953526433) (lf 12953526433)) (node (lf 16980484325) (lf 127552744914956) (lf 16980484325) (lf 16980484325)) (lf 3260741)) (node (node (lf 162734700691494) (lf 105558753935384) (lf 162734700691494) (lf 162734700691494)) (node (lf 1062970471896088716) (lf 1135012667536048192) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135041812513980596) (lf 107764488110136) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857706909712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 117655261069336) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 119854284357716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147497) (lf 129755526299716) (lf 8121147497) (lf 8121147497))) (node (node (lf 24740957921293) (lf 1116992774085738550) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573461) (lf 1116978477548699676) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057755) (lf 12348547128) (lf 68725987057755) (lf 68725987057755)) (lf 1007711)) (node (node (lf 3691192343) (lf 810742494416699408) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 95665028595758) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 1269903) (lf 94563234840600) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 1116992771199762486) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1657395039200723048) (lf 6789203541226405904404) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211609))) (node (node (node (lf 4630618117) (lf 5637693464) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 8043555121041219354652) (lf 11745452175) (lf 11745452175)) (node (lf 7852433429) (lf 9298276023513268551766) (lf 7852433429) (lf 7852433429)) (node (lf 1121531563521933496) (lf 828753594928267302) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 10939662414) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 819749696624312364) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297944732) (lf 15838576703) (lf 138553297944732) (lf 138553297944732)) (lf 1958111)) (node (node (lf 1269787) (lf 98962489376784) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 837768493180338228) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016103) (lf 120955406614536) (lf 16712016103) (lf 16712016103)) (lf 3506479)) (node (node (lf 6509830161) (lf 819754091852234776) (lf 6509830161) (lf 6509830161)) (node (lf 127556637982856) (lf 963872580610719802) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846315731) (lf 9002956945263654748180) (lf 16846315731) (lf 16846315731)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 837759151358033948) (lf 11208302727) (lf 11208302727)) (node (lf 32439150206995) (lf 819740899725983772) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510272597) (lf 882780300131205128) (lf 6510272597) (lf 6510272597)) (node (lf 9298289549712696230074) (lf 9002893914660080746552) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 119857707090010) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 981879282807242796) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 1099000916571226162) (lf 1892581) (lf 1892581)) (lf 17249018049)) (node (node (lf 1286173) (lf 6443089936) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 981883680853753908) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 9003074032256896827400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3326269)) (node (node (lf 127005875364007) (lf 100062001020952) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906463941) (lf 981890277923520576) (lf 15906463941) (lf 15906463941)) (node (lf 112434676557187076642734132) (lf 107763548586026) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3506545))) (node (node (node (lf 2885787659) (lf 95668451049518) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9298023790048298139676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 801722103908155412) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 9002956971651933814852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980732527781374738436) (lf 5637341200) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 810743596881182766) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 1099000917779185732) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 990879889489084564) (lf 1135043453861691408) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 1135037413930598572) (lf 9002839847275296391180) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211591)) (node (node (lf 32438747504683) (lf 1116998268757737496) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 7516880974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 120958627840056) (lf 8121147447) (lf 8121147447)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 138549404860432) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 119854284357656) (lf 59927477723149) (lf 59927477723149)) (node (lf 5704933397) (lf 136347495694420) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 120959835799626) (lf 8121032761) (lf 8121032761))) (node (node (lf 9887652997286160605188) (lf 102265520914490) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1098979476296319124) (lf 7084333445201925619756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605853) (lf 13154115652) (lf 68725718605853) (lf 68725718605853)) (lf 2105595)) (node (node (lf 14429642899) (lf 94564442800144) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 7084369478396991160372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (lf 3457321)) (node (node (lf 1564823) (lf 94564442800152) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 1116992771199860790) (lf 15503909063) (lf 15503909063)) (node (lf 7852679251) (lf 7231952420594004721684) (lf 7852679251) (lf 7852679251)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 119857706909720) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 6715425576528734748700) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 1135026961187209306) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 828760191998033970) (lf 8389615707) (lf 8389615707))) (node (node (lf 95667109314694) (lf 117660831105108) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 837764094328520748) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 16376389748) (lf 778327) (lf 778327)) (lf 8658067577)) (node (node (lf 6107127827) (lf 100060793061392) (lf 6107127827) (lf 6107127827)) (node (lf 35738221977629) (lf 864790090139303988) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742795) (lf 6789149491433807593480) (lf 7315742795) (lf 7315742795)) (lf 3309875)) (node (node (lf 319523) (lf 98961684070424) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 1135009369000935482) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 97867675353126) (lf 2007157) (lf 2007157)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 963859940924637212) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 837755298235498524) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510272537) (lf 1099000913752653832) (lf 6510272537) (lf 6510272537)) (node (lf 68727732084797) (lf 9003002001051137835064) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013723795) (lf 138549404860512) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1135001672419541036) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 122609640030268) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 51131384569869) (lf 6443139088) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1135006070466052148) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605)) (lf 3440961)) (node (node (lf 1035927981531652258) (lf 864793387331960856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941701) (lf 1135012667535818816) (lf 1941701) (lf 1941701)) (node (lf 139104933028069) (lf 129753781469226) (lf 139104933028069) (lf 139104933028069)) (lf 3309941))) (node (node (node (lf 10403029131) (lf 98966985883700) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 963856087936303132) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (lf 141304224653533)) (node (node (lf 83418980840616371656237060) (lf 7516389392) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136902151184567) (lf 864786791604420654) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 1044943972181205062) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 270351) (lf 837755296490422296) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 864791189650931766) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 97866467393556) (lf 7584211023) (lf 7584211023)) (lf 3162443)) (node (node (lf 102816082665643) (lf 6443089944) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 1117010363385823310) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 13153894460) (lf 16712130803) (lf 16712130803)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 98966985670680) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 138546787385368) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 1135043453861691476) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 127558113624156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95118293049477) (lf 105564055650368) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 810742496161595436) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 13556768842) (lf 68725718556701) (lf 68725718556701)) (lf 2105535)) (node (node (lf 963870385950048390) (lf 95663149137936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 819754094670823476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 2214830105) (lf 810743593928343576) (lf 2214830105) (lf 2214830105)) (node (lf 1630405) (lf 864793388674187322) (lf 1630405) (lf 1630405)) (node (lf 8255332403) (lf 882786895388966932) (lf 8255332403) (lf 8255332403)) (lf 3318163))) (node (node (node (lf 1105927) (lf 10939662360) (lf 1105927) (lf 1105927)) (node (lf 12886327468) (lf 810733700471226396) (lf 12886327468) (lf 12886327468)) (node (lf 135804116164807) (lf 1135043453861691504) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 882806686598266936) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784712) (lf 10939662420) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 8043645201829859950636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321697) (lf 122606687060006) (lf 6510321697) (lf 6510321697)) (lf 8658034801)) (node (node (lf 12550643867) (lf 1135007169977434128) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 9150449850652492824628) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 828737102253850632) (lf 16846266603) (lf 16846266603)) (lf 3424567)) (node (node (lf 1400995) (lf 98963563118616) (lf 1400995) (lf 1400995)) (node (lf 15772377291) (lf 1116994970223116346) (lf 15772377291) (lf 15772377291)) (node (lf 68727597867061) (lf 108862791794726) (lf 68727597867061) (lf 68727597867061)) (lf 3260781))) (node (node (node (lf 1122313) (lf 1116982328255512604) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 9150422815860589019164) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120868889) (lf 882782499154460684) (lf 8120868889) (lf 8120868889)) (node (lf 68726792364093) (lf 1098986069003108412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 85763786211344) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 9298140892434703007788) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 891820484734795844) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 121506572230805) (lf 117654187327504) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 9150566944242804670516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788191944845590572) (lf 107761535320076) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567)) (node (node (lf 7046897703) (lf 102262098051096) (lf 7046897703) (lf 7046897703)) (node (lf 1941645) (lf 105560633245760) (lf 1941645) (lf 1941645)) (node (lf 1135043461982863588) (lf 120958225186866) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3424633))) (node (node (node (lf 11476885643) (lf 1135006070465789987) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 1116978477548601372) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 1004418175557320724) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606975708)) (node (node (lf 85771907383428) (lf 819740897712504848) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475188) (lf 1116988373153202222) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906676933) (lf 1044946171204460618) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 188431) (lf 981870486713761816) (lf 188431) (lf 188431)) (node (lf 1459221260487139394) (lf 9298023804341949300790) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943791) (lf 111060607123476) (lf 16040943791) (lf 16040943791)) (lf 3359055)) (node (node (lf 129205167038635) (lf 117653516222488) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 138546787385422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 14764703804) (lf 16577880279) (lf 16577880279)) (lf 10938941456))))))
set_option maxRecDepth 524288 in
private def p29324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6218bc355062d076e0de81da83af06f40eb420b837e082a133c1c104cd09ae0e0826a881f0dec207440986f610220eac1bd03a9113625e844c889712f42254449897a112215fc357057d0b0e1ab82c284df07041374269838209a2136c1c104d908360df820c873b0ddc1ce440d86f61032222c4bd0889111e25e8446891312ec244448589761212241c4bb0905121e25d84869f170ddc7c54f5386f63d4a762c4bd1d893b760e08edc9d9b0d5c7664ec1837a3b027d4c0351eb203f237dc7e10df53e9e74781db0a2e0eba0ecc52103b11c2638481829f4b00c41c24fa39e520e127d0c4fb0a663e7e26d85e08e2b1f8438a473f8fc21cfa7cec1f7062d3e6e09f816a9f33172c7cbc3851f2b1da43eb4f93818e03ca7c8c22f00f608227c7c0531f0e3bd27c6c04f00b60eba7c5c05b0a420e727c4c1c10c8618f41374f87816a02cc012438586da0e127c2c415085e10ac6d24f8385d60b4c4ba440b86f6102a7c0c1a3064a3dfe09981589efb108c7364f7b834a1eb40ac87058ebe1c1273dc6430631351e73d8e091afa10747054a0d88be116c2288a0c8fbf1f843ef4d1585e20b6c17689c69a27344c68a815502ae343268acd1b02a2345268cc5170a65344e68c8d1302a6351a7bcc04f1d9d3dde11682069eeb26144f0832f13353dce6d584171cdd3dc66d88e71084239d27afc6990d4219ea079c36d006203cc7948384881716cc2054b7d96fa3d7a7b7c4bd0c060e5c225440b81be102a7b6ca0700ca256a7b5c9ef13c20c8c4cd4f69864a27827b3c3790a9a13aa7b2c0371ec7086c761431b86aa0c6a7b0c04f00d11c863a8872096fb0bac16c8b7c9ebf274c16989ee9ebb03542064f5b806a03fc7acc01b00d10806137802504023d5e0a3831c9eab013c0ed4f53897612f42034f518a3e146c35942538376094a7a7c37b01aa102a7a6c643063539ee73d84330842386a1b5c6cd06d53d2e1bd840a9e9306f428b81d69d6702b41a785790d8a3bac2c787279d661c9a7a3c0ad04550c761aa831c9e8b0d54321831c9e8704fc0b84f41836e01040e54f3f8b0215fc275438186da0e0279ec1b900de07d2795c2151e553cee1ce83ae9e73261447c808f13352c8e278838485a30b4479c8f3b162e0bbc5914f3b85aa0b7459f4f3985a227044d782d713653cde35086970c613cd635c86649e670d542d285a9063d3cc601783869e5f0d542d285a906313cb60dc807303e90e1e27a83869e5713d429c836d037201bc01781f50e360e1a3b4c79f0ed11bd63cf86f49e531dac37bc7510ded3a3e2908e8e9e4f13e428b8ef69e4b1a9c35186a1039e0b1c0ca823a9e471a9c35181d104753c8636686809e3f15e41a880ad04513c763f587ed0f8d0d8e35d834b03620cf41b14f1b8af2155c2c64f198d7a0d8278bc4b30d8a1302753c4f31d4d3c5677b86cb0d653c4e30f86270d653c4603981f28e671f943994f0f9bce07746de4f0d9c1e13cc7084f0b81be103a155c34f055518ce31987629dcb0d2c7724f0980560e0a0ecc1bd00b608d40ec4f07855e3a3a782c44f08ae2822781c7f70e4d3c063d18eff8fda1bfa77ec5ef1dc53bee2c78ef99d661dfa77bc63f0c7a13aa77ac1bd03b13a3e0de8e8e9de70d4c1b54ef189f618942994eef8c8212ac3404eed8af2163a775c579038a08aa774c4b303623b94260875b0f531eac3d44ee78d9e18f42e8867c9dcb06c41b24ee3869e07142bc822b02fe0ab2770c63b02720c2a76fc4bb06aa19343594edd8b66037c13541758b4613ac2fc85e482e705cc0c281749daf133476b855e8dc3143c02483948c671f9c370462f8c661a643174edb8cb2157a76cc6d50ec13b5e3dd87e50f5d3b56053815d02c6066a769c3830abe3b463b287bd8fb61ef2765c65b0b991c6e765871a9d9f00d403446db8db61f542e64ecd8c0e047416147778eee3b2e3f287609d9316c4326826c9d8f108c06480f49d8b181c08e8448820f186c31086b28203041c00a81009d8701e40534ec18a2e0ad402b81da9d7f14dc2af4ebd8c960c6275dc4eb0b0616943594eb980f208b41044eb781a2033c0cd46858426374a341c6830d2e1a12744c1c1051e3a2274fce9f0e353ad634a858f0fea3ace3fb87c48edb1f943bb46d58daa1db2758c0d302053abe3f2871a9d5b084c6fb4eab803e04123dcc76f0ef1001e00380030a7207ca3c4c6db0f111b5e36b87b89d53035407f4ea78cb6157a752c01f01fd1cd636d87348edf1b5c3b74ea38ef61f6c3c346df8dbe1c7a750c02b004e357c1d38d669d3f1f943dd4e9d8d72163a3bec0d302091b7e36f877c8e271f94389471d8fb61c7274dc0c11d331e9c377c7cd0ddd3a5e08b811b00493a5608c811500493a4e320814109093a4605680be9d1f016c0ed47e98e8a1fdc3f445e986960d8a2f1c28b01a609aa174c5e909a6178a168ce8f1d220ba416889c69d233a3c5be82cf13dd3a3e17182cb05c2274a508c45d08b6113c5084e8d86522e7a745c411084a3922744c0d30b5209aa742c187031a05c2741c189031e05c2740ce811d063a147024e819d020a041398de29d0f1a7c34b813f06353a1613b8dda9d073794740cdf504f6376273fc69f0d3a014c02b819a9cfb00dc0824e7b882610946d64e799cf239ec0138d509cf7345c73cc029005a343a73bc1b106c1) (ReplayFast.packedGroup 6 0x6cc36690071e5a122c7b9c0a50ada3d0c0b88681027a18fc106822293832d945b486c5126206bc52480a51ee608f459f901102e63f5c1938b33027e1fac0fb80d3063a270476482eb16be123c3f65011847a2cfc24590109ee72da44988af1048e1b140d781b31ee640a68038f2ca04f190c340502581aa040a811c5ff0d6540862be83eea03f191c18d85ad8b5a1aca80ec57d0451406e0d98f42a03308542c650178a96083280ac64b06393dce245848f1ee605c2809c5510d01402e05685791e213f8e19f8fe29fbb3edc05e455d866615727e3c0ad01792926524893116ca402c5b68b690d8a3f1c59f8249048e3f741928b3303ee3d140a58b5f092240467f487eca01f1aa411d4fc796d224c47e386c5034213043d390070dde2bc411e8aa7011e403605e80af1691402e0d0849d0d7640245b48e77200e2cfc578823d154e0d1c2bd5009893a1aec26050078f4e1f2c37787a11e0602b42bc8eed0fc2078405f4e77867e39da7eec93116ca06847ee500589163c82186c6390619081e2a182068bd31af42f490038cce40063e187549fff07bc1864ffd81c204b25aacb5f091a2d527fdc1b11f313fe61d883ee9fef1bec3764ff59e061ba27f9c1fb0a9d3fc674a82c49fdf02c41f84f01893a15ea73bc1a3093a3e622f8c64d091115ee0d2808f1e5a3c043d3817b0dde02f22aec63902660d3424e86bb034a12cc3d087a30e8a3bfc3e1830d061605640ad86670cca39dc03785390b32031c2ae87bb1d5e1ccc3d781f304a617c42bd87b29fdb121c5a483b11f9b15dc7e647f38bd23f5405e47058e0a1fca7f5c1390c760c32380c15b0e0202f27f4c2eb13813f9e0278ef49f573eac2604fe58a2e3bd27f1c6bd0bd10fb62bb83ec9fc305042434fdf8aee0fba7eecfc71f313c060d28f009faf3b547cc4fc18d723f5c79647f78c721fdc2bc81ef0f8a3c0c3a28fc104513f6e0bf812c8d13052c32684868b2303a40ac458b8b221a242c54fd78f461e9c3e187cb1fad3f6636385e89faf199c346858c9fab1bc43ad4fd38d9217a27e8c08707620f9a780cf2d1e02056a7e7c4c10f521cba7ccc6c91f313f3605783ee9f971f2c2c74fc98266056a7dfc6c91f7d3f1e24d8b549f8b1d743e84fc38da61d827e0c17b06193efe175875e9f7b15dc2c74fbb89823ee63d487ce9f6f1dfc3744fb58afa08aa7d9c0bf1f631bcc2c747018dde1c027d7c7890ecd3eb631b84729f57199c7d3c7c30f453e767968e99017d3e662f48f8f8eb63dde3d484c08e1f1da438747218e421c427b9c14116bd3d1e032808f01813436032808f1a193c9e025804d03353c6e27c85329d373a6c7964f1983061ed2788c0bd0b1a1bce37987d09e1300cc0538efd803201a2774c4f71f313b6e27c8d189dab12645aa4ed3815e02fa3a6c74d0f593ae606f85b304d90416008801b020939de33284f30ccd08060e082009a2b00dc76a4b7d86da3b4a591c1bd1f4d1ff616d8efc8ff706f47c747f99f0a3dca3fbc6b91e351fd62798eda8fdb0d2c77447eb86aa3e723f3c02b16451f960de8f768fc30d447a347dd9a2a2df23edc1bd1e4d1f361a58f18870f0db41c347ab86da3c223cfc53b1e211e5e0df8eb884a306ec128436586960d92114c351045107c60dc81f083eb06e40fa41f3837207ca260c4b309810e3e1b7838e872b0dbc1ca42ad869e0ab20e5c1b7039508ae1a8822a87770dc41dd42a9869e0aa2113c351044d09560dd82548ebf0d2c73b436186960d821afc34b06bd0d761a5835c87070db41c1437f86da0dfa1fec37307f90e461b7839087270dbc1c943f986e60fe2200c37308010fee1b983fa88eb12d423a43ef89720fba385c75f0e151d763af875c8e9b1d7c3a647438ebe1d0a398c75f0e611bce3af86f283071eac0c147038f561c0a3c1c7ab0f051d463d587968de31eac378474f8ea21d3a373c7510dcd1ce63a88738801f1e7c007478b8f3e1e2a3e5c7cd0f951e063e687808e5b1f3439647178f9a1c5a39dc7e10e751f0e3f687ea8f2b1fb43ca47478fda1d1a392c7ed0e491ece3fb87b28dbb1fdc36e47938fee1e4a3bfc7f70efd1d163fb87448e7b1fdc39e45f58f8617d23eac7c30fa91e763e1879c8f231f0c3c8479b8fb61e6a3bdc7db0ef51b963ed86e48f1f1f9c3c747af8fca1eba369c7e50da51e163f287848d2b1fe434a47b78ffa1a523dac7fb0d291ece3fa86948beb1f742fa44cd8f6613323d8c7b109991ebe3d784cc8e231edc266470f8f6a13320c1c70f03051c3638681828e171c440c147078e16060a36ec7070305003e36e800e8db31b6400746d38da6003a37fc1a5096613043d187ed0dfe04cc0ac87eb0c7219943d087f70e8a09f4185c34d06150c361a6830c88e712d423943ed89720fb21f8c4b907e10ee61b883b8877b0dc41de43b786e20eda1ffc37307fd3e460df8f909cf70d5473d436b86a60daa7aac1bd1ea93d9e0df8f669e9b0d547a64f5d86f63d72783c5211e0d3cb60d78f169dcb1b247724f238a763cb2785c0b51e453b862d98f0a9d9307047644ebd869a3b82370c36f0dc13a4e1aa8ebc890312ac749423b86b208ea102c1bf040908260df8208840f06fc10343c3897612021bcc3790785178e0e085e285830d5c16042c586ae0b12163c357058d101e1bd8406863f0d5418f431986aa)) (q (ReplayFast.packedGroup 6 0x9b28a9c4bd21190e4e024850f07252fde256816e8f1311845fb46d98f121b62846c4612119454629b87870f121dec3b383bd00060e1a36dc6db0ecd1fd610a87f4a29f12ec5408c13092230628a6c4bb0107020c2a68378a29716a413651498ca212ba8a3c019014d45168008662a28312ec8a05143897a12ec8904a198d4a1a74340497f92fe450c50a849d1431450e2488497143d45065008a03092225ea89fc5a90bcd4076058901ca27b0f7c340513b834a44c689884c0a27312f425d848f0932300a612c4bd0976302c2468c24a26f3ca4077478f8f1e1d8a89ac6c70aee06b47e5cfcb06c944ce3628f2d22633ee42c7435f8d8e0d7a7e5cfcb0eb144be8008664a25b4494631512b81aa103a894c5430add449e15782faa24b12f425d91229ea7169c7a9512381aa1022890c37b1dc1447e540911d891e29e286dc64d02960c72845c33f0666275a4bfc97f2116260286cd0db21b1446e28b9112a1ef01c487b47478e8e0c2a3c5cd2304fa345a39bc78b0e6d446632083c2a0e308b4838511789b6076a88ac4d91de93b1e1168ef481970dcc065806d0da50eee03885370775108e142842302a21f5c37a8ec69e7b14e410a8f3ca2270abc0ed51118c8619f2887c6a10d3244362ee867ca2170204041831ca21307f40a3831688ef11dc7ae51078d921302882c0cd0b420ffa881c679220313f42f34255801a095287fc5390abd1f8e3ae87e28f7f1f543df4739898e0e12388c2550e721c4287ec6c306c943ee26890f989c2177a765c333173d108e21185971d951fd629c87f4a1ef11b41de50f58b4e3d2a879c5a709d543c6270820c8c6718cc1c2471b8e360e0a4e2c9d705a62712383c73f0e0d43be06686d2a1db034c1374b8f85a62e3a875c4fd0cf2177a2f0c4e10bc143a600890e78036040a872c35506ae0d640ea801b04de136c0eb50e38a9a020c10650e18a721eba86fc27105f5172e277827d0b9543763c48772a1b71164230895ea1b3258447c845712d1435e47382d711d5172e2cc85caa1ab10ec60450d38a120e3a868c0730a760ef2867c07101294336192833f176d432e0b6815314f5172e308842f0b9543262d385de97cb037c2d9826e96f72f9416e8b7aa17f0d541ac90be96ff2dfc16c89f0a18f0c9459a50c580de0252861c1691cf9430651d8a39064e292a85fc079040942f62848043072942ee2d080cd07f926ee4de89bb091e270a85cc4ad0d0142de2cc85ca847f0d641a9823ea16b0b4c59b50b386b20d4c12350b18b4e3d72857c35706a60bea856c04f03a942ae1a686390f651fce0d687f2a153101422645ad8b6216b2810c6390ccd402605890209f4f123c31b86bb034a40241a28fa6a14f052c3268484a14b3f541b250a3826618e418550a18ada1a0284fc605058d427635d848f09812d7e0d78b5ea13717cc08982aca1331cfc3a45097849616dc14d4c2f88c2115c61750959d2a009412c82c2a12715dc2c64d9b8bde0b7430c4d439a8604946cd5091892e125460c508f85ba043c2f782aca11b116422f8c04945f28bc56f8491146528be247849d145d3ef62958fbca117123c4c350898c6e3eaa843c13b02d5421606e80d90335420e0b88f43027a082a840c03501fd41fe0d483390d7a0b841b0507d86aa04fc0cd507b827e0c7283cc141077e121a83bcf950b8d411e0899046a0eb09c48298e80a0e700ec08147558e8e1d52838c54304113f4e0d88fd2a0df04fc7a64a498f662922836c6b9035e1264814506b83421b1424d9028a0d3402474cce990179419e0fb831c8e6b1b140d78734954f2a9c05e50658066029a831c70720c31bec096505ba0b60514133505b9dba416c134505f834a402282ec6370ccd40de81b8158a0b716c424247818f021e9a82cc0a51e85415e1268ebca0ab0934185505381a6099a828c11d0895413e24c8fc09f4f3e9c332504d8e861eda7d5c6bb1f55412e7d384c0a09304fc0b750478be60aaa822c3c10292121a821c6b90342155c820c08f1e213fde7fb812ca07f044c2f98f18a07b09b4161503b9f6e02fa81cc70502b540de381874a9f83155c7e0503583c6163a819c0371d8540c63828664a05f00dc05346ff893a1bfa816c34d0e8a1b74185810904960b0a815c13508e50a1e39d82868e3f1b9c3b5400f801e1c7a353c6a70d01407e32581ff063940661aa901ea02300d4793cf2700d1403626884e10bc904360fe810c9fdb18fc1054fe989f6179276acfd51dc92db60d38b6980ca02fa5b2c7030eb52d7e05780bc8e6b15dc0578f10821b0984012410b821a042c12987350db10c36099830c96ab04ec09e8024861b0ccc1864b49828205c259fc5a71e9d2cce0cd82b904752a9e377870c94931f142c649c1827e3d12498c9c116ca24c476a8b6d049229240d986cd154e0f7c7778b54954f122c0b8814116a924c65538b69049224c479687a70f961bbc3d087930d8a06bc5248b3f0aa2155c5b686cd095a3bbc340868316be18d431e8643166604e423a83b11692021c8064b4987ce14042f24b3f8b1a15dc5a44af18af202b43d087a71e061bbc3e58f1f203202f24e0cb6516d227045b68af1047a2cfc3628931035e29242568fe906ca1fb43ad878316aa05043208fec95e32bc41234fd78d321a843404af195e227045b68b6516d21b1449881af1492) (ReplayFast.packedGroup 6 0x3bda3cdc833106a13aa3c3c1a3035a06a446f44a588da456c252879b0f0d2326464845711a5308e6118c29166e039c4f34c2981da03a44d94c2392f228ec0758a6294832c44056896894230c841928a448fdb0c841928a408ec7284450e8a1108a630a236bc0ad1d323cb230ac6c90fd9172e2ab86b90b19166e057857707e114b62d485de8a1701e410544b18d9618a2233c1b31de5103e2bb913282db0b5c16a8a1c808f09f4646400b80163d4c207804707aa341a023c40f008e002c292816d01c20ecc1ea8c6482db315c005843b07aa31a46858047081e12f40c5819318ca05b453b815119b1103e62b80470016149423384110876122c25e818b032612c453b816d01c20ecc207846d078a3182258c411087612f420784911809119e245804700163d4c0c581930a4a318c1d980e11a1605b41d48c53024a4502207c4bd097610ec2088c02808f0f64005c525001631a462b8047071a33e2022c28d04d5002e20784b100be32646858c5709e200c41c287670f221dac37b87610daa002c21d91628017342c62b850b097a12ec1ca846708ca002c022861501de069429684910a56308a296c4bd09821e9c37780bf11e1103e02384b1097a12ec29685a7081e00547b0452d98ae14b421d8ca48a5b166c2588c991a16315c2788031070a1d8c36b805f02461d8436a850b072a0114278850b097a454c602852d0d8a13043d386ef017e254a2cdc0470962013c64c8d0b09e200c41c287670f22038425e818b032612ec24591530b36118c601849114ee05b405080688b37122c68580e1008e315c0c5819308ae10ec8bb90cb18c512c662b838d0a4a0eba238d11f14f511be654815519290ff6646827919290fae03c822d04090fa685a8b1a808f312c66084f118ea330c62b84bd0976011c62e83dd198e10941bf87670faa0fa4662843b08da300a1f4c4bd09760dec77091251ea632f41f48c68808f312c66084f118ae149463a8cc31882142c25e84b109760ecc01683831a161d843b386d50f0a1f540238cc506f63b847a98cbd07d3172c6644047819210ec6028c0317d60e541fe847108de0fac1f480470b36254c60381af0d8a3c62625cc4b07b23172625c18b0326149404383b301c2342c1ea8cc702da0ea40a98c4b024a25ea63ac3c70a4a0f2c62e83b3198e453465c8d0b078a33042788031070a0f2c3b58c5d0dce01bc63a8cbe9a17342c8bed17d193210dc65b51178036445a8bed1631a16108464c4d0b87aa45f47a98429085e342a8bec429082e341a8bdd14d0d4a1a740c984bb0d020c742a0826d003e0de28bcc32501e9315e25e8c56a2ef013c8bac03300d1444e157826b0036444a8b9c457169945c60b48100a2df4494634516d85163ac28acc28b21c3034c795c0370205142e25e850a9d3701e41044cfb87660f7c62d4c8b8daa1b82641c1af1d3530de0dc84ed21c11fd661b8a9287670ecc1e487f498eb0844636c15701291fd61d98cad19661fd463a914d18da13b41e68c79005e33ec1c14c75995a32cc3fa83b3229a31b464191590a720854276802f18ea2df23faccb3076645346568c8b078e32a43fa83c519311fd629c821500de13b41b6802f0fea32dc8928ca508323cc479587610ed61d9418287850dce1ef48aa80950abe323424b9104a2d7125c8b4c49d181933ee29c821500de00bc67d4ed18cb2171a3fac36d08621fd47688f30a2cf09c4081515d810e088a8acc3c518f130de61b8491187543561c2871f012933ee25d91668f8345643b143b3876633ec86a8cb31942457429b8cad09da45ac328855f0f821da48b4516b876633ec86a8cb3195a13b48ae8ca100e212ec257814f012a1b9c3b5916987aa0e0c64c50e7806a439a8b3c76b0eca1b9c3de80950abe053c8a4515d805e44ae1ea8c98a1cf439c76750d599f6435465950f794fe023c4ad50d5842e325267dc3db076533ce2a1820a8a17142c2848c5799123e2c64e43b3810e062c0c9915d0766320c0b68c5699c7338c6084c57990e32b434e86ab0c5218442138c5719c7305c2488a7e8767457465483b319c633cc892869d0d5612ec3148cfb08da10446084cfb8d4a1a7425d8d09084e304460b848f183e0f5c33d4cf3995245741d98ce3224a12f425d8cf31a1210448b44cf38c2232b2671ccad1a0633cc3088ce299e71a74355862899c7340c8928cfb0836449467d84bd073e435467946d986e2456c06686d8876732a48ae8cad0d3a1aac31483b319c633bc308842718ae11b4667d12519cd315e25d8c1087671aac8ae869d0c5232a465683b30c2244aa1d9ccad0766142c2849166876732b401784f1084a0e143b0876d1a0643dc36a836d0d561a7431484bd097644ac8b58c5706f63b841c68ccf03761ebc1d98cc919f33de41d743b389761b841c9845508b20ecc50a4c57995a459c67c83a303c2315a8b5c4bd097634248b4c46d181a11546015167897a33247c58cf8a257459c6818425224a12ec684846d182143de25e84bb0992164c87b912b1a11459e352869d097610c46088c17091e19fc60f516581a609b28aecca922ba10448b1cf531949458601780950dce1dac1c1515d99423d4c8ae915f88da32928aec4bb010e062c0c9915d02e229e28aec157192931d632f8c74a2b711b488251598dae14b28abc3071e4545562d480d3051e))) (q (q (ReplayFast.packedGroup 6 0x38762098e1ca4bf0734180525d89ee389a6e0ce1903c2370292dcdc703c238926dfc041008636fa7e1c1bb018e01cc7e150918056424292cc29d24720a5292bc29d055e0a6a68fd2571a62347c0ef8d24a4af495c0f181dd1b89495e6dc81e11be1495627a84f11c49494e28d82351de949460158ee8a49f00dc754524d9c1a36f40f08d28a497349c70081e11b7549260a58f4ca48f03fc14d51318d8a44c2922c5d90961490e6ea81e11b6922d63b188b4a4830b5c4e448c18d361aa491848b5918222ec22a88b4a47f00c421b8ee8a1af16cc86b523789ea3c32916c5dd0a051ac691686b0a3fb1a8c34d8680a3d71e048044b7585ba2dd28c3d18723d648da358d20523f91abe35886af244f4214204416d82da489c17789ce9b5b36b420f8da6a47b1b1c1b25237a46e27aa91dc6c70b193ee67dc858aa473034c07f523788b6279a91ac6c70b1148ce2ec862a9813302422b8a06a46317643164a0da11a28348f9d1f31405471e73d91c71e9948be1bb8375075d48b690281a903462602915d22b064e0cfc52d522b97820c94548522983ee41ea382c6390266199a239c637026a125c23946678e0a199a90ac26f053544362c0910d0baa4852886c6a30d3619f488685d51e7d1d3682f874d0619489e0b68b96a44b4894193833f14bd489654a83251789488e28c8582a443122c7a1494d920225324a0c6a30d36240e25690a08b23127c2c849019202240c1998940a43f3dbc275521d86560cb4537521b868a2f02480c327067e240290cc48f14cd485e2b68f20a42b14f4909c56909d547be3e18660a1af037c206494b84ae47bc18d49359296435c17782dd1269252e4a588f905aa24f2908d21106720cfc47e5211921a0cdc4994ed78a6e3b5a586c45716192c2e2308459161547a629c8b7ca35b47a48d6520f830e0b12906c0f902d5482e0fe8084a41329a45d1833317c530b61928bac8553043c1544ba5985a48245d28a1aa413118422c8c26974b11545074b3d8b5209aa523ca47167a2e941958a6aa40f1b043618bdea34f274416b89ec96f7469c5bd5205836206940d58978a407151c1064b31899e2cc271cc2791c7148065f38a6b06662e92723ce471b2a09f471b51ff81da281a2e0c5c1237e28228e4c37b239129861908337067229828fec9eb033e29a2598c4d10b05291e8fe8a47064a2cc28fec337064229728fdc33706722a4a8fcc07700ea066a8fbc039014d47d60088013016d08262a38208a3e711544ff51f1930203b44de51ef831a0b0a8f6c11d23a20b1a8f5c46108be2f428f4c0e701d6293a854c25f2151479e3c1875aa3cb100c2da4a9b89b613842c14a299452289c1928a9a94530cdc1908a28a39f0b0c16081191de9471e0a38208a37b127c8de5199a38e266c8cc8ae2a38f471c8e78ad0a3c714f42b751e1827e477e12b831aa3bb06f40e082c0a3b71a8c34d867ca3b314442995037893e341c1998133206d475e12f831aa3ab0d1451551d3806e03fa1bdc37b06ee11128e8c1c106f616cc27551cfa38e46644c851cd824a35ca8e5c097131226440768970a3933a5c22551c788be116c4cb51c58b4e17928e1c0b7033547062538486a34b112c8d28444a37f16f42df89b6a37b1994382c70502b146ee2e28930850f0a1c3ab51b989563f828dbc01f003602da8dac2571d9946ce08e82c6a36346cc8d88a46a367039c0748b52a36303ac53e4097a362025c51351b181ce03a45504f7b9ef613028d7c2f70c5546b651b80e9163546ae6c28e2704fa3782826c34f0be6413484d51a984ae0a6a8d3c2ef05aa2e6a8d2c1170819468e12b8f4ca343043c6324fc9865e3f227c7c487078605147a5475f8d923e3c3af519f8e7e0ab2603c457180d467675b811ea3371ac435786a9058e0c3c0cd519988ba118456a51978296050c2065195823a0b128a9d15315b5464e0d1833f0f9940e609a903920b94646073812ca21b1a8c34d910c8dff1aec37f4c2d9872288422b8c2ca31f015c0ed518d9d720b1a8c5c4a70cf546268c08a211836117461c518793de2f8422e8bd4a30b016c77a518388c223da3c5c78b1a6946068bf8a1b08b628128bfc46108be30528a3c011228d456e4cb84551325454e230845915b144e66b9827d1b6d2b6e4cd8ae308ae2b6a88fc0291a51432e069826aa16b007c053409781d628b2049c0970006024a854c13f0635428e3ef87c8a123166477450898a6e2df283cc01904111b660dd86d89e8f06847a34b7d89ea2df2661c5ff1985129620c84a49da313cc7685051805e0e0a211c4f308453f8e24790888fef0cc43fb46ff865a1bfa7d2c42b19891d8e50687628daf06bc36b4f9989e23e927b0c02f0709309689c8c249d7f13d475f4f3189224242780c1ad1f8d3bae1a38f009dc306bc7cc4ec786a23baa663c215198d342e2ff90a89a0f0ccc8514cf9895241e266cc1a31fc533261b68f308fcf0db43f3479f83721e7a3cbc21b0f2d1d7e364875e890312ec2404cc780de14e40f94cc589ee0e12661c4e909ce3a5c01283990895330601a8102997f181c8284cbd8a22144c3594cb98b520a342f24c758a2e3b1a632c5ef0555318e0fb90da98c313043c083f098bb05042424c538c8a050420184a90909312e2a28378988312a42064c2980aa066a41ac5ad04d920ce0de83770a42) (ReplayFast.packedGroup 6 0x8bc83e82db0a5604242c58c650e861f4232acfb91e5912ae1e9824f13222814295808b1412155c17989cb0bde0b2435b88ef0b161f243e787cb0fbe1ea430c808b141217bc1a786b7140612cc796865513e615dc34a43d3849e26440458a09136e0d0c8df860b05d23812127c8ef140606bc0d98a050116282435b823d134614ac2bc900722664274052848b1692280206ec5790aae02b40d787f71e222bc426089d9010e4882046c6cf25f5022e47781b30d9a281499481b30d9a0f4c5009327136e08f44c884ad21c22764194808b0aa21a0c340863f0c7a493c9398d5d1bfe0f2c6fd846d1bfa42c420680dd02dd022e11e8991264e26dc0d984ad21c2276419486cd07a628041b5882f105612ac043808b011a05c40b9813b21ce040c7018d271bfe00ec1e480611bee37ec1c0846d0ec237f436990d7049e376a255c32904321c8c39287450f8e415c2c589cb0a560bdc50343d3828246542558eef07a605c2995c6cd26533dcc121532783660dac16486cd05e64b244e58a07069e17bc4778a050a56280c4f984b30d7e15dc207858f09161f243e287df0f66186431a85b70cfd423e25686828e8312b40b94717838a02b42bc87e11fea02fa0f4c0650a56071484781e90e2e1d02992c46111de272c39389a2a6470bcc8c2532185ee17f43184ff785ca01940d380e71fee3d1a8cec4d909c209b48e74253819a094a38fd19d0335024638f8090a63f06fc111531d842e356a98dd0d721620a5292ec4f124b94c6626c84d10a654c5e26f84d70a654ade0df92b6a62b3b1474742e3997e456c8c2428985c60ce42df8288a62717f4161531196aa05aa987c02d02a20252986c35506ae0a2c133530b835206b447a530983c203c2983c43b21794c160d9816ea1c341bc09f8f4321c205ba815c49520554c0e2fd8444a6030be4779414986b2160435941458292051297fc5010bbd4bf60738b50a5f70bdc2335031829617c42059030a5f3052c818c64d0635164624f90310b214bde27d85de828b05140125003a0060d825b2cb6506c1192601a8ea88be3052c2f846458c8a192427552f5802e008c07f4ea580263a92979c4b909662fb2978c22d22b54bae25c84b525d51e6629f854107851dde017921f0eee0e0a250d2e90f321282977c01b01fd4bb61128242a5d71dc436a877b0ec20ee40018382a43f12e425a921e894312d4259865909414ba625c84b50a6e0eda869c4b9096e434a90fc07107711e663b6879886eb0dd41c4921ea5cf010c1c842538b42094a952c4ad25494b9629b83bca5c715dc24d913aa5c3196c279855a8e4306e4390475f83621d7a96fc3570bfa1aca96ec5571be546ee301844a8b7b16f48dd52db8b5e16ac35952d9886210dc6c147e98a2e076a186c6b70c720c343f48664a5af16942d186b2a5ab06841a3808f02b541060d09040a5a70bac968c6c7258d4b3e07c80fb1f0d3ed60588fb4a59b1a740c58ef28afb15f40e287e0a59717e42fb84eaa427158c90952c98d9e0be423350a5835a4292963c1ad00ca429685280bea58714bc96152c58c8218f435084b10bae46941cb8ef6a58714c477b52c18d9619ea393c52b0d7e02b477687271d8d4afe2e884b0a57b17ec22552bb81f602840b952b98a3a1aca95bc1bd0475403e80782c6a56b0cb419c8b9ea567429405e50f989fa43e42b752b18b4e101a746ce8d25622a841908ab6a5630cd41918b289d1b2aec7468b36a55f15dc93652ad8b5209ba955c4cf09b215ba954ce251baa084c70052a7831e05ba952c56d0d0540e60d08347011e40e2897c3390d7a44bc83f524f8a16493c10552a38a7e15ba8c6c11d197e3b148ad918ca543176434140f78f061cba078c00b1959001607b800501e1493e03f8170a2771b1489d522b85d60b4c4e74a93864e2a4a904d22b241148de36286bb17cd299e24d848d14cd48be6188c3b092e2a32828c4f520a1108e01684229eaf07f47ab520782d2493a8f9c551246d46e635f9206a3430b748d04fef8afa3fba7d2c02b1f4942a632390a8a32b19048dc51858c0e46528adc5212309342e08b8d0a99f3192467c471183761c42599c3591665042e087810a9ee712b47b94f3ba45e3cea8a9c2eb05da281a56dcadb22a6456a604c1df1b8523263b1908d1812305a421d1f31192210a8f9d1f31072116446251f388c211543cd508da11a47ca94fcd571c054a764c88ad108ae2b324c9c44f08ba264a94dc7150ead355e94d82170426355a94dd2731ab947b68f68ec4a53301fc18780db02994a5e1978a8ea52b14442c14f85835248d23fcc7f91f0a10b42098dae980f301c60a529397a2298c2488bcea5233d742558ea8a51f14ac60b528d9abe05446be41cb89ee0dfa024c04903953e5e27b8031086e3e5c2e7528b85da2872944cd1302ae498a943c1511b094a169308d2ea50702c4763451b8a36075a91ad2352479301e6038a052503113c5074c0788ba301a93fcb7905b227aa93ec10f02222e4a390c53b0e421e7a7ddc6c51f761632935d26b247949ee12b8e7aa4f30f541d74e338a6e14e4719527789161a0293acdf31a6607746e35273842a085c6e652719a1e0854690526fa4b634ca91acfc5246949b67ec926b9f8a48ea934c6c51f761622933c1dd1b91499668782111a41498e6b381e11aa9498670f81e11b85)) (q (ReplayFast.packedGroup 6 0x1a647bf5381a6864bd29bfc1a700ca04b29bcc24d00ca34f218fc14b063d1a1e2bf823a8cd714ac9bc46698cd61a1c334537d85e6119a9a5c6a10d324d2c18d537b9f120a6a84bc0e1212d3a6e18d83170a963a6a9bcc1b10aee3f2a9bbc9bf0aae270a9bac6a90d3618a289bc5f90a45032601880c9226e0e12953c189254d4dce2f1831aa4e300ac5be4e6d885610547365269884e10942088e6ea467125424f849b186947be1998b40a30706940d181a112910c7e0e081bf0c9a0c7a3c3c78706720cdc540478796ae0cfc51f435d8f0e0d727e5c6c71f953eb636592329eff061c7794eb5a4e234ca72acff50fc12356351867e918f17f416248c387b619fa45bc6a10cfd21160d4923c85af0b5c772483b85ca0bc4498483184ae0a4a3cdc3331efd04de09b8fac8f1f061418e44e7814a05ca271d1ef0f451376321867e89ab460c21584131ca90dee41d837b10621174422437b90760dec27384d509c61374461879b116d11a6234878f070122f62958eb4907722f446188c706f6235422f883a9ccb15dc934484588b6211272fce650826397a9b8c1a726df019438b48c39186113c229883a8f3711743cd536d8bfa18b29b5c1a3026a05623aac7551a0d4da60c986b2a6cf17f41604faf827e0c5a200c4b7096a1002530cfaf14c11ca612b82c1057e1a8439453659db20e129b1c6a10d2e18b2918c6cb24614d869078ef2a6bf06a4175923ca6bb0d6c124535b8d4219f29acc0ad035e02f274cc1af1d3213029a2d34502d54d5e35f80af0aee14ac7d95355856e076a9a9c3430b7e38129a8c1af1f754d3e1a18d26a69b15442c6534b830a3bca9a4c5570686380a9a3d26f250a197c9255345827e09ba9a1c1b306d54d06741823aa67f155c937455da0be1bfc2ae437b8bf60dea99ec25705294cee07685c5237940861999020a673062411d46859bfe1a14710533784de0a52461c8bd106320c42308457266e230c2fd88b6a66f115c1bd88b6a66b095c9895333820605ba998c10302e5494e17b85fd06ae0b0c16081990232494c359532f827603e40b750c78b5e101a7d7c33f105529864158a61218d0ffe7d783fe9bc7378c6c4827b1aed378e13c82851bc54cb6359847d1f7119c633b86710d654ca62ed862ea417095c18150f3828e482a7d5c49d034a3eaa040c08106f10dde1bb839721e6438229ec53d0a7e1aca8e1d1f923854c9e1cb91ed8c0e47b2630c577015e3182992c4fd2643169c2f353158ad615942755301a362260c07689bea4031b2c3184a938bb6140a52ed2011526297419f8bc295270c9454945e189a2178297dd02301bf037c7624c2788ba309a966c11721c149ce2d3840ca4ab1aa434d8630a49f495470784ed1c1948862e885d709d547863679320a3af27c419689d69b3f46fc6cf842b1b4546fe216842f1cbd2ea61a28ba8a367045c22451a18bf6181c17f51118d9a44428c1ce49082a393a88acdab084e369a6d9c42d085636ca28ec51d0bf60e72870c5fb089143066c282791bc142f62968292a143460c4b3440586ee0e5c08b8449080a13aa84ccdf10c2237d2846c22522b5279e04589e684ab0c1c12a81f4a0771b2c33e86a1096140ae0fb823a9f47069424884c09e3b117459b421f8a86087c28545899e3a1622002cfa30009408e30391b2a02707fc325831e9fc70cb412690572132411a1fbc04306e61b5436983f721793f5698a8f8a9f734b6c2064f238a02179a74fc3f50d1a40aa743c49b0c2931b67ea80ba8e0f043c38391a098cb084c2af8e9f1e452bc6099833302b520be36690b8905b134427085e690574304530921d14a51fde05281708fa301c463647c7897a408a3a3c5ad04dd1d0e1198ef48e6b41bc18d86470bcd05de5bd8a20818308b488a8796817702ec0bb80c08e53063418d424f815e40ec2cd408b940a280c477808b12f6068412789910e523c5c362823d200e268a394c729140e1b3c045897b093a1cd4504424f849e083c121424f91de022c4bd824f14123bac501424f94061ca450386cf011625ec1a9882d10621d0c2458491140212ec320824f0cf6175c2e88f3f0d6617ec96583bf1f1d093e045897b11de023c2a8824e8e8723bc045897b0e52281c367857b06820cbc4db89d90bb2190c33f83db0cf91ca64778a05140614ac394840f13e51ca650288ef0e522644045897b14063bac50486cd011e122c2488a01049e19048094729940a08f4394473589161244500864121411ca64778a030a561afc4d18eed211a4c943e78cbf0f060e342cd89f28e47191c8eb46958c863c822bed2ab1e3512ae3679300825f133c26d85e68117022c50240dd83ae075426c90788117037450384ab05ee272c96489b7011628240d989f30e4623bc34a8557132208f40529059134605c44ec857d025e18e4196824d0e8e1ca234aca030e6a06bc04386948e47122c50188ef01ba281c0458a090d724b244db81af1e5a401c4d1823d13220d0c7e046959e8605c44ec8141065a3f8c50044ab81ba281c1e9c6cf08cd093e39a89f281bb022c50481b3049e264406e89d9066223bc502855714063f04247848b140205040b889f3010e1cd206ec24f1322022c50486b70366280c50283d31346037447743d3849e26440458a0907a612ac2338a050aae1a5c8f089cb1d0e092c83d81b3259a) (ReplayFast.packedGroup 6 0x16269c584e50e42202c406880f0b12209c40e881b102a11843ff4589891e00842bc86bb0046135c26f81bf002e1494299881b0ffe207440185890aa2088c052880101fa21960738d7a8b13162482e480d8e4213949c5880b0d7606f426f81bf063e201c31c886510ce21b4111855107c212a4400880d034a0ccc0998667237e10b44138ef11e1e3512436c80b063e201c4369317104e0ccc052880090db0c7c40386390d76206c3ff881d100606ac0528801101a04cc99d486789ae06f426f92850a66206c40e8dfe90cb122c24e8801106f0294431480b804215e435d81bd015a06bc8038f2d20be42742458837010e402c05e85510de24d1c3e7880a906f00840568579037e088c2a8858d0f9e1bc45b688371032218e0d98b4890c315448ae485985ee4d9a424c1bf1b9920760e081bf10060cb41a288071f5e2002390c8111072019446b85ef103a21ec40d88d3003a005c468806910724c5c390481d838206fc1968345112e3ebc42d4721837a00840e0852b08b234e446281c52046222a2f7c8110bde007400b80691a4d17be03288388b3f135c26f88271a7e0bdc29944e5a5da008626b84e5103a17bc390859f1146234411e88670042235c2b785571c05008600e801700d217bc2cf88a3103a08f443388110e42008c26b802109be005c41385331036216441c887b014e216c07e80e71a19167e2cf820f26b9167e1a587210bde22b425c8811015e06b446886c71fb21d6c3a987590de21e0c3e5859e8e4317bc40e9395112e1c844518323064e0c9443388d7119a216a390c5ef103a4e5444b823d10ce0cbc198885b0e42235a40dd2c910c91fce295858e8e43207436684ad2686206c42483df1d0605cc95b829111a917be2f787210fe6206c4308865262e005c01080a7003a01a4431486583820be497a829290c706f40df919927224994108924290c317bc390881b103a1fcc274802309ae1394964886107be0f6c1e4856f1d063a148ca92b7116a10349c94861903a1c842f7881b25924c5c3f9801d037a005c424806910c2462499f919890c3211c23088dc909306f40df84ad268620bc34186a3052208ec0c79304903720743f993951036212442cc4ad103a008c00b885907be4cc2424c8611092218c1a0884e90930ca4195884890c3218443a832f1095216601181bd037e005c0d984ad1e421a8c11d818f2665206e40d886110ea0cc4440481b90360cb41a18862903721b4194889c8e431c8441f881b0d921c8440988af10ab02bc963484389d2070426b84e5037a137c811882905ea210a414c1c1037a408c27484d709ca137c9b3884290372294390c5ef1036092440e81b1272a07040de81bf0e42216405288cd044615441ed88551d0a3a0c17582d3201e2082390d3951012201c4668327102d17be39085ef1035209e0de924a9037228441345ef8bde208c2f7881b1fa607040de9367111a007400b8069107e019416c8d3e903720742f78fd30382007400b93951132206c446882305f221f40349379107d208e46c845b117d206e0e081bd20460bdc5d245ef8bde3f4c362881d047a00740de801710ca02bc2bb93890a4a163c3e7881b0de22db22f7c4d709ca083c2f7856f037e4a7c00b8021014e021c7e988230a4a0eb498b92c910a621dc459882900ca4d3a429c6c50aee3ec45af4823803a06f400b93888bdf20741ac81bd09be06fc2f78823036620bc25688a8904717bc1078021037e005c053929e8bdf3f4c36281af0aa20f7c1ed83c91fb617bc429889f0af517be36284b3103a07040de81bf1f5e4d0c8ca88951d0605cc74282c911560d3495b900f01c218ec2b88887149216342f787c5117222c43a288229fb70f5c1e48551015e15dc84990410f9e1f1437887830e8a2db4769859b00be0e341d793171032208e0e081bf1f5e4654964808d106e208c4109057103d3f4e3ff845d101922a634193430d4a1a8c778823b2496063c808816e8fe708f440e472186b61b247e98ffb0eb61d6437887cb04923f6c3908087014a22a440e81bd0fe602ec054805f256e492c2b8880b8a4a163a390cfdb06b6092440e81b10e4202a495b8571263e49b2390cfdb06b609247e9875b0f063fec390880b1fbe0ec44068499091a126c40b880f232a2002390c20f1fa61d643e5875b0f061bc43a986c903620d2c25992c71052167e05f81c1037a06fc2bb859b21263f7c2c7836f0a4a13b429381e1248636dc390859d0b3e1eca7edc6c9115e204c05792c7107d22a645488009143117445048cd837a06fc2568941014a4d0245dc0af214922e63e786f10f921bec0d380651fb62db2454c49b1019229e24d88a0913f126c454489390b60c9444b48598d8a21641928853015e4b1c40c48598d8a225405792c7104520264048807064a200242ac85510b2227c45385771f7612644504859a4d60c9c2bb88b290ab2254449857724d5125642a88cd092a216a42ac8b910b2123442a48b98922126c45c4495892a22ea9ccc1ad24794e5e176852b1f954e560e081bf062e0c640c786a3256d4e4e3548448a72306f49c7d2631a1d4b4605792d0a71b065411d538b803a005c03452af835a4aba963c2eb258d4c7e2a8931e8bd318e42f44871838206fc7d7486f8ada088a40ec81d10e21174437538980d2492a9c3c0a504454e160328d3ea707)))) (q (q (q (ReplayFast.packedGroup 6 0x12ec66b83d907960f7c6698cd519b6106423691511826441432c8ccb112e33721fac1930916062c0b880a5097623141fa88bd07b20f2c66988b319a90fd625e84bb15b22b741fa8ad0917b22d446288bd0916062c0c9816f0d4a0d0c19e8331119a11b424988bf1766453483d48cd8d4a1a740c984bb16ba2f6c5dd88cba6fa119c8549372918b122c0c5819302de449465248bf8326122c0c58171014a2b440b7869d19aa19741a1833d1a062d445e8829108cd22f625e84bb185630d41fa8c189173255424c8964916b122c0c5819302e21a9434e913c916711b420c8c0c8bdb17b435f88bc9163457c650404798d2011c65b48af881a169c31e867e9157422c4bb832712f122a6179934b12960b0c34b8f7e914f1b3c7bf9312914b15842b388429147004c77e48a180663c9a44fc5db0ba613aa44ec89d13461184583489d88b611744d5489ba2b632fa44cc45f08ba2ff23c4c78913f611544fa478988ae1e2244bc0d3051e040a44ac4f70862196436d83869127436c137486790ce045c2234891948a125c5ae488f84521a347ff488d811e41a2445c5fb0c592226362858e910f02b443648859dfe4b52440c4fb0bcd21f627c856e90f74a744c9899708a62b6202cc059185121de298852f09d521d624b903890e7052c32691de90e308f47b947499c0a09f46ed42a98e921cfc154486f813e026440b486d835e3e72433c445197e17fc13544df89be145c28a805d00492186320867c90bf429c1e885f090bb00ec812485b8a2e06f427d8621020e4b5c2a584ea90b3146495c437b86f6488242bc37b262921461bd9212909f0dec886464586f619120a2c37b028921361bd931090970dec5aa484986f64b0a423c37b2589210e1bd92ca907f0dec967482786f63fc2086c37b0219208e1bd909490430dec79f47fb86f61fea100c37b04011f6e1bd87da903f0dec78a417586f605d240ec37b1ded206e1bd8eba90330dec74a481786f63a5a012c37b004913ae1bd84ea8cd30cfc8c990010cd1008e1969056802f008c00b8102902b171424c86648e23031c2cc87109027490c6904811a0460c02407c02f0701202e0c893688cd70bb43354809884e39b2403c35b14c12016367925290070bd499a48018c824702390c1b126151c1e10e90708e0b17dc95f46d78d9248da2f7c0d3261917061bd822500423e1a2cfc3330e0913960d28f7a821706ec08544d784e2170224ac4b720990c26190921c85af04ec90640fd9e061f8200ec021003a089407e859f03664caa00ec1c1037e03f473d802106a206f426b85ef003a0b5c24a889710b62044184830703420cac0e280ad10f632ec40d88d30e0e20e224ac495103e12cc16b801d0bde135c0e081bf01fa39ec0108351113221744098309060e0cac056887d10362364383883e892b0b5c27285ef038206fc07e8e7b004215e43908223010e125436b880710020cac89d852b1006206c40a449589ca0b5c07e848b092a485a390c82309c90b5e16b85ef10a207040df80fd1cf6139445188a5004215b411180871012229c36b42d789ca06fc07e886f038206fc07e8e7b0bde224c00e84e50042021c4028325066e226443a85791012088439086d705ae122c950889a900b17bc0e081bf01fa39ec42783211096008442e857909ca224c043801d1012088439086d705ae122c950885e803b007440285ef038206fc07e8e7b112e216c44588a30656202c43d401d900a17bc0e081bf01fa39ec40b801d11322234452832b10fa202e179880e803b167c4028817103e17bc0e081bf01fa39ec00e88851016206c4478461104100760e0801d037a005c811831f00d24c5c40c88070656347c179880290331b14010801d09be401c796815727220f6479d4817838206f4428884d063e408c40c885f08b2215a402c5ef038206fc07e8e7b100a213c42683211086212a402c1c1037e03f473d85ef064a0cdc442884310e917be27288170bde20742cf80fd109a207c0108805111a1b1480384c11f46122c4448641242d208e2b680fc903f06bc0d28800903b00840de81c51b75205e40b859e892b190424a4817803a005c18f8069262e209a407c0fd03824e04149480d834a3c5a3ffc6411e41135e2cf81c1037e03f473d801d002e13943ff889710b623442f7832b10f6206c03484d711a64c5c2958d3a8fff167c0e081bf01fa39ec010880d1132201c2bc86c51e3e3c0c3e2934d0ffd203600e801700d206fc69084d78042070426b81bd09be06fc42492430a66206c18f880b038a38ac126880300ca207a405c84d065621ca3ffc59f037e088c07e81bd09be0f7490b86830c824e2c3ff92431de2125471681dd1c691ffe0df8d208e431d643e5875b0de200840df923b10c23c0229dc53b18c903f607e859f804216261128246863f07040de885881fb00840e081bd0e4203f440b88db035e211c03284570e2e232c811889081fb4e2c3908589102603f4467831f1132167c98b87fe8b3f070440d883f10fa0194172832d1a7a167c126888c81fb06bc01080ad0966070426b81bd09be1ffc299881b107e21f403282e501fa34dc9b381c5111903f643e883f09be135c299802106a2070401180171de20bdc3c5888d01c203f4087906310e204e444c47ff838206fc41387ff10fa0cb41a288991f5e21723ffc81b1045) (ReplayFast.packedGroup 6 0x64a64ec6a10d2e18aa0b3c16702c2064a132c26509d5326642183f4992b0a0c7024c9381a600925e5c50126412dee5bd8bcb11ca03b446f4bcb81d203ac47e4b7b91de24ac073890482ef2dec8d38176970b2f2c16a8b84991b205c2234c898f22118a643c6ad0d3e18b263fc5ad04d52be657c8bc925062de263cc54906f111fe23f880a98e70c541054c698c8a121a632c315041922464488aa898b71b3c3164147828e315e0a18024989b47ac82f4c49a1b6435a3a4c7491af522a612b88a8988b208461bc5c1047530d602b8053032530a6214897a984b013402584ba97b746142054bbb803e040a20dc15d0325045e2248117020510665dd84191b5e10c46d244198832106c6d54bbb9b5a36c25d8c07f03252e3e2fe91ae96cb06cc7cd4b5989fa20b42b74b498bf618c2599c3a30895016602c812b024a35e202ccd25024e345a005c00b00b12c1e0058f269143002c450485b8016216a42cc00b10b12b7e00591c28a7b002c29e4acf80164cb2505c00b1f7119c600586708e3f002c38f474780161d1a0a4c00b029127fe0059226906b002c41a49e9801647e24c9c00b25b5234600592d6903f002c96f481b801632f22d6c00b0b591ace005907c8d57002c84246a58016404234ec00b166512f600590188977002c68a446f80163d42236c00b1e250fd6005881e820f002c08343b38016206a0cdc00b1d6d066600586b28327002c0cd418b83460c945b28f80808f27ac22789e88017002c1d688d10326062c21d804718d20ecc89640479326064c0c5843b22c632b40238cb70c2211ba0c9c00b074632720c5c4bd119211b4005869d097a1aac505819913fe30140d5818b075a18a20c5c4bd180a0fd465486a50316064c25d85b70bb212bc60592c9213a1aec31b8bcd0f461f0c332833d064e2b345d780a51f360a3c18d41999416264c1be869d0d562c1c209917d1ea631fc1488cd70c6206646684a0b808e12f45678adf120f11745ac446d897a12ec50584bd0976308422e8c0283331a740c586251de61a9425e8193033211b456789e9051e176418d8a13064e276a236c4bd08ba0bac5ec41998d3a062c7798047033212f43558b4d179a27fc14782d505862e1a005c00b05920fd465486a5097a064c3558c490256241c6348b4908da23245678c9524620a3c18d8ad9082644aa56cc9e714120c9c4ec446d80160b2434e84bd0d5611b2483cc49001604ac16484bd15b2329420b81dd120e27fa237c46f247d002e624800b1925235e11682228017002c46b4b5589a614ca5a4d16f1949233610782488017182c005862511992c1e8be8b0719de321c20991251a112c1e8be842b082a333c63c4adf808e12f45a88b4d08ae2b3a466c047196e11bc4668c69224a329420a92511327264c64c48cd88de011c91f83a71931002e34e86ab195a18a4466800a95b31a7425e86ab1ea611b2567c047097a29864db8a19937a113c4dc494b8b2e30da468c3f507ba32a207ac0c701e90e9626d85e481e30dc476b404791a229844a58c8d0b5209c41d28a19008e03c41fa8ca92206264c65284170746329464e8cb3193222c427a803126c9298662483a5195a4c2446843a591a20e944a5862509f632e464648d1996e32544a5827107ea32a41428c8d18d2034c46883b32186316a468ca611326326420f828518d2252c64683a515b21d8436a88d11912446c0088ace95b313dc4a58c8d04e20fd46548fa5189200d43be81691ec2316a468ca61159e004446888b119392b3e1428c6912963234069916694c33294023c3f31ea644940234a49803e082a1d2c3a51925252e1d28271192a09ec13c8cb71926252c50cc3f5195231a41d9917118b527d647a88f108aa23e24c9c3f507aa32a24a5c62511bb13ec7f484db0a650e9646e8f531296241c0ef81dd195a3294624843b074a32724a5c2df05ca0b2434e84bd03163bcc4f44907994a10ec62b48dd996e0a0464a48db9f1a076a448c891093a123c52148d1897a14541ce48cb887622c486e90ba918b13245be48bf845a086c12140058062001207ac03101ea3ca41c048b188761b82023c4bb097a011c8908ca488df165c2cc846f194919ee2e684c91d4d11be8a18c8c87fb2434483848f12110fd646b867b11a2232c46285d9117e17447a983f5091612ec50c8cfb07fa11bc8bd88b114f1234e1768b8e91a30eb433d88c507ea235c2ec810111a6234246cc01125dd235e25e88c891a712f4464862511a631cc0958c4491a704940938c4c91a3232c1fa9140919f29ec53b845514fd23360f08c4891971a94462869d09161a0433d8f531196109446648cb87ae106464c467b8d3a1a9424588c5119619ea462c3f5119e23148a748cf897648cc467848d09262a42467c4bb24662a2c24c8a869197232c46988cf224a109c643843311a1234e20d841911a30f5c67748cf9a1210c4466c3d719cd232e1fa848b0d4a1a74462867f229d23161fa84bb118a447453d48c5897645aa45fc3f509762d445a78491147d22d605785770aae3c42236c62d11910fd6245818b032612ec0b880a5116a0fd423688b3117b2b5c2478ace916712642468ade88db22d41fa8c25089e064c245818b02e205bc05088b507ea309423688b3091e3c12459c6a50d3a064c25d8c1306860cf41988b4f179e232c5d8446da24a)) (q (ReplayFast.packedGroup 6 0x2a6c46845458a8a152290ec66f234d486640f8da4a4271c14410915096830d1c19d8b40920f114c483520d8df64dfa905c54b0a8e33528fcc2df05ca279a8f9c3570bfa14f2665c569199547be4219230a3d71b2c33f4dad86ae36b28f2c2eb05a627528efc257249147568d288c8a3870c3c878d0f104dd208e2fe8822a36346c466d51c1913e3b5a8dfcb5525ed46c6023922b05d60b4c22789cca29b453455582d91319309e61392811435309e2298c26a0e300bc83851af827e3dc28d3c6a10d2e18a28b8d17121c52b562958ad4a2e34be40414b5589b62d5266dd17116ee0b644f3443399b64b642198d88a2a31b2c8a8519394ae2a041938a6294ef29ec53b845712f545ee269856e9987330c7b788568b3f127c2cf505d8d424172608c95b183e29fc43a8c109eb300547ac4c25a22a2322537cddd1afa09e46fb47c189e21f041c24a29830e05aa210c0191849032621080c8902b1aec40a484d803a2132191c323145128ce5378a3286470cd419148938b52224a427c01d109d211e42488468c8f191c8bd46c18d7e1b02022c5a90089137636684dc914f0bdc4534a398b6228e28c6c01d09d540fe25b903e86ef0ddc95e4591833e164239ac3452675132e09f873487ef132c1fb4fbd8d7e3ef288ad327197d3926303918c861b0ccc186410d83820432411d1dd1045366676681cf23a109960a1826499b7336c88a4d979b32365c20b8e4891a7234c5bb82db17a93666209842d1b3144168c991a706720cfc5224ddf84f6377a39bc73713d60b9459d4f2785be0b944f8473785be0bac4de4253a20a1cdc1294e6f8586477440c4d3d9e4e06f415f441d883a34f47374fb19f620bac1788be0a34f2cec1a28a68a3272a445f1833716cd209e5eb834514c50b768ee882682db05b416e4265803a099418e517d81b6064a8aec2eb115645728bdc25f063145c617582d313954576175915d13c528468b88a1116760cac5d14a1194220cdc597517194d2284452d516f84ba0c5a890d1210631400e35e9002a28b30645d9832717a11f3635e91450f991ade35b85bf0c3109960ff8265063545ae8f78b2697530c245d45167902e11227bec86102993dc603f820c9a773dc469d8f7d0831458e0eb84d909b6465c106515f8d56282a8aec3251ea5138e35d84e309812b161258d068f8f1f1c0cc4a279552289c54e4a3394664754562515190863adc3368198a29f169c14d4191828206428a6c2eb05a6262a8a1c1a306c9450616f82ed126144f68ad8d1e944f0cfc513513b8c820662736c0f901f600920c8c191101604fc7364a3386720cdc519512d9a4e07746dd512b9bca38040f18d26a24b379483fcdbb03be38026a0cf0f1a812b0e83f8ac305d6266a83fc2ed05e22632237d0b308dd226e44d9022a003124c56e46638d7a198c800907ea243097c13182faa23b00740b88173006a212a88dcd650422374a533ca67252502460178091101d44365378a3b067a292a881c32f1475437692592652486084493150d98536430e20587f894730c4c06d826e86470c8c19d8a38a1770c740a18c7f0631334e6698192a1534d1414d50959402280c2478a08a123269c0e289cea117066c07f5085838a3ed283ec8d10bbd41c60188d50a0d320ec83482df05ce27ba834d069126134763018d1c9b7b077c6de506985e20bb44d9506386aa064a545c48d15154176162920b058d413669082131a4d41060cd91d29b8320641804d2b9b8234aa6ebd29f1ad208446eb5039899e136c2ef501988564242808c12512fd402e17882eb14d93ffe6e58ff1842637926dacdb5042636ea7edc2e311913f4e65f88c89f73152c0cc4fb1a51627aa74ac355061e3a527d1c1e31c4a359c10a8dd49f3b0d5c08e860703260c540cc4f879be6356c10a8dca9f03492c9378217271d3dfe859846f03ad3dee40c86b29eeb144c3044f539156261a7a8c8d10b5a0a6a537c33506820d0c5374f3f834e2422794c19f0b3d3c9e66b82c29e2b11845a84f1399ae0b1a780cc6912fd342e03f820a880b330c2028d0a8c97192c32388769de3206c7784efd934e2c2c58846c18d821adc61d4ef789ee47cc7144a898ff2022a3fac7f5093a123c5444ed78d521a6c31640df81be3b3275dc5152375065e356819708953ade42186289d4f127490c4e978a7a15ba74ac19301ae31fa736c53d0c9d38d629184ea8bc313f42f0856e9c5b159c2b08cd699a700646694e2ba3624c045024db18d9e207a5c7c6cf171d36be61a81d49b5b335c0cc4dab8d96207a6d2c46f03b534fe15b819890cf3b744334433886610dc7114d3d8866106269dc419086e3dc229fc53f0c8e13aa3e3c7c70c0613aa69cc4e10415011e0238d3793ce2f3422b8bd09a3b0e5c2914047808e11742298bd885bb2de416e8be0917322e4246848f12b934560d588ea9a1b04ac0938d1c9a1319148f24d03902e232267dc6ab1e9533be60b8c1f093a29fa673ca9509322a3a66ec95b08c2255a66dc42d085e10a47384cd78c0a180427549f5a1b227d22a4c5490331335630e86230331334e00f811e99a316b42f142dd85ba27aa667c01d103a32a2665c8430c5532f665486a11f5932ee03c8e9b040932de28f9354996704ac7ba4cad993215ba15dd0b30b5a0aec29e84ea99531764652c6cb0cf932860ed884b1032) (ReplayFast.packedGroup 6 0xe8465f49b983720b7c023495fa5c626d2414c9b9089e26da3d8c531105246141718ecd01be3b146cc914b0afe192c08345359d1e463c95e45299dca10563ac87cb24c506e64af84152166349400e824304921b3c7f892551e6e347c6f891e1169218c4468822d24323a3c6e5801b1f1a37a40dc90f504d614041b785091bda376442193070876168429a876f141e14a43d84ff1803a14c42978c87046215fc6e5837b10fa3fc46f94c878c42186c936441592be4d8c76b8c871bea092436781990bee17ec0458415085e37b47a78d7892bf4a349b18ed7190e349403282490d9e06642fd895f08ae11744a9495f80ca257c2298956a527125c4b1528da166016494692551e6e347c12486cf21d24862946c01d1a4a019402c90b30a62186c310852f251a090c94985d110420fd2949c9671d2e4b744b5528d88ae11741d0824912a6040498193430b4e2202945cec51d1e1114223851f231d49b61fa88d111013c9e4e38dab1e4e0d0c89552638aae162a922c2e303aa456c0eb811b2375489641d899b05ce26228c9c6cf049126364c686cf103e2a648bdc2e5059a262a890c9d10aae275254cc98905b22a6286ccd5b042e49d2861c0d704d926364c6928aa08f429c76e92f89ecf0cac1a28bc49d0f4a346fb4cc19aaa05446b9482794ba4894295882697d729ec5e8832517652a2e919849915152fa6597832716cd29b63258318904f29b45d3833317d1176e3c38827166d10d621a8359048d10d612484350746171e7e98300886b10d42fd83ad074632fc17d924504e2007445191c9006600d42258187031a11141d48f59048e2fac2e385db051a44840b587eb07b603d676580f497d70eb41d484350bf60e8c65f844505f6112c0c68187003a228c8e480350066091c92282c90b8e0a340b587eb1ae22e06904845d1ea622ac74389f08b8f091c1d691a720ce2f9414d4435874600741d68b81086a1c142e382fb0bfa12c42eb82470bfa464a2e3c5d9234e32a221ac4350b8e3d6466082c9008e017c936848b09ce1c84603923d0eb61ea46d3926317d629da768c3391831171e1d48f59086a33045c085c721ea351c123804721ea188c17d85fd0592122c1ee861504464bdc0fb929d145248246fb4e358c46234495b47698de23b4a2e3c2fb1eb2330430583ad05924dd41238769008e1c84603923d0eb61ea402f83ad07520e8c00e926324da122c2e34d9fa47e42522e3c503208e086c117822d03ee05cc71a8ecb14ee164c82f85c68ed30ea47ac87f92186102497c80470ed212a42194769900e367a21ad0d91eb64b3c5c0843504460e8c1d6829126ea3de489b91a701c20ea454982f5249e182c164805f07ce091c0418f67245205042c986a5033a45ec603804724da48f43ab86fb25ae1da47028ed11c0545ee8bd925d884a109c708517ba2f6382a91fc45718052fae5f5905f1176257286cc24707520eb45c08a9305ea0e8c7ac801d05924364890c5d310423354823854b045a44dc44f50d9848e09c43058f5900be4dd414d90d9208e086c0fb826f0b2649b491f848b02e63b2a823d2ef04452e0600e83ad048e2e042b1856924252e067ac8b81198208842a882c907b605cc35890470c4644044688571180e49ac023504784423d6466083db02e61ac417d8247043a15441d183a9003a0eb4164805f26ea469c94988572242301c023926b247a201c2bb875b1b3e1ea45f54b81848e08745c08f59075a00d41488f790b824dd411d4b8185ea08842a883a91eb20b2402f83db02e61ac4603804724d648f42bb87570eb61cfc3d48b8117d643d46a34beba4c6497453b4b81853643641258beb208e2e028c9c821257d45ee2158e22a19b13848bd4ecba19a464c7658bd6a60b2e8c1968be2a44b29742959224a60315242ef52f783ee08c41168835058d0c261848807173d4bbe0199177186d433686691929c6b208411d81fb19ae38d296fc56d04914b6e227845d14254b666158453143d4b5e8a28ad908ae04b496ac10f170d4b3e01a816502be2c1a965cbc708ba2792962ca8308a626026ebc629132621da6abcd571bad4b0e26c8f550d0d0e4e36a8392985b0cfc616525da0be2fca2e3ce051bee49743b485c6a57f4a4c1fa52b9980e48d402352b78c9e3352950ce1104f6377294fd29f1c2148fe6bd8df7247e381294fc4151c11396e21584151cb51da63eb876906fe37da3a4cde30e914a7621684131b013c16023833d181730647828c0a9b4f1b1435c8c189ae335ec2168df69aa7369c6b881551aa529b69128a6c9b4f055c0a88da681eb35746ed8d7b1bee03d46ff4dad8ce619b46d64c039816123c6014a29831a28a28bec62f0bf64c0c9008bca9f3f133c7cf4dc384da2a6c41a4ab185e20b6455840d781ae45f25cec2d91739347668e881c9a7735cc0aa8dc2886b00cc0ae8163160d10760cd8102883334ec20c84350839309e2fe8628980f309c60340f582a603d2496c92f11ca115c4964b5b96c626fc22b8b5aa527073c89b4c798cde190463c83e688ff11fc8af528b953a0bac4c45283967a16a4831c0db01ae418c13452819da61bcc849498d85ca0b7c4c6526d808e1854931cc0712ae2fb436388baa4a710942168d82a4930b9416f82cd138d490e0e78856a4772cdc91bc2eb136d44ee366913aa44f3adc910c5e70a93))) (q (q (ReplayFast.packedGroup 6 0x23241d7928b03b210fc98d864112ce06621e7c03b11924a2c1e78ea9232a4c6a100c129040215048df47999436155c50f45418252080427d85330a2a144c5aa823f119246943208967103508063cc812910ea286c50e8201074e287c2ab89b90a82280a4dcc6131c51259e366824890eb1e640948201074e462441c85571be60bc40958c171a9e10ac6a648399832117c61e4459a63a3792120cc3d08b230aa100c79902524c6406f829d052a034c1008fb12686444475291d30416355a100c0df02521e6414e829501a623245aa8201197e09bc88882488403037c14e8201006e355c6f292f121b1080606f829d052a034c341929101be0a5446483991d8a09bc7c48201222209023ccc12916aa15f478d85130a2a0f244648f6f234a063440046698cda19cc3e388c88b9315f469285e1095701944fa43e1a25a3792094c0df025218bc2e485d907c212ac50d85f7143e155c5018981093e0f5471045c987ae12aa1f0c0df025218bc2ec83e10b9217ec8c9863087c304a41f084ab875e347c12491e11d1d0f861f083d7095634346a144ab8252347c06f803b225617dc1a38ea914f64a2c96243e181be04a431785d9187630642298c2b16921b3c5f182eb108a1d6c3c18bff07c20ebc1c6859b12d50f861c58d1f0bee4a2c7548058825304a41f08a1f1436037c2fb84ab1301199e75280ff0036208c0ed45cf834223d2255c6b911ea27dc04781a1116904a61f0823f01be14c429784ab05d604a4095812705b2173c33386690f32343441c8b990aae2e5241cd185197e4bc48264799851e3b3429a8b9913722e52334c5fb26c63b5c31688750d9e2f7c5bc85571d9a095c5d183311a91199e09585c91a65173e95190cd10fa478c08388750b9e17ec31686cf17a22de4766825904ae3b141258ba3206e103467c8a688b9f011c367881f0b9d17de9648248895712ac1f08d2500ca37cc4b5855712cd172660385571832114c61545419cb210ac72644ab8a620f8411f92a323c6041c2a043e18b9220e406f92310bfa17e42fb86a10bb21b2c460823f0a6221dc1f0922b13d612ac12181850312333c2a1823b063a486400d933687c3037c91886a11952172406f92310bee17ec35085d914060a742ec83e11e9e13522a0c0590b9221f4866855101be150460a8c3b180e17ec31686cf17be0e9c26a8f5d19f22a3424f87990cd1150643e90cd0aa214941d385410bf618b43678667139337d43ccc42b1bcd199e5f68bd10aee3e122a0c0e10a8215447a784d51b4e302c3338cf90f3217c453b848b1e522eca333cc0b1b4e303431b89c9259229dc0cf8f31068e04d433349c9808e06a402392b913920cf4346857720062fb42498bf88b93037c91885fb0bfa172416c85cf9716114c5c945c981be48c43508ca901be48c42fd85f70d42176414e85d91e9e0f8426a8d2500ca255a1f0c5d907c247aa263c5cf098e17220e5cde7039637d24e4cbe317fe15dc91a487597c636c45cc45bf8aae1ae443a44d7932e019448b40df81be466406f84d70b7e26f4498845b136d178678d8f6f030e0dac12445bf81be135c498846108be2d4226bc4d701be462226bc0df09ae0b9c41d8a1d20d216fc9a182e7130a0d0447c857b093647e22dfc0df09ae20ec1738a1d10760b9c512834311f2413c8fc44d78b7e178426b824906b627246bc89cd140f116c4f349cd84924d0c1ad898101da279a26bc5e10a5637c42df80df1f42135c6fa45e18b7e037c2f089cd04924d0c4c291ff1af127364e485e1944a4b742f08df50b8a281a2dfc0590b7e272608089c7a68609222dfc0df05d2271c22f84611bea16fc60c49c7938e117406f8c1f068637924e3c0df187a37d42e28c16935f14041d7498d8b3602bc7ee495f9e363bcc0c38f6e912301e4104c231041122068f082489053492441489b305a626ba414c2eb05b22c5a402c235048506e64c48065121d037e0dc88051a3e037c74783af22fa21ea06fc8050c5e347c0dc92551e6e26348f08dab048208b443d8ecd01be452c895907b21b628cc88288910c2a2a72402c8290c3642cc2978531003a20142e889c707e920160dc88051053092436781b90829201643d88810b4e0e8498144158c5a0d8e2fd887a83730d8c3678353037218bc92a8f37003a478431888d10bf2347c74781d7075e08b428088430bce15841e2854e863f3e8c75a41b986c606e42928805063e27244de89bf082a4d0c4db895f12e5105640281b906c60d4c36785310a5e105430d831f139226f474b937724ea14d441449c985b22c7c22e8b1a9373155c93a4805882a186c298852506c606e416682e5063e273c4e88805268647e44ba92e3139120164e886cf06a63a5c9a489d4863f10541b1831f0a6226e435188050b52271e410824293730d4c298831f0a5e321a3d8cfe50036467220ac3630d9e06e49b18ed70c5a207c2fd841514c20b6458f845716391056367881f0bf60b3417289cf139a113c8fc436383720d8c92a8f37082a271c4d982d3135e36ac4e1833d225510560dc83631e6e495416f82cd05ca3c9a1b1c1b921660d8c4dc8415137a26cc16989af0f6220a220ac2eb05b22cec58b84570f622ce21b1c52503724d8c76b89b9138e26f44df89b305a626bc6d589c3082a0d8a4e3c2eb1e3a2cea4dcc1b905be0b3417289c71372) (ReplayFast.packedGroup 6 0xc7c24e845712e119c606c9198863f49d46a084f51a4a36e46f4802b26ca1b8215dcab113360b6c4c54211903613aa100ccd70589072e0638250828b40542754129839e0aea06cc0d911920c7c0a28201039604a411f80df1a3e016494582111d9a181c65f91b521ae44ac34b808b0ce2116c512833113c11a5e8c382ed1ed508463ee80dd1d1e0ebc28090c90d2e2f9414940d98402220410081cb063e016468f814501be174c2ec812901ba3a3c10885fb25164af48d280d911260a4a108d1b1259208422fbc4452706111a18fc1450402072c09480df051e44ac18f8ecd119217648f080471e0a0bac19e844f14250c7e10081451a3e037c14781cb063e21d43ee88c90a0200ec9458ea92686432218fc0df0402347c74781cb01ba0ebc2fb83d7063d051606f8145053919c60ec913a828b080468f8671003a080431781cb01be44ac14a82570c2e23044648cbf25160b8c02d92f103b2435c1198145006e03ec6599264828b48e40a281b30d3923067b582eb230d185e30986171c4d19c610086711a3d1e3e22488c88ce3037c338829c8d2f0dac0c28f448ce33a3c10083af0396080406e80df052a18bc3ee803b11924964945846717ca1a5c83d40dd845a03722f6c019029a30d218fc707063d12ee0c3836a8403037c11f8129039619c410085ed09f614cc28991d91a324c5c98c92750f1e2f347c8850b0e521f744dc855709760a4c02c831103321b3450745ed84024c5c98c8671039608fc06f85ed172649d414e88c1179b36d40ee904c972717b4338878f0395283e89082db144926e64dc846105b22e6a4dcca210ff70b6c4e8479799ae0b022f6c0df0ce208044dc851726321e5c402829d052a00dc06987fb0492090c2f684670366057473f869d03b517b606f82010ce217b44dcd3191aae31d41169078840308fc06f801d179a13ec2e98201048620843cc8a0e8403037c5e685d309f619c4100801d137208fc28b84eb0cce090c11a81070c8a17dc0e5812901be1c1c257829321ae4a2c5c9897f0d092f3606f89b90bee17b62f6829c8423022c22782109727115c22e812b024e300c68d49b9839619c44dc4a0f84921b3c7799339048526e66ab87e50f1f49d489682171a1e07746aa467189f208fc06f801d0f1e4c645aa857d1e3634648ec86690a2619c414e829501a6092426e836b241e09ba3c7c0df09f208fc58e852f003a08fc76b8cad26c6037c14e829501a609242a186cf1de647cc3c7874680cf00ac033421192fa23c45078eeb1425072e0e589b904220f641d78d1f225637cc97882131b9526e61ef8211839608422a0c56109d5084668f87e50421072e1d38541039626e46f34b1d89f6186c31085d91d2d2c5e30a9186939b080c12149c989f614ca4dcc249011621f62168d788f3321dc333c5470a96041a2f0cbdb17c914d665f85348a83178468f912b0f32178468f87e50a81178611f80df0cce4c6498b85e108b221f4460cf91097712ec07c8706897701e401b80250976046c464487d8cce17843c4cfff1be517b601b92588bc3072c09484b30afa3c6c28983df1ab61784124824313ea1e245d293430d9a05240478577191e3ce431a85ed12f9199e06f866708b217dc383cea5205d116622c8df28ccf13e42a88525039604a411f80df0cce4a8c8f18107074e182c1388d251bea379c6f285f71f4a10ac3b387d5098e19741a389830caa237a333c01d09f215848f745c9831e08ea0e5c0590396347c2e48df30cce44aa2e4c0df0396172468f8707051e1f9410883e510e91f9611682428e0f0f7c0e58d1f01be0a5410885430e0e08b43f2801904ae07522e4cd1f225617243cccdf30ccf116410988bf1b95172631785d9265244a42a0c3df042344ac6ad82111b95072e0e58058879f035c13741cb8252117423081cb1eda34920e5c1cb079e004401b8f8708b231d493a43cf839614bc1e7812908ba037c2fb8ea901fe199c9669275181614a62ab8c06879f072c06f8201a4621b2c2ec935a8397172402c84f90a4a04a422e823f01be09c4100887d219a4a8c89491e3020e0e9c0e580d3079e09bc40f86cf0a523b1486b8cf91d963792294c45d08ae302c603852917990f3e86d831d20f610340c690e11bca302c1a38a76839711742308df50396379c27b87670faa42dc6ec420189f208fc06f9231118217e400e8561193104a606f812904020f3c2a08fb11372286c50e852b05b6273c45489dd13921e6471249b985e204ac16c8c39172e22a45df89b9187a155c6994541840204a42a08a1b143a14ac6f8454180b208041e78df31a3e04a406f89cd0a8244ac1478213042e23246ad8dcb1d9a4a2c03c822d22c632ea4e6c3cf1be604a48c485571071150610083cf1be6347c09486832256232410b928b240e356a1e7c2010252037c1e78fb10a82016450d8a1d05b6184c29589cf1c4e22a44ee90f913934d0c895832f130115064e48a1b143a0b6c309852b139e389c147854093930bc416c8b9711522efc4dc8c3d066244aa4dcd343252e44aa1e7c3cf143604a450e852b040237c24b3c065034e4d5a2a0cecd11910f3e02c8541040204a487c80df051e347c1e7887591920ebc7668e8e8a83037c14e82011a3e15041eb89c925563e3479d81cb1be237d421c87670c2232222a0c2011a3e04a411f80df079e)) (q (ReplayFast.packedGroup 6 0x18f600e82c90ad2158c5f48beb1a1a367c8f582f5108618f44dc8615008d367e1808d439d8a2322686c28b23a2102c624811d24ae3aec9424be98c86095c8f58300831708740c58ecb15220c6418b86a1031a11243fecd3718160cfc53b418b8ac615a4164821d0d620a6c070818b003a1ff46cf91eb234e210c40e8515088a185469b418b97a2305453d923d0d8e1d6c0c587031766436c73d8c0d18320cfc9b545af843a20245488d0d08fe15b42d78bdb1b2227fc22e89b19362270c19389b293ff2fa459d45af8442350c0b9828b0ada202423f8cc31b620bd44ff822102e603547a784090b5e0f247f049ff9d0a4af474783a113fd36c61108e85003a0c043688357119221467b7889b10a2408a6a1c21d10122a44686847f1a8615b422e869c9b3f0a6c06a87fd0d9647ac32088ae8ffb3a9418087fd1191350e10e88091522343423f856d24112a4686d90d7152120264048e71082639d2686ce69085639723fec21d1cf61ff2622cc45093612642b68a4a988b291424f856d16cd2a4618c83170b5e465a543c52b1dd928e60a0848290af2a442498a868b930074323831710421722428c2351326215a3fed023023a00742b4856319ae0d5c12381b5039e08cc428819b032634240a647c9a1ca28e23c3c64704ba3112393c3c90109147e11d824686130c24882878721b63a9c5eb447f99860874164836706d211fc17982f90e4e367c14d80e10e4e08f41a982210aa215b428f89ff0a4a2d5478d85130a2a23248c491d50896162c43181090f921f3c3e286fb0e7e1ea4781925d1a1a1ff45c98f168ffb269c52087fd139d343622f845d26fe25a2393c23d06a6022c2a8821d0ada147c39385251e36144c28a88c9089611140848c49053603848c4858b0f921f1437d873f1e064dfc6a1846112b5147e0eb8daf03aa146c28f8a3909b60644008801b248d1c9e8c48d0d12ba2c245c88727183d368e35086a90f8d367e1458c49083134369258dc925092f6e6e890d695db05cc7a1916493ff4974942447f8aca15ac2b6823d06d20d9c661821d044211fc17f89ff1a3230924ffcc2522b60eba23fc353003a154416482f710863adc2928bdb15da14946d1817102823a14741847f21c249a4686447f93fe367c23f4da3820210ca576cb1b16a22bb45a98eb312552f6e1a9855117b636c43a48d91020249a40b881411d0a3a0c4ff915f1b3f488c95e4bdb803a3adc292808b17b6007475b87491b2204047a1817102823a1468d83a12579346e6058d9f1a352f6e6da8da302e62f6c6ef8a7d120a195453d4ddf81ce360a6e8d0db1d71372632e8d989b2336446ff4dbf97b64a1251cc1d71b5e28e42374db5a1b6416a5edc17317b6019468984709b63312420c8da382023d0c8294d999a6a389c0f08dc89b2734d413d8d229aa73f142c54d51a1ae318c75c4b6b9b0a0a147134b2595363d423e8c2f908690e06862809500e237420aacd5320e20e043b586e702aa35fc6a887d11b05296e548832d14b52bce579893316d62d9c7598b249b23377c7114d8f96ce29141998b2e8d5b1a8435486ad0f8d3596831826a998710d466183a3197e0bdc4644d3b85e610d2661c43506a60d9c69d80350d4a3d644518f5b21ce0634964801d1986232269dc23d215a0da41d18d6505f234ea624cc4917c934ee11e83530442083c2b6856b07b60f240b98d3b260210ca69dcd8b11923a1c21c8d4d1a7641c41c087610ed61b5437386e11ac2384c3e88e149acb359417f4d8b94fe29f45278a350e4e24126b2c23d06d20d4c1d6801d0ada15ac2b292269a9f21642754d4d9bfe35ec0a98d5c9a93435c8a7840c82ab05440aa8d6494832e5c5888a411d8d350e5c58c1716061ff460a4d41a6ea31fc3a44d1b971630145d98fe318193436603892d120e19544de4cf985da2612639c1e31c3d314e53d808f12ad292603f8c729183152c1888a490e8d22366c581df1b2512263228488897b06bc446428399f2314c2754277897a0a0c13b8d90897b368c13a8e3c828b12f4460814499f7207433e4bb180f62ec20a2c4bd0289333e00a90b4997727a48174cb381a620d2656c2d9149932665318bcf092e2f5a05bc01b016e035a5b7c16f07ba05aa4e2c9c505d60b645b7464f8622193a644d04d1a65300e85f8fb90a152f6e45c8956979b09ec1428d8e978b1a842914b93835e069446f4b7f865e2f1258ec3470662297a558c02b1a49283e5098a1f08aa28924dcc26f17ca46ca4c5c09f01320b724afd15313ce0bc45ea48c183fe13aa455c29521da0a72449c9311103116c22f89bc90eb02dc0cd469d91563d4c4f8832513c517b600d85ec8d2f01940d38577015e1ae47d94671a3ca2dfa327c54b0c9d199e2218cfa89af14048644415873201721b1c3a100b9036606c824881bf14ac4cd40d981be036433886cf06c618c218fc38b24b1037e06f831f01b208fc12484d7163a1b3c20a44d78afa2b6c366895e863f0e9c33880d90a5e0c7c1d084d7074214bc06c801d047e037c43d92bd0d2e065444f86670d0e090a34bc5fb230a18b4367914c863f19c41d0831f074214bc06c84d78a6a21ea18fc0d901be49d46a084f5063e356c01783831a4a36e46f487611b7e143c36a8395087221ea18fcd4124ea092496483dd079637ac6928def0a6e00ac26b842516fa) (q (ReplayFast.packedGroup 6 0x24ac4db8b53168606846d04b9383562e4a593c26b04d2036c7a24a9d86462c9c8818a9c9127224c6c889b68c03136c30091ce9c27384c64ace15192a35ea70ac28104fe3622709cde51bea0a146bc46ad8d321ab26efd13d075d374616288aa9b9307dc8b2427784ee391a132c26b04ca09a22c3c6bf0b0d2ea69118444929b2ea49254945872e1112486c3d7010924064a68901128a0c944864b398d8e0d94963875702fe4832595c5770af226820abc15708e11fb659587ed16712fa61cf8cbe92c7448c0a08be8847308e40ea48b99172258a6dbc0d51919205e6038817008d16d606985b49b6b0d541334db19d4a3aa48b34da3a312205c8c34d0997d6201a586c25720ba0c622f6c5ed1de92c2e684817288ab3bf4585845513552c2e77e8b0b161901767418e8500b90c6e325831a902f1c84935416581f6205c0b24189907e06226d0c06526ad367e3468fba988b054c0ab8da093ff31144ff496392c6255a52fcf67152a0cb452f4a5b94b60cac90d4cef8aee253a4b1c96b0926258a673ccef19ce126c24f8c3c9b233c544984d4585121f1a22ac45508c2269268ece5b1cbd344e14592f89a1b05c47a18f709a13040c0688170998700ac0188d169933059446c4c258132027c0124beb806e39f43be80d1062d2e7e59b8b9f0656298a5f4cf4f2246136c6344bc180ca269a20cc5db100e2a4420c4189831e06240b54bbb8e4e040c40c80d3058d12fe15882b3097e202c0c94ba99b3209ec6c98db703c237824f1ce010c223812415d1d706420ce44f14807977620ac4038ba89777201c8b5882a975f07547a48f8c970307144904b17944a12744c24acf8af21ed246ac49d12dd0b5e16b90a8916f1b0435d86c5187d214634d88d49013035c3a340f58d3222da042c0f5010a202430e86230c4a13f4661856d025e4c94880882d0b522b3c1d78fd510a20bea567c353047a1522428d1ed058e046479d40f590120bd417c80850bb2174c148828d04e2189427e8cc3003a087411082c9075e3a3c12388210b9208ec1ed8e8301ea2e049254809810a20242b682e89013021427e8809010a0a4413884fd19720874110856d2192177c1ed8f2f02e6351c07a480986a60da411e856d207241f42b285828ffb1ab422447db998a13dc83b479d9bc236dc0f08d2282cb05940af81928e77408c5ed8ec48e4f004c5dd408587b60212387c947120a0c944a1463d93de289419f89848be70a6c62487f88b87206c78d45bba4ba36422d8c5b120f512fe0c98313218511fe40c82c68613190486342898d4634720c5cd1324c24a249254091a4d22022042c21d044211fc0c580850c7a02445ed830902e63a1407080d3097e0a241af82fb212a3b1491f435f9d923172144c24b05922f4460a8b5118321ff41af87570df61cec1448c1721c23014501811110a112fe11081730bde034c10e85f306050c2610e808501222f6c31e818b08fe27fc2b6830905f63b143934309861229ec08088651405128e5ab848f169d024610e8acf1f5e0884742863d010a062c23f8cc3003a154416482fb060617f416387db0122128c25f86630ad61e74247870f0b76011c2e18bce8e1f301c60785c3997e148414145bba4d61a342b985750f9a170c2dd8d271bee376c3d5836d03761c3a3cecbd7183a49ac2bb8bf28cc74ad45eb8321176d128e59b89b716522d5c193892b00ca349a048c14f17a230545018b5106ae30645d9835f1aba18e43a986630e8a170c2518c0d1fd601bc6938df700ca0242251c14f08d6128c4ab879d00ca1d9c7b08d448fb747ac3ed84b0959f18f4042818b13fe04043a449ff96a228fc24e856d16ad1d66246849916c117ce36591eb13821a8c41a458b88ba270a1abc9ff260a0ce41908bc0810b062c23f8cc3003a0874110863d010a0a2c01e81730ada15ac2b2835705ea210c624858b0be61c9e53b849d181517ce00e90e122ce06340ca87268b1705cc5f48d4d14f50d5e18082af1849021631e818b08fe330c10e82210aa20b2414d856d06ae3a0c07c80fb1f5e021417a8acf1816011c60385f3097e3b9493587590ae21f2c123858b04761494422cf8d164517ce35e8a03180a2e2c5d98845096e17cc3ab87530e7e3c0c855909b1dc615c40e18c3716052b3e1108e8508fe17ec2258e8f0bf60884742844b043a0e849ba8c37048d0d5e14d80e1198608742a882c911b215ac2b2835705ea2c5c53b8c0b093a2b3a58bc01d05922c8c5678b170a4a2ebc7658beb108621dc2978d0897d7425464c87f51aa63efa5d7ca91062e06348704b17a34e492c18c8eca959f1ac45e88c1514062e2c91e810f0eae1bec428d37f12ad0d5e00e83010da20d5c6cf88c9023a214231ed25d03150216741801d06021b4404288c88c0f08d4123408586ae3b143038cbf2046016c0ec802510962b3c04245af8d32368a0c5c5af08fe0874164818b05f60c0c2fe863d1b222f6c15884490ada37fc023833918151ff67688bd08c7b2cdc30a8b50831716bc23f8cc3043a08846ff818b02e60a2c7d7856d15b2451431e845705ea1ff40238c0b064e2eba3fece85257a3a3c1d092848c7b0b2458b418b998616bc6ff847f043a08840c5828b007a18f47658a9104ae0c043fe801d21c24a2c98185fb22ce065494290f3221613e428a853e97d32f4453d833f1831) (ReplayFast.packedGroup 6 0x9ac6a081730926397c140478f9e76004400d81031b7d1b462a081290cd30be412446019832118460f45418a8217de09482488a8317dc09e812909fa090c00e854105fe15846d68231046a087a2a0c5f7027a04a427e824306a600742ea88210c0200742a0460189fa007426c86688bef04a487c813c8bd30db41b78e6a8b6b49044f2456b896612dc25c8bf482930dec42181488acb174c43b453585820b42296cbb908a627721afc3172212315a1acc20d1ee201ec66942819c76398c73088cb1c6104a6486812884431a74032890082ab42f414e4129825215b40aa813d20723c6a0aac565025213e4140801d0a5e210c44f8c5b02520e9c094801d09f2159442182810a5e227c43b829504b64744292855107420f6c316844501221ad466d8d370e420d946a98c0682530f5c2b2856d025213f4140822102aa40e42ef90c90a5a168c1498359047a18040eb83db1a3e1e3c7ad4359848e0d6427e852d0aa20074368907d046a1e5c6d141558aca04a427e801d10860554367863082ab087414082210252159400e889f048e14d4149835f02a914fe915927e82ab0a4c624820f07b60f242fb81731a8e336c53b81551ad914d600e84fd0ba6208414785350a7e08ec0c48f5b1a3d14fe7bc88448a6b073c9b343b3831e419a094c62f02510dde6f78c731a5d0d7e2b5856516ea096c9214281850215b4174812885030a0411e83530ad615942b6801d0d9e210c1d9862c850315b414082e902790a0610e856d0aca15ac140822107b6091c1ac91010b4a16a4797835f020e08d49b3882906ee05cc20cc8071bc90dde88082470b4a0d6408382350ae200740808e8506ee44042d493671052154440b435f843a0a042b691011e5e16a409793250aca15ac11083db048e49541af8173100e0f5c20c8de51a8e47e220cc9ff1bfd0d7e0808e851d0634f411d83d711b50a0600e85650c5e21dc2b58843048e15b4110821d07b60a04709817313fe0e9c2198419166e3fec5a8428187b618bc2979363003a0404873853f0b6a14d4740828117b6034c1af88b924d2425433191f9270914d676b81011d0608ec00e862f0a5e14fc9b185348b6b00ec42e85b5020514d6080852f0a4a154400e83a707420f2429a8fe112c6124c04885e916a62d0c49581af1cc90a066f78dff0502388a29fc53f20f613e464e445188b61144541485194ca0cac5d048238d3a3b2c22e92088f1f3a143c7435786ae117441547119d4a21d407f449390a21d645b3849316b90ece29e84fd025e0eca20cc101083119de2b18677199517a649789bd034e2d9c59d8b2f06ae17a2177c2ef17091c0635c88b4831300740c4467f80fe470a301c2f5104508e602982388bef180c4a245f386a644ea2bec1c11925159e362900689bb06f4650440589a61012238c1a10e0109f613e871083230d3c81f417188e22a2c42b41578ae615d43d7413d87ae0f7c1ed81290492159c2a18f91032217dc0b88367047e04f42f98f5b05163a940cd8cf309ba4be42be88af01224e3c9428157249517ce1ed8129049217dc1b38567027a090c11885431f2205c41798369047e154414d8f511182368440485c30cfe0c3c0c9866701222a2424291992312369c6228c1108c214ac53d8c19068e399a2b3c3df025206446c88249047e159c7ad919921ba13e42998b550afa47642898515227647522b3c1291b2217dc124817105e60da41ed801d053617cc624808b233223248c48e71188a159c07a867f128a2072622c57d1b4e339c230852b14f62fb44ab8c19188a067c45a41918bee04a4124817105e60da411f8edb1d1e064446d83af1b4a4aac7ac8ecf26f536462fb8129049205c41b3824307b6007495d83df265e05cc74288631cba22bc0c88c370d521e3a0c8cedb1f1905c609482490bee0d9c1b48243047e0bfc0b885431f2208b411888c925f63e7441a902282e305c408085f705fe064410fc73b1191064617f82af0e92224a0b8c5f705fe04a4124836707b600740b885431f223a9c050809b1ef6087a0b8c5f705fe04a4124836706d2090c11f83db003a05c41ef819090a3128c5a8419182e63a0c742819b201e21448668aec82e30d9c1b48233056e0ad411a8193027621448668190827b406c0b8813d19e521462b388510cfe3c9440e4add95ca2b7424b8a308bef04a406c8249047e0f6c2fb829d1ef200d4034804d08423d6c9a184672036433434c8dd08bef04a47598892825324341eb8d91052a08742b585650ada04a411e8eab119217dc1d183a11bbd3aae20582e3189104a614a8551003a091c36881291b471f746d1412982522dd26c8c3d704420f6c2a880851b22040475a823d20363aac4494eb5a0d2368a6c8c4e71c2624c42198d909d6703648738e129d573f6c83a4da3a312368c2bb8e7f113227ec22d89f69d4f05cc80d872719e539fe4f98bed08c22fc24b1c96309a63d3a29fc53f20f539d605291d296eb096c66b82c510424e32177c2ef16e939c688d8dfe9cd30d041a28ad6915f3d7486686cd115d21461a9885109ba1b3441a4e5f954228fc1a38b569cbb212c0b84e5b811e2912529c34106460ca45294e4d80263aaa6cacccf1cf935b66ca8e4502a635b2094c2350251391e06990cb0b62099a71ec0a3007938762158e1c840f150c8e382069b4323040cc4d91947e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ba20dc6d11181067e0d2819e81b7036c33f437186e217a2053c037014e058c859841a990f09c46a04567835e159a3d8c4fb190d1e1e3d88f48838307043c34bbba5ea36c200bc0171775051600e814486ab0d5485d4c798cda31e2274c35b22b9101627484048eb3007472e431b803a0c6a251c759094532ee8598cba94db00745364837895220da6e8c37b258136fe17a82e28de702fc37988889b7b2b1c2ab8bf29b6b0be41234dad84363e426d1c22d1b3b04a41114d9184e20c0a6b6c46d01b126c641589b08feb1fd49174d6583c64aa262ec49d25252e760dd90ee894b39147218e3f1c6e1294720498b8afe262a3cbcd1926321e5a16dc2db173a289216dc2f105b62752622cfd723fa0fd215fcf5b047f00d403482bf047e108462242bf857e04a4111816302ba228685988a0857f00d410d83a91aa63a147bc88a31aca35b462e8897057d35b610d901b047a083262ec21b043a0ea46a983ad1ef20e8c742837707ce020c6b68c5d088e3cdc4644d6d967e4af43ee8def1be246242958de7224a37cc212865f183d359610d821d0a9a0f9a622c03511463d647bc8d530d36092480d8d6504151a6e12484670d3631126b2c4e109a24d0c1e985de9aa742cc96748b3916640045724d4f895205ca69fc02f21a9157e27a855e9a7b142c685816a9a73255c7fd89469a6f04fc72383169a2b36f46f34cfb84624a52679c4f70b99334e6608dba897f16b425f4ccba4aa45421a7c34f06962aaa650d14b1c252e9e65082eb05e22e9a650c9e105da275a649d10f19ad105e70d84171b0531b61128ef496ef1a8434c846f16ed150634c82b30a81315e36782f726d91c7679b9255243116be2d784448dcb088c121409580de1c7437287bd1e7a025419990fe979b3ae48114b7f81060f9a1bbc0a506ed0fb6636939886ef0e6c9a1856d0d3e137c2568fd71d0a4804464918707ce112c1d88b3323120e3436387210eb61e0c1bb8b7f07da39fa5bfc4251bcd18ae5e68e391b390e6e315839b268620a24c5c63f1fe5240e4c58e85058918ae1cd934320d2137c00e86cb0bfa18ac2eb89030cde207462b81cf16fd315e2fe898b1d0a231a481c6cb12050e6e256839a90df00744378a288737139c052856d095a1a0c2ee85d501f203ec1cd4941a1c60f9a1cdc56d044647f47eb934309be007412381f9045a07ec01284eb0736148a34fc56d014a1d04952803b014a12b444b850112820e7c8378c9304461a7c7eb84df003a1764900920b07ea315c116913699273a147eb8c7f88962322390c72106c931ce10d851e98cb1a649ad44df814a137a424c01d1091316e18191a30601137e26f84fb2549137e1d6856d2166088c632874118b64d0c123822f03f24a948ec85332632007446e821101f603e474284de98b742cc62d92a498cb15b43a0822318ca4d0c11e92c90c4a1c9c65291110c7e0832632d0b30446007412381fb0462210c29783f4842319d433788d10421316e46e829102e619d43378ef08c331b0c30c4c5782e6088c393820c988b30dc1214c11a0e20e1227fc4ff01223042243c44b088e1a6435084871415199e3338192981337bc6048e1e982313f427c8bf58c5e04f25e2cc3d20862a3a30bc61721312e8634d8466946342844b6459781f600f225fc4bf1ac9133e26984cf22250ffe94e8e09082e35f2001c597001a000c20f83ff0709252e76e90a720b511e61b9894a86a706340d9835308f222840b54479831a06cc1a986a4832f11140cb819908f2457a516c2f705c525c64b88a3108ba28b2424c849194907d629c81f4970b351c53b47558eaa33625c0ce8b1c96104c7294b7f87a6091a2afc65f0abd2dde15b81d696eb07848e643e5a33228ac43d43e387ca0f8c3414a9d9a6204946c248578562215c0c94a2b8bf612c24f2c801255631a2191c32313ca28ac54e464f8b5a193c0cc48afa3b622ba5aec62f2402179a3c5c78b2356078489c8d989683387494f480ba046427c1ce40678082019a33bc6790ced0fa61f482df059a2dda03fc07f1016152c6324b1d80e24b9214cc40b05312b7619b8aa0956b3bdc7864a8ba1b644442574a65842e349a529c3d50d050e9626783a481af035c1878746946744447be4a27846a34fa42bc07f061e34e4861444d8d5a1132353c5a9164d191e74986468d3f1a7c35346339466215a033c067005618ca103c2072251215e42b8a26945f43047004a2b956a0cac51549ff900e492a36dc4f70db527965298a9c92c7258c71284f31c4d258e27784ed1c51191e32384ea928b085c6b340dd9aae03747c048d5945e2b72368c7210da1230639088c1034e25222e7c8d512d1067e0cf85ce92773b7c15992f892472c745bf8a94921b2e0449d48cb927a071449148c18e421b444f548b5a4de204c109924a915f19f45e28cfa90cf32fc4334875a54237da42bcb412219205e0d481ad11dd1b460d78d148a8336d463f40918a820074048861f0c4e1b4442486270c4a230a368c4f9025208fc74b409181221b442a081290492187431184fd003a0d4c29e921304851e3e29e8d4e8da304a42a080910492187431184fd06a63a5a140ce8d249502462a080910d96469c4614091825209242a091a702520f6c1e483df2556433436890af05ee1b3c46d86290bf63e3c203809101161e3c7ac83a321ce) (ReplayFast.packedGroup 6 0xf34254856a913317c425984b7177206042db868f02fa05e43459119147230ac2b5c94f1505121675180cc87830a3c97c4397897212cc1e383c10ad60e5c25a8bf9077e22b45f683bb030227dc44c889f06f62d1c0808bff090a218c5e44485830216dc3478425225d0f0625984b9096a2fe41e383bf078222b45f6856b07760df40c084850b4e27dc44c85fb10ee472401a83ae913312e444c4485896a12cc2229303088e1a840c68485181a30cc22f8a14929f0ccc8de4777897212d42598bf88b5f16bc98190fa8d2712e42598a728b430e7c63d43bb98b2118c1dd8c9a88032bec1d68c4e8777325c1e283a707520eec3b8877b243e327a1ddd0d315f63152066c5a1019a10020c0c3bb18b20f640c044a1a40e33d2218d2e919c1060634983bb030232d42188c5f19da33a43bb84a1079633823bbc4310d2633a42138cb48ee700ac0188c428d270f741dd8c58879b12d425b84b31856129c61043bb830232c421884b9096e0f343498c97074e0ea467b8c5500860e443b8877b07760f1467f4693873e0e8467543cd88620f34231c39f192d0f3665a84310c2212e425b84b3079a337c34984630f1a1db41dd83c519e11a4e65a842707aa33d21e6c611097212dc25990d30ee61dc43c8877b08c60eec2178427079a0ea463b8ce909ef354c7ad43cd8a4a0ebc64f83cd194d10c665a842b25e5060665a83d70d2613dc2a884b909660f241ed81810eee33f42188bec8d270f7c25c84b718be1a4c1d683a1189e337c02183910ee21dec1e4921f19c11a4e65a8ceb0c2212e425980910c5e2ff20c0c693097205e40c0868b0966253c7888bfa95f712e425b92e695ef33443f046af8d66398a33bc69d09d232b207ac6770bb203d47d644098d5e46dc2044a35843646bc0b549a3a732479c2cd491f835a4aca42acb0310aa2bdc73d8a3515f62c1448f848b093a12445848b010c82485c121491f923e02bc58189a300ca21b273dcb0310aa2bdc7498243036639ec3678f73106e39fa749c91f1346069c5818e9309821e9c37780651da62bea749c6c5160921565818afb0d92247c42a89a29d170f641d74e7f9612123c5804e7b913a2c0a238c13508e139c616f92369b03280c97e8a7a955b073420a42818ba2175c41085d901b2189430e8cd505f60fd432181cf0501264655682d513211b462ab8fba882f105c20884291b01148e7eb85230da10c2e75e830b026629e2706c971034606844894d679ace356a68acd151c1939be71281df1b8d359e6b381df1aa939ae6b392871c0136be8598dae8da342cc36843cfa1660f3a20ed0b30839399e859908a999742cc6654c45a1663112333d0b30ccd08468598210890f42cc24345afa16616ba38ed0b30e39215e8598856897f42cc25f4e65a166410206bd0b301ad193e859864e944f42cc513478fa1661e3a388d0b30e2136868598da086b342cc1ac45c3a166170a2f6d0b30bd905968598164993342cc64c4b25a1662c92643d0b3190d202685988089a8b42cc6a24167a166059a71ad0b31c691ec685987b09cc742cc8614e61a166482a2a2d0b30a89152685985489baf42cc6eb4e5fa166457a3e3d0b30f8d394e8598f509b4b42cc6d24cd5a166335261ad0b31869137685984dc801742cc0054b07a1662c1a42dd0b310b52166859885895bf42cc56f453da16614f2505d0b314151c7e859871e8e8f42cc3a34835a16620d24f4d0b313d1234685988d0903742cc40d45ada16616b2355d0b30d551a9685986a488db42cc23643f5a1660fd2083d0b3020d066e859819a833342cc0cc4193a166064a6e4c22f23e9370e859815d1cda058c0054a9b95ae267422e8ae48f3342cc0df879882e305c4798923322d2304a4c9d0b31536264a05bd0b31b86007c05b4d6d865635ea659d0b3229646dc25f4bb1a1662ec41064b27964e39ea2bfc57f238124ee3388333138917a68598d6c840f08c410345e38bc617a48598627051611b4659864321660a2c06985410bde32cc49d864e8bc742cc14580d30a8239742f18e5f1b92394c5aa931922ca0c4494a81989b930a2c72e85e31cbe0da45aa8dc9048d397e859885726323e4272ec3670605394e85981f7046232ca2f1cb550bc5392e2ea85dd09d5098600a82611cdd391685992209c8710ac2168d888f3f0874894471b89ea1c6c3cf4e4187ba088a71fc3ad1c770f5c04880d89c7308d47f24e379ad6381410b8e289c6309cc13f8d76867f270c19f8972959f0d445674363875a0d8a2dac01d0436028c1af42ef85de16d44fd446f8cde19d42374e278d8e450a711cd87042635d26a0cd411c1d387e2d48f228a7713d429d4e1d84260c1c03981f49c37085c2794a5594ea0c9c52a47bf8f7e131a704c11125a936c60d9816a8cf722dc26044f38cb613cc33d4cc580a201a236dc6db1989332611281d68b9b13cc2e68f951991095632d84f30a7243fc3dd8eaf0e66166412a4daf856a36ba6a0cead1b9d33ee2bc8aea99a3467c3954b9d872e0eba532c45b0115231e6878a651a6508ae2bc822a918309c408047f38d7e1fca3a1c2f5118d12c67af84b08da313ac40e853d0d0119fe9668ec504d5032609280c8880b138420245ef8bde33421b9c373173917a62a38cfa800713dc0014421a16610822a0c6a90a81014e029874287370b241cd41438286)) (q (ReplayFast.packedGroup 6 0xa5c28b805703b604742878a61120e06f65a68b5108ae26da004c0570fd2015c71c84fb0012188468c4009801206f408a859f0a86015c6128a28801313ec0de8517057a066440e8009031a0ae42cf90130a86015c7608fe5047a0a4c20c459f9d8215ae1d680d88a873de476080d900ae31d40678195030e06f40948223184a3992287c27100ae3f9411a84f10a2e076c15c8ec11d0113c628b81bd0f6223721e2c3c5075d134613882fe898b00c488f44c38d861af461f44b984ce16c4135405584e2015470944b7903621641d744b5916622f456844b3999e3b0c61b44a5835e1bca250c24903f6091a242c1b320910ab60e287e10d220ab2241c02f0056343a240c4ad089b0a04341439b85920e6c4e3421d8cde19d40cc41ef826607bc447417d843a09242a184ff0ade1b3406c836b030a228c1058f4d0492190c4618ef3030e0c3c3218543037e19e427e85a9079227940be90d7089a090c0a488c88093143c0244465835e06844c04463a606169c8d244418cb61efc970425f84be0a6a218c1cd0c05104e9228d1e80eb246403a89168803027c01e43fd87fa31744b2849112d50fee3218319078708c40cc43c18bae17444108daa85a3039c19b8d7a847f2b7455d42058746111a0b3c22f040904ee11f85dd02ce04ec1e1823f0bba059c09d8281060504ee2d4826d027645540d98bf682cf0f040b38e89138208fc2ee84d1050216a472e82b10d6636b42568aec82cf04fc32189c1047e177426882810782316c17f8f2116ca0ac46d68166847f0a042d485e5051a0f02103c66d0ce608fc0cc84fd0ada090c1e685a70b5212043368673047e066427e856d040e41bc33c83df02e63a0c74282810ca2053c1e682350baa403c3938c4b05a206cc17f8ef285a30bf416883d7094a2e04746423f87ae19e41ef801d0b4619b40be81731c5a0a0427e85610d5a3dd4048823f075d0a06140801d0cda1b2c1fd88a503310fee14085d10bae0f342b6824287f3002c28e43e5920e28621e6c22500422082140c6cb050212b481343c386ee0922140c28107830ddc4e342c7814a1d02140c6250c3a1b2c777801d0bae17641e092b107861a8c337881d079a0f9421a82fb039e0a0405281731d0a455416342818c4a187400e86cb10f60a049379285249622d420882171806358a1f2c63f0366023411e887b07ca420c6ab43e590f6007440e863f0a163c2c050884b00d205bc38f823311690f363658247048606cc7b943c38d9642e21e0c61d0d963bbc00e85d10bae17641e082fb07861a8c41743c38d96187400e884703310f068d2811d1c923b1441090d7033220cc16343bb8cda19cc2e1400180022b3a1dcc0011e310ede0008aa6872f0004816439180021c221c7c0010e19060e00081828303000436e417980021c2a0acc0010f6d04ae00087b4819b00043d940c3a33221241f2407588c2238202ac4bf0e91002627d88d109d500060008009006210b402a84b70966049423287910ece0e1427a815907be32c202ac38f188d0006000815908c60152004c001001201d42d08c7680eb00240ac807501363a9203ac07501860e7c0c08159006e3aa40958ce5051e0332095c159006e40943be8ce5019b33342428400818701d40ac8037097212cc0b4801d1b8640941cf8ce519d210445f640758002326a02ac3d919bd002600480c302b200dc02a80cd02c63aa202ac159003a035401b800100ea00949798055084a1282066c159006e03340ae8ea8819b06042d38f4f0002064c2208c9a8187056497983dd02f10026000800918f60e8c004800118f6030c1d08c8481870024621877318fa104c1c880c3025631c2061c181096a12dc3f387610f0a0fec06680c318de011415783ba872312dc259841307221192004c009000232ac1d08c9a872312d425b878d0f221e143b3873907f10026004838f80020e8c64d4009988e13c425b84b3005600241c287610ece1e143c88465025605640c084b5096e328c64883fb0522030c795400982b2104c21283dd1a0900060008cab079a00041e18ceb0862434a000c3c3000210043bc876f078100060ac83cb07ba0e5c00086d50ec200243b8877b097212d497584c5076d00266808cfd09ea10941bf400182b20f2c25c84b5096e2bec1c8838f0012000426183830ec21db41dc83ad18a110c63b8877b080305641ef83cb086233b21e6c4f121a6056497583cb193d0f0e1ec81588783434c2008cea87770784635439787be05620bcc42d084a32020acc17902b21a4c25984b917da27dc0748c6682fb13f4339856110b213aa0bcc4b5096612e45fc8d4f02b30f340c083c30b4e3d3c3bb839701c20eec1be85b70d1e12e40bc84b317da2ffc0ac868907ce45545d58551264a0a447668b8302fa29cc4318bc913ee0b6419387cc82fb05e4345859e82b312cc25c8bed0eee0604347817d02f21a2c2548a7302b21cd41e08b46879b06041e185a71e9e1ddc1cb83bb06fa190440084a7031a0f9c27e86730ac2007435684eb0f1e46ea1e1c0e1072e1ddc1e6856b0786120c350818d089115ae3bb83970be212a434981598eee129c24580e1030216dc34784b902fa05e434584b30ad6056438187f10cca2ffa2b5c4b909662eac3bb84b3094e12e41998bfe879b17c40c085b70d1e05f40bc868b096e12cc6028bb91132) (ReplayFast.packedGroup 6 0x6cc964835b13ce22f40d38981104201941e9808d059202440de817f0916180c0b7844d16ae2b5c5c88bb718260ca482b8bf30ed21d2a0bfc0651e5a21b464187a502fe021c37d937f01c23e6c0b984a316ae2b5c4c58329176d128e14088490b6106f645e835b13ce260441083d3059201940d992c90ca2128c796886d19061e940bf80af010e1bec9bf80e102d6421c5148141131636f445e835b13ce069c36793510d1a15c42718a0b050a43840de44a38ca20f4c964848b02de12d425189598aae0d0c4ac498b80ca21b40578ac71f822fca410c01d047a04a442a80ad07a6023436281a700ca4dc4803845710da2e1c245882102de2e4484e8b8893030d6c4f388bd130208f4046885526e22e2a4c0c98105024d0c048908e93034b245a88ad1117a30642ab834307a625660488e02927708f442a49179502039c5ab4907920a0d1449548c385ee293c5c88865163522f64b29189120e2d4c4ac88c314fa068450291f9124a019417b8b8d021e464437e86ef1179241e4838a051836118460a4907920e2f4c17c893b122e307249dc90717a630544ac88c314fa06840bd905f15a61e9c11e86ef10aa253c50249178bb2221a461ca05182a230c5f78959034e019476986e90dde1d143d384611836301c48b84c109160f4c9648b53003a024417b8603104205bc5c68bb5183a008c60749178d7624ec60e8091122e0a044244965920e2f4a4a7c0ad16d1230e4618bd2928b1a54048836a8abb05ec2ae493b8d921aec5e99343183924960808e2b1af1245e1408a2a920f2814461c2eb12b206b40328c151dca1d6c37888bd92b23b4c5f740f581ea32f2459c94717a614945e883a7178e15dc057840f10a6222424580870f9e1e0c1f783b10bee0f9a457c0cf1b2912fe25f8a2e81230f5c04848ad86ce064a452c0cf02010ae632882b891333cb43d386ef035e3b4c0f1840e911f0b241e986cf1de6067444786b91132227c24e88a51e5a3bac8038a99047a267c16c8ae8914b249416c88e4913f26f416c8b1e913325cc16c8a36911f26fc16c8b20910f15846528849193921961a28864910b067c5c98f3e90e30a0426f903a906704045bd8d789043211c14092c09017078468b480186562ae22f4c6cf0bd11ff667c89788fe30d9c25f47e7815e15dc2524603836612140678f428133027c04c86028f9b0be42b047c78f461f0c40a417b893a05ea0d1c1a30922441a3dfc0110032073416e47b78cee336a131c4e104c608323dac98113ba0ccc50f454b8a962922228c451151e113c54247b39eb6036214cd0f505311e5e68b84371a690dd61c5840506e919b61238da3049109ee2cc827b0cb633ca334c99915c2117456944c39e86033c8244277898609da2f4c8430c611706336867282df06cc0a08863019e05ba1fcc64b0bd10f7e14086cb095a18a44528f5e819f058c0ae88a107be033c1ec809b003a00dc8b683af1b86002c17f902510323f5440540cf82c6057445083df1d16026c00e815d02c600dc6e1800b22da3cac81280cf259a0e747ea83f9213e0bec3678629050204ba1efc5c10c3e0f7c04d801d006e0e848e480a510f517061ef80a523310f7e04d8037041e0f7c1e583d902c60574450801d02d2170433493191b5a340c0c946698d26142c0ae85e306351706107801d059232243428d410486092421283a10b82189430f8669011a14c42978849239234dc6348d1b0925170668181930b823db429d8a0c8f23178c723462ba0460bea304c23322b514ee00f8db6810b021411140018de20002183cd871aea35ec6bb8d7f060e14ea2f8c6cd1ddd095613d8254866b0cdc19a897082931b2c0a441a985d606a220ac32b0be106fe0df860887f71b341fd411b823610522ffc18d1b5d130e70a862a81af063c06b44058bfe1012016d0710059081e36384c282cf01ec0b3413b840e04ea130c01f04c11e3e28091c48ac7158c4c5478d984e321a3c2cc7304911dee00e88ae8ef31b34519471191b21c421abc27106ad1dde4548b0c8ee74c5c3cb4095842602523b8c6a9175106a60d48b388edf3a544044739803a324a333ce6f1be5084627d821081af061406b4647803a191a1afc01d06bd16ae2d58666897b35e46c281df1ae50f3e1e7829a82f712f482f817b110a1e8a396cfb716bd1c7e08e8aac8e1b06cc36688708e1712647fd4709868e069424e85570da21a347d546f38d7e2a1a36ec6cd22223fb433e407980f247da361c1c515ed1af61128fe68d670f7c1ee86808d5718e42c840cd819a1f12349c5470a9611b20a4c5d702911a3e40381f704451a2e6d98da9085e39ca241c4831a52009c6af402d9abe00b46be468980260064393884c83df3c0c3a281ee8cef17f416e467393261032336d1b70d551826730837a8be304cc82a45c38fa234ec30445bd91464724464415582aa0ba22d8d21d1949168e6bd8de504ea376a2d0ce01128a38922cfc49d110d08a62bc80ad1d223fd4114438f871e1cb411445618d9a0dac0c3859f0252090c2b084fd17e9158600e8561199604f433685a10f8e23222d0c3cd1192169c3fe459f8ada15aa2a1cb5312564dc458d450f847a08346ce4419830e06547428e66857b04046118d7885730ba42de8d88852f24ec33b41db91de28144f3913513e50026004854300ae3b0428b81db0572))) (q (q (ReplayFast.packedGroup 6 0x301c22692c50a5a4b6409986b9066618e4717859121211136227845d11e2284c83689a485bb14bc16e443196b624b4899840f19f50fee52d8d8e85bb0ab405983d3003a149408080230f6220cc4928d790ae210a48998299a3e203a40758a44852f2e4c137883d11ee260c511855d13bd09be59591308323008430d82ad23ba14bc8e785a910ee0644123861b055a18849b0861b0c420ab47f3878701b23bcc0c2901e8323188430d82ad23ba008429791cf0b5221dc2a282e309f6176412c828f053202cc1e98ef30046061424484af074e351a059c247004302cc0c882ad0c361efc8ba80d90a5e089401080a3013a0b7421882350f61064605983ad055a03640c881290b521e641114191855a0364094861b058208d442d82228167089401082ad09f602cc3258107046e0f3411a8231089a169c799813f020206440edc23d0ad5064641483ad03b502ce1d682ad0c420364059823510b61fa4468801b04de13c46ce8e75052502ce27d861b044a008429783f50c420ab42288195016a02cc1178237020e23443d88645052e11244dc8190852f0ab406c8d9d047a089401092b1074e0fec66d829707ba351a14bce6d052e44b21fdc2ad0a4a34941fd8e6d10463792228c2ad01b208f427d861b044a008429783f5089a1ec4414823108a236721fdcd791b2e0fea228c2ad01b237940528806889b089401085d30aca1e6434341db855a14946bc8d25024a076c1d38d9687f704940ed43f58ba20f341fa43ef88a2233a1e0c6e90de23c0c3e787f311122902194c6190fc643f2156c62509f60ab41f7862509f60ca42f2931907810ca631285a70baa0ca21f7c3a10c4a171a1e7d0c90b5d0f0e47d896b08c225ba1e0c01d09f6232435691bf1c96175428a85110be64752194cd4305fd0ab681c85328553388c6bd40578aee015a126c5771df63f7a0dec4c51af906468588292829315e402bc6bf0b1d004627c8683049a052402b84df1fca004492c414980ae06440de405789f231948ed814909a6015c0dec1bd048d09361168e40837b13e4116822307ba1a0a02bc51709be08f42f98fe51e9217b400d805706ce40f20c8c23d02ff0bcc7a4414989f21a0c88883dd0cd904464f389d9064a25ea07ac2f3079d002600482c28187255c5f680af0046255c5e888bd25a6280a04bc64b1e6d008e061809705f205fc1ad89e7117a03d4568823d10aa15e40a492310d9e025c17c835b13ce05fc06180f515a208f442a88bd0af205243168631015a0d440328ef3030a008c53d8885003a369c60c8565203e2ecc0888c051b7e1c5c5c541118c7204cc088819103062e2c3a58ac5114d05262f585fd0bf62e2c93e82d90d8503d601180c318a6025c0bf835b13ce221445e81bd18321c045f640c3812e0be40bf835b13ce1b3c45e80c30bf6093442a823d0ad618c2061c09702fe0d6c4f38023110a007445e814910aa29dc06182f906b6279c05685790d8a019480384a520be149443d80f51815052611e887b004629dc061c17f06b6279c45e808f0186019464140c3812e05fc45e848b018617643e6868281873bac60540978046025c53b802306b6279c0bf8097018604040a480e722e5052645e835b13ce052417b84571c122e1c5a693711fee215411e8acc82930d6c4f38d7908ae47e45a640c382020d6c06189e6812f008c080817f06b6279c04b80c394f62d44073814901ce0b2417b8b8b021e4dfc6bd86f906823c0c39e8ad1055a24ea04bc5fb02fe0d6c4f38023110a1b3c00e88bd012e0194061885514e215dc0578ed30fce21b4374852509161dfc5a486290b360fbc048838d076211141548bcb075e0f9c11e8f088553211c34040c38d9e030c126c0ad0af2019425285251691030e17b936f149d025e011810102fe0d6c4f38885117a093404b8855018615b419480e7055235ec17b832b015a019438b886d16e2122c34a4329812e21541ad89e7145a150a154c35b13ce039c0a4d1f91af1030e1218097849a05fc45e85fb004604041ad89e70d9e007411e80650552024417b80971af60ca41a0832b156e030c32183fb0d4e39840a443298bf62a8471188470785025e04b808f1906211c80242a986b6279c0bf80230202093411e8065117a00741548097011e320c24588470ac23c82154c35b13ce35e48fc82d91636211c1e08886849b008c080817f06b6279c44288bd049a24ec36282a9200e417a154c10106b6279c48b8b5700ca47e438b88c31af109361268eeb122e2d5c7348d7a849b2a844328ad682ff008c0bf895d049a04045bd89071af509364ab835b13ce093422b8952849b255c45e835b13ce093448a823d10aa15e436782f9004624140bf895d093a22145a4852522610936011890512ae05fc4ae8709117905fe0bf8643049a1f34654424d82fe190c011890506b6279c44286cf117a04045bd892b1af60d0448a823d10aa47e42bc883301220bdc6528ee712723dfc3128b27021e07146c681ed044e2dd4830872a82ff008c482894302fe06f62ec82f9110d05fe0808b7b1ada24aa011c1bd07a60244438817f12ae22f41ad89e7036606f411e8855011a24e40e28579259224ac8fc81ab0d8a257441b80a51172255401189431f3634dc0f68fcf044d008e12682a9004506f60bf88bd259224ac48a83d3012212044ac895c82ff) (ReplayFast.packedGroup 6 0x7464644b5803a375a252c01d22cd128e00e8dc0891300743254481803a335a23bc01d10ed118e00e884a88ab00744234451803a210a226c01d107d112e00e91c882eb00740ba4427803a207220cc01d1031009600e8024802f17f400b44118a16151c6014011804200421ebc7b712bd05de68f802102ee34d21e2c0ed1ad90ef603890cf029e14dc3b087650eda1ef41de8ebf08d6452213bc5b308ed08e67478e8a80ff08b45bb824705e60d9c1b482390a3601fa12acf0901b1084e13c8d22827741bc09d868283c705c42579284803f083400f8ea5242904de1098254808704dc3714027804e0f5c701402787aa0ea469383d9074e38041cf8df903c637940218dff0aa2112c01d83c51bf6009c70289e30d06109c32c8c1f08321132013cd5d00e20ea4693802704ee0a446ed885d082237f2225c3a91a4e37fc1ec844a889b4af4167444b82e635342258d7a824302fc37481210301112e0928c288823104436c4445819e3d92219c1251af510c601a842100d110a661a80c0881732841fb4403835e3b5476943f9959611844c743b982a22a521c7d00b0ff901fe2ff807f03250a861a8838e82b302b40ac83b90e620a843f0424d812209321fbc5a31c6235e413c8dd882fb02440be43cf8c3a188c280821d11a220b409784ea8783007c0098c3703f209221ddcd9f09c50e6e4038d7a87270ac49414387853218546114381820235e414cc2991b010dee22e89f086df41443d58d1086b315a491643298c4e187c3498dd6863719c419389c485df4d9c3b942e18852109c6c442dd8c9e0a6a16ac1c5044d09065078c2f04810b3e60592db25b10b2e2fd8462852f04ec14782e884ef00ec44b426f8122158496f41378a6e14241b784ed0f5e010c1b7876d0da60fdc09b92e4849b04a406c421180d2013402580191eb632642de88c902de1aa472f8c8c8403434436f915680df0abc1b383690f91003e037800f198d076e1e98f0883733f343c08f2c8013002416041919c8635f42178e1082db47e491d4155967e102c14a414582aa076c0c888a70d9e3bcc0c2831b0042051413b829b110e0f4c1d38525111606e4245816c83b705540ed4191832200840a283a7030e315c5f2419182aa0084298852f0d9e3bcc0c28145074e0074325831d030e47440ff89cc82ab0554048819104460e9c010814507ba06e20c8c3a70042055400e869310ee0514100809110920642100c23d02a9064617c82f706ce06e451a8190837310cc011419180461fe42578edd25f2100c1ac415580460e9c010814505ee0be40c88091109206e41d681548373024434581b926ee390c0928d7c833b262422e8aa483231d2476e81878ff2008a0aac7971a5105160a282f90202033c01182f70f221c9c1d6809100420e9c2928849030e05540c88d570cd206741008a9f121e2aa434b8988840321d46c9842b1a9506766ab81b9033a0f1c2dd419d9aae120c0a78ab5037221d41c1842b0ed635ac373838083231a4c1054187828a0be408082f70f22033c393823d1b3a1a4c10691af0635051601086cf07a63bcc0808185075a0a54069852f0a62036462b8ed7028a1d1a0bbd2671be905b65798431111e0fec6f24155803a0fe41048a6c817b08c46d040679a4e345c1428d3480af08f41b38ade805300a451d897305aa28da014c02912f20b2c4ba402985c20b3c5264021855a13ec0108d1902aa461421c8029074e064405e852500ae42c4864816d094e019a02bc3a703220ab427d80211a3205548c280bd07421494222801d0b6e0f3c7eb848b02da461c8c4861500ad055601088c880cf0e9c0c883ad00420e8427d8d19055a34946f38db91be637a46f7802b0dc2109476c838680530eb401084fb1a3200a40aa912c80530e9c0c880bd075a00841d084fb1a320ab42928d251af204940148de71b7237cc6f4887d09ea0e14033896511661d8489a839282ab064405e83ad09f6008468c82ad00b205540bb8fd7030e0a4c29a4187855a008427d815507360e9c05e8d190b523fa40c38d4721ae17848ef87dc830f234c394811082ef0ab401084fb052e055202bc41b00ae05dc6778fca82ef015c7e591350d220ca45fe4057979227ac5f08b792372015c8518d9a82db05b40bb89350d8a0bbc20780af10a6122c7e8824c817b09bc01091bf004213ec2998513074e04a498c91d9047a007468c82ad0d9a08442f9881b06d606740c38ebb040202f404e8b7f044502f601083a70a4a31e40438ba508aa27d42bc80ad078202f2115c1830e5e08aa0c8c12903210a5e337867510362722137c2ad0ad506460108f1b07764aaa059c27124490086292802103220b7413780b3139e424447a8a1b134e0b342bc889f0fc217647818a1f0f8a1ae477640b384de0b7431080b3055a3bcc0c2802104860f4c00e81910b6e0b641728b9514a22c7c2ec85651732008c80f86b916e604cc19986aa84df09bc059845d004509be0598021003a112c137852f06f6008c2268c0684df188405982ad1de606140ce802104860f4c00e861b09f6149426c853d0a8a407c14b8c45180e122c1374297803a0a5c2458f00852f09bc42082968897188405982ad1de6061c30d844a85bb188405982ad1de6061c0c2802104860f4c00e81911e92186c2db82dd0bb2008c2b2901f08a2112e1d0844a88a3)) (q (ReplayFast.packedGroup 6 0x1f400482810d961a0422a83e501ce0f14089401b827a01f408380290ba2175c2ec82810d961a043218f3708aa0c2400d84f91d1606fe12481ad91ae091a083c5d9096e00a48fe83a905021764010810702023354014800908aa0c246a341078bb212dc01485d10bae3f5c5ae4029805200242ec8281020e0ea40808d70820f17442eb8107079a00a40d682ad048e478428d924a835b008492a4107835a19bc36581990bf2041c40f802907aa236c92541ad805219bc365881f0332335408385f90752236c89240838d8a40a2014c1ad0ba2175c0418028835b00a42e885d7079a06b412185d90ba2051401485d7079a1aa45ae86cb06ce074c0df81d70146027425385c10949075e33c822283a717443548519094e46920d6c009005205142e885d70bb21aa45ae828102020d9c1e684a707aa10241ff41138a5a113c22e89da805319bc00485d905021b2c0cc8cd50bf604040148d7907ca03b407340298cde1b2c2ec8281033217ec004802907ca0d04073d2c5089e11744be40298bb20a0401481010d9619bc0cc85fb0bf2041c40f85d10bae039c13f827310f6099411e81d71119039e2ec83e5001100a633786cb033200a42eb84510bb2207c2e88b27040607fc1224029805219bc36581990bf600242ec82810fda113c508407d8bb20a0408040298bae19bc36581990bf600242ec828100520cd4190833703fe296422984fe805319bc36581990bf6335440f80090bae1764140807d03fe214415e80290656114c4eb407d8bae19bc365819908a217ec66a881f001217442ec828106462c9c0f6854d040640c403e834100520af203ec971152e0d3c4898e0d15562af455f80ad022604d41c882a10f2a3a7a004c5d70bb20a0436580230012039c0d6807d03a6298c5cf834103fe08fa03ec07d0916002436581ad0bb2008c66a881f05020fa415e875f070101f601180090bee01f20e9c51103fe0cd20d6c5d9096e00243659277004617442eb83cd117a215414081ad03a61ac40618d390d8a401c40641d3835a008c140890514c63b8453d41ad8ba2175c45e83cd10aa008c14081d3120a298c0d686c7205229ea0e9c0230ba2175c1e688bd10aa039c19b89470346030a073c009004617442eb85d905021b2c51f8b3701ce0cec1928aa1165207fc25b86810916074a0ffc81f03320d540ff845083a72d4449583cd10aa22f40d1c5671019039e01185d9166e24ac00486cb027a2d4493b8ee0801317640048b51004617640048b37050228fc3218b29064a19045a7892b09223b82004c6430046176414080090a222e7a004c02305021ac400487450ea61d2c3d48641117a030c7ec894714ce3cb2004c0230bb20a0428f86430bb20a0400481010a7500262ec8281020248142eb84270c82190c31a86a10d961b24288800905920d843ad87a901ce068c1688a0081cf0a0422a8a76801304046bd80e70616105400491ad1395039e4ec80e714ad00261258275058200240e9871c8a3f2f4453d810105a2280a288c321066e295a20ac41520ae29e227fc321066e25da27ecbc1124110fe0138d70813f027c2cb4437816a1c7a203c13d10910fd629a882c802b005428843c9827a423a1d5c13d105d0e6e09e8f20827704f409d42a584362242151c13d0be1037610780dc84df1a3c319424d851a32ca115c8030eed07be19781ee800b10dc00241878ace3cb20bec35105460a94115413d84de04a40c3813d023a065404884ff0f3e15bc1cd80d8827b04a409e80910f66061c1378129096e02440be90e121f20a720bec129012203640c3817d087e2cca0bec26f0252061c09e84b701224af422390f9049a192414e413d8252090c13790cd096e05f412492c921d604f20bec187096e09bc0be92ab012213fc8f18283075609240d9932f02e64bbc06c43aba19a03e407d8f5d251630da0c3c4b704de061c09490cc830f0fd413781290bee0f2420392ab09fa38ec1d58f1b030e3d64964908087eb0fd427ec26f079217dc01084fd0bbe4b24257817102524aac8f0824d1eaa024460443db8142165a1e4c091025209242b0812907b60f2486684ff25463e3a275c02315750d7e1af8806896f04a471f83bf07eb02445fa43bf825209bc5ac41cf839e091a1cdd2c304850e1e5ab88bd147e2d44775892a8533123c7e0401d8b020072054c0271bed020e1e6824680fb1b2c340401b836a3e2c1d0839f07460b24048829900361a8c8d3863f243a190403e83e7010e0b2414c87051f16091c1fa924b0152284452383ff0d8a011c48f870e80fb0de4041807d0a3d006e365839f074612dc1ce80190036002c0a684a722320efc275429987360a641c38c2309162e1473b82ce87eb1b2c30e85d707ea0f3442c8785078231e22b4c38b1c791596391901f2319157625484e684d3099c88b826882f30d4405681788aa33374477454785ce14ac3f986910d6d150e179823d03a913e68fe84f88a7b289c6d241bd998606f229dcc23173e35ea29ac2812019007600e857e8653007419443cf803a0f3a1fac01d07e9084600e82108a4700742f44097803a025a288c01d0a750dd600e837487bf00741ef4509803a309227cc01d0a4513c600e8e6c89d700746e844e3803a3c4a0a3c01d028d11fe00e847e82cb00740b24289803a0a22269c01d1a890a0e00e8282898b) (ReplayFast.packedGroup 6 0x25c55040ab812e067404980fd0156042c09590690c2903f608380ab021604ac0918093027a006c07e891d126618547fd83270272249a07ec12b012603f4055810b03623c5c3d6875d024605649af899e82b304ac04980fd0156042c0d88f170f5a1d749cc8ee1020e006c09e813905d626c209cc2c9245207dc41486a104c21efc2848222820f04ac04980fd0156042c0d88f170f5a1d7408388fd1dc24e648a0801b26be0cfa055c23d024602aa096c0a5036641642738b0b007608f44a082228247041c04b80930246122c2468589025a04e44b882a3154504e61cd86410e1a290a096c5890126048c24c8107012e292c5548837092504ae049845b1262117424c801b1385048e049812301fa061c04941078126041c091c45d11c9041e049849b020e068c07e41078126069407e849b1e2e1eb43ae810702463b940854123825608f405541078246041c096810b0126069407e849b1e2e1eb43ae814f02723b8422e833e8273042c66c8932825b08f4095c0970339041e44081068247247404980fd0936226457540ab812611744cf406180c202aa04bc09701fb024c4df80e788ba22f204bc0970036224a04bc0970126162c5ab40978126025c49488e50aee06ac07386d0812f19442ab8093012e042c19e904f255e2d0a04bc55701fa024c04b8655025a1184498814502460cc47004097812604ac7e0848b0a5624c41e9860302de025a096c48b012606bc4da89bb0e02021c431412b81260cc4095852b126104ae2ab81af07a6023416481231e5a1b441dd87a50d2215dc2ba857309de1bec39f8879136a2c64032810f055609f4096412387a6122c247816f0c062cb207ec09301fa292c0918499070d048e52581af0da215dc51e40fd81263bac04786c5169602bc74c849b16ad039e24c892a812f024c04b8b4b05322d1204bc57701ce1f3c04b85cb16c1039e04986c5035e1ea424984c0812f02bc2bb80930d8a06bc3a587cf0b96424c2c7887f11062cd42aa8553069a04e431d8feb1d7a04ac10a859d0a0e039c1db84cd0c1e10f415385f48127024c1248093154a05641648b63125e025c5b380fd07a626f452283611e8e0d1c09140fd81fa0562091c5570dd61c9410c409782b2006c07e409382b21cdc04b8093168d03f641d89bc812f24bc0d389bc8127025c0918b63125e2cbc057857702b20b2407e893107a6006c5228b6707f604cc35c863901262c7c2fe83970dd21f1481a8ed2812f08f44978b6302b22bbc07e89310592025c577892f16c6056407e893100361b3c0a2889f171e207c097882d0b0503f62bb87f326ae1f140ee80fc82b326f40ac892f00ca05f45a3415996c624bc0ac8aa503a626f411e819483a724bc5b1810b0d8e26f403288bb168d065657780ad26e22db458f86f105ee1f3c379893082fb24bc0d38b630aee259c76989310de2006c3e785cb16cd05660358d25125e01944de4123847a2bba090c06b1a49014e0ca8053058903be74493750bdd029e0ca8392803f007c11e8300812715e4056835102fa0562036c06b192a185c317829d126101ae02f806b014e356a035c05f03a60af42108d79027a37cc0438c8f08a21164018c03109ea0e143b586e70dee017c69f8093001a01b403580ef02460482228cd7902a23792210c2bd00be074c01a845109ea3de403480511b7237a41bf87610ece1d9436a87d50f7a22c437084551bda10e459f8df50842356c70d8de48843108410784f31bc9115613890e688a304f46f942bd80be074c15e842b084a114427b8e5688a3017c15f82bc882b2e6c16c8a20881323e416c893c87d3305c4ad88bd14fe43dc0bd8c83183e122c3ff8ce28103151404043e5814a09221e2c12507d90efe3499318872314a4167438188c220e21bec9870aae260a1b5c8fb0aae23da00ac01502050d561aa8c3e86c3396c49741fb83f61a1a1aad17f14450d3e94788bc86770e6c36685a509f10c161828be484d30abc1344335884e153c8c6432b89ea0dfc0188fc2864700640e6820c85a30b44937430b8152384432d8e0e8613002425842d18cb63662160c2711f3d0af643e81d2815702ac05f40d7853634ec06b40f59ca603d2150c53d047500a6067877d00510a065e68ec484eb234497f42738eb61d4c3c18f031fde1b847da40138026399a132c247049209161169386847f09240edcc63048d075e0a28246814f34948ba804b009a45dc1ee83cb047e074c053820f0436075c3c286a924aa2ccc12241d79a4a0f74053821b041e45d402691771eb20f2c0198cc5047e076c0c281d716661aa424341d79a4a3d640e9837d048a18bc15f81d6848b0df409e924f0ec60dfc3338c09224a1d9471987bd0abd076e09e8ef306d61a643678b330482199c604865f2249029e8ba804b009a45dc7ac88a30066331483280a704921a6c0ed81b3090a119c450850b0d32050427091d4820b09c4082423f875a34920e9c1d31bcd075e464862f004643d46cb41d3875234920c0c223028a09220bccd931a4d044e004862e82172cdc4d9845d1675041e00d893081cf1cb42cd400f893a3cb43d187c31dfe1e843a287ad0d760d348108d0702662bc431c874d011219942cc810b02f2003c0c0407d80121b2c8c540299c9a11fa007c0ab001d006e004813d080e40ea004c021003600a42ec83bf0d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5a084c0e9128e117403e4043876a018c02190ce81d3461c08c8bdf230e04244a48bc9015e460c4668ac113d601945b6824f0dd21bac1c68f031dfe030c24f845301d21e6c5ec8ba3197e4af498181db15f2063486b87ea82b3006c8c3411980362f8a084c8cd158229a45ef9187129227ac0d3806517923b4c12786ed071a1bec0238cbf257a14fc0848ffd10dd045608a81190a1228a2008c0111a31041e956810682971c7468f413f849240ac123413b8aee166c77c8e9c826714c423b83cd1fe5003e09986b9093a1bfc007400b80160e7209cc3690fe104d61a08092825704f46af82171c1d048e14a8e810125047e45e8bd512b6268c5f840f5808a2d92050c0a101ea04f46ab40f5841e1f92050c3d901ea0084107811f049245dc05082f31089028607a917707b20084422820f01ea047c1248367048608cc11a82f7039a0ad415b89e90326048c05084628247083c0228ccf029a17cc174411f841e233402283eb01ea45dc010813d0f123594644410785260fdc04940f5841e09241218077008a08d411980e381fa0da41b380c180aa03d404940bd8536024a03cc8a101b101de38380cf08620362022c045027e01dc83280d9030a063465d814b00f20c5494c80bd05f2024c1048cd50e9102f6022814b027e01e494c80b100ee419406c8185031a32ec8fb9147031e02f4138874905fe0da410482ad1f3e3e7479d40bd8126011409f807720ca03640a58079253206140c68cbb05360ab405e80b103c502f6022813f00f2451c0604079808a063c09f8185031a32ec8a3807723ee419406c80b1017a1a8c1898079048608ec071814b027a2c8c454809300aa0ab41ee8a2f020e0aa464490110d09041e049866912e223546ff83450a562b9a071c2f7164502f6022807700f2090c0c7813f228e419406c82a10b021aa40c691f701c600840a280bc81c73cec548844880f3011409f807720ca0da406c4045808a036403c81b3114101e612a8045808a038c0588079020e0a341744107808a042c08380e3016202f686d813d151605c4342919880f33a6c1178316808b041c022903322b20c5a022c10701c602c403c83670326011408e88c8808b0ab47848ccf008a4be418b842903c501e6071812301261c8c1798107228e333c12183670326047c03c90db063a1a84351823b1d1e469203cc107199e451c071812301260bcc1b38193023e0da4121829b1e1202c403c80bd08862a243fc885f095e05c42a880651a5d048e138874905fe0ac4456410b845e090a083c3dd0c05038e08382f9115e038c0d98b6e81c7041c17c88af01260bdc367813d010e333c784810b04860d9c1528145117e08bc00d876f0f1a4be451785b70246038c517924b16ea084c68b40e3812e038c937412392e223540918997132a3e9c4ce41238cd2219448d8ae516ea320a085c2f901260bdc3678145062e01143c641078d9e119c12a40e386fa25fc07140fd9c2603de14e809281c701f41a0857b143e16fc50a40b18c861b3435940ab95ce1184572409b9152024a04bc097144619a404d898300fa05ec50d409b8156025c51186691436026c4f6833d1ff5026e04b8a2301621b3c964809301c618dc50b84a90135038e45e8097144619a41a18a1b0d7601f40d780ab20962052058ca1b117a116c51040ab812e288c45e84991435026e0b78466812f006c8c4407d91ea026c03e88eb0156237c73b80b080fb038c47088f500fa23cc47780f711f618dc47b86b90156237c09a8b93089e1cd44788093047a025c0a286cf1b6a2d2207bc01b012e23d2071c8ef11ee23d405588df0e1223ec00d809788b623e203ec07d0156237c47a809711c223dc38488fa812f23d447b807d11f61ae407188e30af202ac46f8b9320be1e943d087a70fbe3c0c3e580f701fa23a40a5864d063a07b40858093020e151c776822711ce078447c81df012d042e071807d11f623dc05588df172603f4474864d02960c740f6905f0f423c0c43988e7020f23dc471857905a903f682f87a30f863bfc3d08745093a18e419986ff1a0e1e6c79a9097012503de05588df1cee23aa071c0e311f601f632084a7073623ac47b813d00fa23e447a866b11d9038e47a80ab11be39dc11e88ea8157026c00d88fb0156038c47740ab81ee20dc05540f7813602ac00d88fb11ea04f4470836b11de12642548e208157026c05580b1803623ea055c8f30c6e23d4083809311de02c420d80ab0f8e4272058c8f301fa19441b588e10c6e026c47b88f50d8a1b3c11e83d3028a023447182c911ce15e40e2849511e217ec31482cb071a23b484280b101ee0fc207ec8f3020e024c07e85c511dd03f647a848f0c6e23dc36286610fde1f2c07e4107820e092408588fb07920b1c1488376821723bc0718107a592026e47a88f908b623ba012c1b3079212b409e870d07564d0c36685dd052204ec7eb932f02e64aec21382430822026c785802481fb424c47640e3815623ac38588f4815723ac47b86b9067a0c9c47088e9027a23d420d8499015623b426087a11e06088c0f681f7203a238a055c8eb067a02944704093815624ac0498247112602ac011409785ee0482007c00f01c61392049c097021602ac0498e71136e01942018b4281cb3cdc0109362812f08f404b400f9e5a1e8c77f81af001e03943cd40978156) (ReplayFast.packedGroup 6 0x4e3c050813d041e09246aa82431aae08c4085836906ce089429283a7028a00841d08b551d422ad46af8e37070610ac3b087670daa1c4c3ea8d691aba35841a0827b0dc210ec02480931ab210e46b1829f101209747a54055811e043c02a83471ab9015602a801317fe02bc0588577011e043c1d6805f01761bc43e78055119a004c050814f1aba359c7de834102d22f12087c20f029e3c22058c05f011e02ec3758eff00aa233400980a1041e06840a78c3b17f60d1c057810f1aba01140199065177a05947e48079091612cc351904480ab017c009808f034202ec0bd86ef0f4e015433d849b0142083c09e814f07460904784843907520eb49278d5f06fe35540ce876080ab23340a2808f0142083c0a78f091ace0be409a8d5c80272334058820f027a053c888801323b6015403b8d5711461b7202ac20f01c6042c7848d56802702c409e91110d9a083c0a7886118ca476c06c836702aa01540098d57199e0f8c03b8a0b1511004e1b386cd23b63194888820f0025015609e820f0d9a44448ed8c65024a05b46ab80138dba059c009805482db083c03b84110551055610788c708223222058c14f02aa0f740b680b1119905f66448125055102c6050820f004204f47eb86cd0162104445a416d841e3c220aac8cd011e05541978d5c82cb023c0d080ad1f8e07bc37441558042023c050938f0d9a023c09e8d570042168400480a10342053c02f83a301761bbc3d3815504623f4c4688f59001205940b6809304d60bfc7d483f682db2344004813d0bba13e4464848b09a614ac7968203177d0596004918882ab017c09e8d5703da002403c82292311043e61d8347011e053c3fa8471186103ae232807c801f0ccc007407982aa006c0758b1300f226b2075c24702aa03ac4d389a900361b3c0b6816510aa126479687a10efe043c02f844f134a26842fd8b490b3618a417c838d135e3912087c0eb135205944d3885509323cb43d386ef016a3b4c4d040eb90aa1174123815502ca01940be812105f2024c42a80eb05ee069c57a810f26fe1bf43778ed315f905f616c817d00f22bd20bec24702aa05b48f0415582aa2274588416d82ca055429281d7162a26ac0328b110fce2bfa0b4c2f901250596490807900f9058e964809282ab055427e845b10a90576230807c82ab0554295815d08c201f43f389a082bb269c490896715f905564d48461161d05262618d531f3504fe25387fe816b06bc0d5807c80f3117442a4061815a15e43978f030de21f145b681491112287202ec13f00ba05740b1821b00f10176017813d027e4c642b5805d045a31d40d691af036630d202ec3a1005e014c09f856b02d213ec5aa805d03fa0184455405d80a600bc09f816909f615ac07d8b5509e2017405a824708ce1a640aa405d805e014c1d684f100ba059446441698ad600bc29985150a26014c09f80fb16aa00840aa406180c223220aac12302aa22ac2f08d4282ab07f422588c8827f014c07c80fb027a04fc111816902ba058c3fb413f84922e8406c82431ef230da029c13d005e2d5446e90e701b2014c0919165219607dc7ed4053a1ce03640be8222805f05141238053046600bc12481dd027a06d40cd8186813f30b452a4053828a03940108ed7027e0eb4017801b00a6027a09fc24704920ecc09f409f813e349411083e0813f010c29f86711cee3e0a029c02f028a091c12481dd0a5e14c42fe805305de07ec23b825b020100be10481dd028a091c0218249003600841d380e52452048c069802f0126099c75c85fd1206077c24580c302da1852017c145048e09240729229074200840ee82091dae048c0ed83a7027a2ad40d288cd00360eb43058271013e11340aa84f10cee1e1402e88ab09060f1c2c982131a4a00bc26a8ee91e1d084e02183d706363472104c145048e092409e824483bf0d5c68e41dd804203f20edd303197e2f920e9c9ef130a28943aa89e080ab038c02a91111dbe0b7404941b98b5a11da0d8c48108fd06961e082468347105417887fa833b322c6b041959a6a343c6998d2d0cb6107c2e64187a3a6235a0c2c2d12495005e181801705f50606052818082fb00dc7588122805f04f472c8e4f1ade39441b7876b0dce00bc1de4171932213aa0b7d1fb17ba29ac24b8be682b308b468f4107820e03f208cc96d121625a42e78f16821319a40fb8a5c815702ac4ce40e980860b7c04988c90592233456187dd00c33b3412c9185027a32fc17183990a12235a021c0e902b204240d7806100862f5c84e87a70dde2f1c0578b6d13cd010e02180e90212461c0ac80610232123479687a10f261dfc22e804713e225e423992cb07e6166c1c69302808703a4084815900c204642468f2d0f4e1f2c37787a10f261dfc22e81af0dae23340a789f1104a4b2c2cd81b9081e2d7c7698043212501860748061023322f422e89ec80c303a408481af02b21b5c8c3813d119a05bc08c817109d62f3c05284a913ce018403286e90dde4b2c940877f0f4e3f3479683b10cbe009c1f3417181d2056408c8109035e1b5c24c8171098105be0748159023203a4084816f02e31e9c377806082df3cb482f849914c501860748109259602bc2bb8b6d13ce12649a880e9021206bc0ac86d709821e843bf8061008e10e49658fcd16be103c2cd8b1d0a4e1ee41ca411986f6)) (q (ReplayFast.packedGroup 6 0x36c278801b02360b3a06dc109008501ee123807f00f5028e21585cc80f707e40fb8291030a01ec34f84f1060210dc120407b8076492c148828b060206a40fe400d8126001c148828b001a49bc92588130f3a04dc6cc400d800e024c11180cf001a23642a1400d848e08cc0038223006e033c0da8e66800f083c0498007043601fc937807b051a003411e836905f2036c28080a311920a24790839f24f1036e9c7924d20a21dac37380db01c745c469540dba71e492c73c8071219e4c3c735880b1981028e11e84d7119209d487d8770801b01ec0498007043601fc9c7924b24de091c25081f703f208c4051924d20a21d843b6800d003638d466a846b163a34ac23d847d02e60ffc765400d81264e3c937924d20a21d84399803d249e0a340068359036100360218093051a1e749c7924b041e07f40a791610602003414f902304a20c9c12040a3848e08c40fb84a100fe492c10d80a30036074a051c501051a028c1ea818b10220fba051ca2909c60c0203dc093000e086c03f926f1cf2083c0c28d9900f6064492688c50db501ee003809300fe01ec12381f903ee12846cc81850536086c9c7924b24de294c05182f517ca061c1108a2906ea0b3a051c3010712028a03dc07f1b32061414d821b271e492c11e836706d20be4179807901b605ac0cd911123b619f4071807b202d066e0f781fb1a2e18441dc41879a2e108c69640a3a22a0902003c20f0126088c003828d03e6493c0de819b014608f41798baf249a49bc409879d070614e43b08b7d1d5e4d1c70e83d11a55028e0498007051a07cc927819b0446021c1648043048e0294051801b1526061c110890107da29720c3c5b50c8e07442e440a38446028c052809d048e0a3418081df03fa213c0c38fd708fe073c1e581c083fb08844138d3083bf028c04e84a3060216d40ef822a833702a421f8d7b1bb606ac7c940078336001c693419b812607cc0de829b041e066c926925b030a47a440941f387b2088a003c0930536083c6998d311a2e34d46908611085e196c29c8441098e149c3e987d70fb23abc23c86f50e9e34b40038225048e0d6c17983050691001e29c820f00f207cc0f88007047a00348bc804283df07bc0fdcdc5153a07144ea41f595b24d7c45e41ef96ea184451241dfa4be091a04fc901226a027a0eec24f1595076e17c919882ff05fc12341d39c6a157441141b183620c020d4cc6508fd0426084890103521a720e0c5d506b20cd20cec221033906be1038364835710cc69341a585d60bb40e9419d9a4e13a4692419b9e0e0eba0c3c84f043a0f1c2b1873882fb07dc0e0417b845e215a077d1e101dd05b665c801b227d059e06d856521e104ae09580a882cb00bc5aa40098f1e00245e54115822a1d0a09ac8d7224904b6287820a824b0c441878199032608c48fa8b068233219c464410f8536312422388c8803b0b2402182470f0a0bb417582d30d5200743df89d280e738846c18e0b1ba6385c21680731f31039e17c82f3119502de25f8092810702d403c8063016e122c0418015048e11740118cdc80e701cc3b087651d5e1ef40fa832d1d7d02de09e83e700f2018c00a82470af202ec05a80b701ce043c3d08f170dca04f487186950c0604641fe82f905ee411a087c07900c615e409e80b71e06049411340e79caa253a05bc13d002a018c03c80b5016e253c3748f03024a3c7a05bc13d00f2091c0e283e7076202dc17c82f7126e006c49f8c4d11fe04b412140b780c61b1400a813d016a01e405d824701ce115c0e183e7076215e4465896105e6468408e902312a22ccc804877f0f421f141b383691a4e3c5c2c680b70cbe1a544b740e7827a0f9c1d886c500ca078477687cf08ba1e0c804802312a1005603c8063027a01f400a87cf0f8a1bc478193591e3e021c092401580c601f403c80b50d8a401c796848b015a15e405d813d01ce1cbc378878326b2021c00a810f07ce3fe44fd410f8176018c03c807d002a091c1ad88c917d2279c17f906d20d628940128984802b091c00a844f01150056031807d00f21b147768525016a401c796848b027a0c2412382f90d9e039c39786f126b2021c3c1835b021e01f403c80b50d8a401c796838b07120e7c4f38e4520da0b8400a8a12821f018c03e8079016a1b148038f2d091604f412383e707623f3403e8079016a1b148038f2d091604f418489fd20da022a073c06300fa01e4056813d1e3e3b1c0f682430dca02ec12380e700c601f403c80b50d8a401c796848b027a04d44e9810f0d2a3924464413580360bdc4ea905f014a25d2087c0a5162d039e17c82f313a5018e60380e700f201f405680bb144210e4121820f016a27e408780430d9204d41b290a5123e1d4c13980631e061dd400d901d0dce288c73b90c4826b0b2416982e313a1043e05d8a2113f2090c03c80b5003628b451189d1210a1cbc3d4909d20be043c50b40bb81764602092c1ed0dc9043e41b8982817701e42bc80b5272e118450340b1847a01e2057c2f30125023e546890926e2294202ac6cf009e1c72024cc3905e2286a009c20f0092015409e824906b6011403b8013074e051498c850b02fa0aa46a0842d13cd004e10780490492011402a8013011e028409e81a107ba3a2c1c6924b268e0cbc5d6898d1785012602a808f0142083c09e80d9118e) (ReplayFast.packedGroup 6 0xba202bc27105fa0ebc1c682c90322140c08f80571a86283486b8b9d0505015e81188c8802f0e7c0008271037e0e2c00b927902e6009a01ccbdb1a8500c613885da804f009c4608000804f015c1b38039004e0004138803105ee006c937924b002a01bc76e9283167a387c1ff91b7249e06f4926838507ba08bc3b2938f012a204a018c0570072009c000827105fe49bc00a806f006206f492680770486083c1748651078e42246954077a49649bc1b3800104e208f40bd88b5102625c429c834516f901be9258b6b00ce36640f082851ae5015e0218027000209c4164807f0036492c19c833723f648444c392d114e900e601c8027000209c402b82f700360404138806f0029015e00082710202015a037c94b03c5015e01c836906ce009c00093472496005403b80570d0647f44a2824c80af090c13882ff056201bc1208867073215a40a3810d00ae1b9203bd347000209c417f8367047a05ec45a8adb015625141404015a49628bc3ce8279002900e6013800104e2091c12480390606006c4ff924b03ee2fac1374039804e000413883030036010c0008271059227fc9429347249608fc0b7833724221b1c4c38a75153a2dd445d4027800209c40808027000200e403b82f71d1e49e203bc27100561d2417f82b700620ebc0ec821d05d100e601380a1000209c416486070086091c112822d037e021c03f801b224e1d241e781bd14de0f2c01c8339066e47ec9088307078a261a037ca5b0176297a015c06f046608d409c402780ee009c01582f7047100ae01380770002230445f80a1000209c417f82af145e0f641d781bd14de456c1e58225047a00e43348971008a00aa013c077117e028400082710492091c112807f00360bec15781cf039a009c0448e7d01aa4b3479d408984e2009c0de8a6f079600e42da88068073380c6e6871b1bf5009e01c835f004d01fe6c8800080ef000413881bf00ee040417b8e8f075e009c1b4827100fe002420b802280ff3a3c05082711bc6469c9ba84cf04d2219c0ff887a80ef00041388101037e0284000827105fe0abc3a48031075e456c027c23d233100c60048d42805714ac40040159a2e07846b9400d8056225432c84c924e1001e12b81f7045606343f5400181260004124836706d20be4003800d006a3b3c0288210801b024c0008249000e3d6445182f906ce003400a803322ea228402881411a92009626288c8802b0004124800d01ea001c04983531eb20da41b38243031236c40a080151aae08c469e854b1ca6030426c819924e608142e1401583b6024a006c0930002001c1d4924f04923d64451805f05f20b24832800d002a1684012813f2312352429583ff07d10096049800104920da412180071146419416482f900be0ea4927800d002a355c1188e530216168409583672312232429583e919ce10fc1ff842d0746248c8cb85ab032e360a00ac02d0cd225c403a8e6b1d0e067c669852b0706266c571876108ae1b5437081dc801b228c832805f038602840f2866912e21c64735819f0de214ac48c8ed31595001e049800104920be4179800700ee0032003c24905f20bcc1b48367002a001c0188025108a0f6c5b783dd031e118c9a3811b048100c61218189007a21347c6811b1191001e1248007008a451c5918031245a232414486b2806306f4927924d07061d943de924b24de0f2c1ee8d2b268e14dc75f83c30ab2248c009852b153a261a003c0dd000e19a470081ab01bd00561ec824905f20bcc006c0dd2331001e06e866912e239ac295899b1232019468b81511a1d00060498007001a013c1b483a9002a0d6400082911d9e01443bd4001802a024c02780250126001c006804f047a0d9c1d4801506b23d64451800122ea2284028877907ba0cea000c0931a761f441d48f590dca0004041813f24e60ffc6c5834f1cd500560498007009e08f41b38f5911460da400a8353270e086c0a4820d2406405c26c84e10332170c0188ecf0d4a01440a08673088d00c604988a3041a480c3e88db121f6035a00ac093000e0034027823d1eb2005410d9081012634ec3e883a900be083c00085b7051a00c4041807900fe22140478cc1038a24345c18b9726ae2e52018c02d03da493c03c83510152380c6bd8ddb1aba36ec6b8836d1822031c01881bb02a6071c0e287610da61ccc04481cb11960c3449f4001812634ec3e883a9005a3d64451807900be083c14d81910a06059c2828001010601fc0478e6b198207145ca852b172d01fe03e8a1b01d61c5c4e7400180f20d44049805f13c602a47018e011af638146ae8dbb01ce3e5c3e08ee90b0a00c432980ad034202fc2ca8000802b001c027823d06ce0da4107822322ea228401f804d009601441ee83cb1cca024c69d87d107520dc47ac88a300be2c94087828d00f6005497c83190d42475200ac14d08d601fc00a80a324a601e42a89189069e18042cf8d8a814737746e782011c0d005600a87b480ff37846ea82011c3101ee0548e031b9a35ec6ed8d71065637ea027c435000d003602785430869001e049800705160a444b1800d088a01fc937938f0f3a06146cc85990146493403d823d05f2036c63288c90d3e00ec5dd40db80f21e740dd820f06aa036c07880e281b7149c0e48dc480f70a4403f818524960384107824703ee07e4117807b0036))) (q (q (ReplayFast.packedGroup 6 0x5a446c814a8033013c460804f0016005c01985b7003205dc05888d918da008c302903909760b0a019c033002e037404a404f802e0164035804f0016016c02a806280b7002c019801700b201b4035804f02523d6402d8063897a09fc83f405b8d7a0b04237869501d5013e00b8059001601ac1ad804f097a049c4f3842d07523452027c0b1009e026c0394059802e347c00580b1211a0ebc00580b1002e016404091e11191016602c8501001602c400b8cc909b2148c04088c880b3005c07e404f91461af48bb84d90a1d01260318048806702c4005401782520002005c1290002013c035800902520004005804f0c5e01ac00d80430b12005c15f8f590436007401980ef020e03b4274404f801604a400d80010086162468f80f52256037c02780a5006e067404780a701fd013e094800122561624021800b0036039402c805b06720cdc415804f130d016e09480010b12347c06f912b0086002c00d8e8b1d1e016c04c806f033900561d483fe801700540748015014a04a40054015825200540008079001201aa03cc129002a000410780430b12002489580f5064234946f98df1066e0ce46e584ed0a7207c475787bb0ab614ac48580651309005600a8092802f005c049402b84e200aa003c079000e024a07dc22502fe024a07cc07902fa024a031c22500c503d60ac807881e304cc03c405384e2014a077c13500f103b608a809281070894041401f803e024a014c271005103ae138840a81cf09c414040e3844a075a06fc8d700f1037618f809281b71efc03c40998132024a06bc2711149035603c827104dd034612f8092818f089420940c3844a2ec2060c4f1012502fe99e8092817708946da8092816f089494a40ad9a26024a053c1430125028e1128710812b08946ef408f84e23422046c2710e75022603c82711aa1021e1128d0c81030894922407fa352024a03dc225113501de16b809280e70894856406f9062024a02bd3230125013e9148078809709c48b24047846201e201fc0f9012500f6145809280770bd4049403983f201e2019c22d00f100b61178078804f03ec0494023844a075200ec1f700f100661478092802b00040218247002a01ac074838f002e08b40fb9125064a2e9a00bcf59048e3674977917722ea08dc00e40158002091c0ac8d1f04ca44ac0218015071e1f7417582ed064a18f493d89e0802b3674112820f1b9637cc00a8de715621c6c1e58dea802b0f646ce400b8002091c03581591b39002616f804280030004138800921ce002c00b836711463d641d48015003245d4450804d00a205040b092731a8e111c01188c8803309c41fa8b6502d6143c0a08d0b24e6355c1ff802323310056000800904e2439c005801706d23d643a4878d004e2f6c6a184b880170004138800921ce005c1b38369001600cc45190651ec6083c11e80151eb245dc8ba803f009601441ee83cb06e200642a48047166204e405b8a6f00f601cc2128023043e0bfa00cc2710e921e3408c400b802e0da41b3800104e2002487380150032228c7ac8027001600b40118e6107fe49cc97c812c805b09c417f88c92342047459940279eb2228c1b4836704e21d243c6854105fe0ac4092826d106a08c4131401984e2355c11189711cd6006400d91cb1af60d1454d4019805a09c400c80ed1b0e35f46ba82b923d1006656a8668802f10d4004401587520022005cf59014e2cf415981252295002600b8367004e00041388009019e006401c803b0002009c00b8009019e3a2c0058014807716a405386ae80730f749534019804e00240678017000209c43a4802b00dd002600b8027000209c41b38689029e00241d78019007200ec02782970079013e92782f700460374926938f084a45849428071078e34aa01ec3f505d241bc287820b1aae466201dc27107ea1a245b2803d0a1e082c4268d57073221ea01cc027000209c400483af002e0d9c34483691f1a3a3c290860909ba32dc15a8193007a05040af808107cd006600483af002e009c000827106ce0da4005806f003203bc8b682ff0562350c01c88c91d7237248cd8f9c80330004013801700120ebc4a6800b81423a3c8ad808d009d002600b8027000209c41b3868906d200641fa80090a0205d40b684cb0a1e011c26d88d1100a015c87490730076045c3ac80d1001649e202bc27102da0052023c5e50036179a00cc27106ce1a2400c806f21d200ec2be894c80330d9c138802b0e9200ec081841d046646da00bc02707ca06fc0008271004e005c02b83df003243a4023812f1e7601dc0698e8922aa16a4762840d048e0924764922880ef005c0008271004e006487481bf00ae0f7c023812f0c563cea023c057075e09c4874851d0e4e0f7c20d838d0592140c31486b500ee2e74141804721ae2d0433f88bd018613841bc83e7091618544a38c61178d011e138805707be18ac03b4019802e06fc000802700ae0f7c13882c900fe16dc00c824b0b52011c33f90d7047e3ae2023cc07008e0b3c363872106720a1a00cc00104e206fc3158001004e005c0df805700fe187413883df025e00f479d801908fe0bea03fc05707be140c3c58077173a0a0c86b8a2921c101de02382cf0672492a02bc27105fa015c8748077074a0a5c8118f3a80ef0bf42818d4311922e74811828321ad015e13880570e82) (ReplayFast.packedGroup 6 0x268c480290ca21b04185836d01422ad42ab8caf1c0638a46e383310cba195c215860d0b7206dc32a8bb3008635a4407876102ae03342c340078ca2001c4b48a31116e02d42ab92631c0638a43e7865d1eed001e014830b000e010c71b842b2312155c701865d0caa305a003d1890aae380c71483310cba19545df40058052000c0b4802c8007000c01783ad005200bc03580a1027a199c00280090aae001c9a18039224a085c6b34009974a46140d1400780520b6c02b8240800b00a400d86cf16920e42001c003075a00ba001c003003600b2001c003000e00bc00280470012057400e4009816a017c01d800900464d5c0134009805200ec03580350136118400b8019003e003c01b81b308ce1a6406d9175223a122c44c8010800b00a40178f5900d618bc367816323c22d2401e90f50009001e014802f000e01ac16c82f1001647840044049828a00a2001c00325d9011e00180aa808b000c04b404380060112020c00307f100fe0018074807b000c3d9403b800619a201cc00304a900de0018970806b000c15d4033800602ca018c00322f500be00180d8805b000c8cc402b80062b6a014c0030491009e001898e804b000c55940238006266a00fc0031571007600189188033000c4354017800621a200ac003122100460018aca801b000c564400b80062aba004c00315c5001e0018996800b00540b8800380160eb4005802100120014001805300150016004800300160174003812301a602c4017800500924c64094800d23a6088a006c02f0a4a07b400681770c260044204805713e900460308f1e801b145c63a8cc901360c8a002c00b0006083c09483a70009001e00583ad0022001c00640118022002c0108003005e0e9c094820f000a010c07487dd071e0bac1f082ed017e3da2008c00b0042000c01783a70252083c00880430b12048c06f824b014a00143ee80bf034900160908de715620012006c00b0042002600180fc800f000c005802102460e9c094820f008600240b285891be637946f3804b06722ac400e8b7d0a72372a002cde51be637d409180f70cb600345be8def099214dc36d8deb083e09dc6f6400380160eb4001800b028a001400380d7000e134400180050162002c09482230bc601ec4644007800602c40028367000e00dc06780a2800f000c00280af00162d5498c836701620ab416483a70252088c003803f010e020c6208b41011622f44ab8b8b03d2305a003c1290006088c057800500162d5498c82ad074e007c88880ad095e2dfa002c0050006002c156874900564c641b3836901620e9c0c884d105620acc03380070436022c04684aa800f002c094822301860c4405b8198800b002c00182ad015e2d541b38005014a01da002c00b074e000c15680bd015e001410d8e3d013a31241d08024800b002c1d38003016203ec1568191015e020c53d8b8b038a334a001c00b075a002c1d38129055a001455a82c90a4a1624021800309be033c04281ad0906178c023801d077e00e4003861f0c4e11dc25a8b41002e437c0bc8875053e0e143b08663117a205c3898dbb1e8214347e540178b26182c07082c9004e00ec00b840515b207d470487570df64dfc01140078016162400183a7000a033c0428039005a04a40d68d910602009c060841906c5000e0058005000e187c00c8031000600dc01490de800700c400c800b055a001c203860b0086162400282c9074e04a4111848301aa178c0238d271c0638140548dbb06ba35746ed832908da3e9421581b700821d6c2cc8dfd0c6a1d843a887db06e6032c32c800300e211d2018c019000a04a406b81be8033002c1568007080e182c02180050592149401e8019043629b40188d271c0a02a480c8dda8063027c52e4019800e002c15684070c1616241d381290446011c00e83bf065211dc5a08593002e08840ca8d28802f349c70292510151001e6c8800b16aa162400282ad05920e9c2928129041e00f400c8301053e408c003804301c23d3c5a088cf117a389c3ab875b0e2a1c0c0f580171c0638140548ddb1bfa00349b582528033002c02182c90a4a070c00886b1035e4a6c0f340058016162400c82ad000a1d246c886270062011c1df81b88063002c0948180800b002c15683a70322010c1a58589003210040948ab509be0b24292820f017a00c429888bd102e48f43ab875b0e2a07ac0f381c301f20012018c00b055a00641d3819100860d2c2c48129156a137c1648525041e09941808007117a205c91e87570eb61c540f58005800a2b64032802392ba0c9c4a1401980160ab401184070c16006402183a702521d2455a81bd0322038c0338089006237f40d58d7b015203245048e7708d1008e6c880198086006400586b1055a0e9c0c8801b02522ad41a582c90a4a083c05d88bd247a1d5c3ad871503d600141108489047e03442368f57189603c200cc00b074e04a41568ab500860d2c1648525041e0644358830100fe22f491e87570eb61c540f58005002f1c3c0328110800b38140548e03001a1c0c6bd81ab1c0a02a400b807d000a04c4062815b0172060a00bcd7b01e602a2005c00b009e00640118035002e119c1e980690d3201340288c7e8047002c00c801701620f4c06388c88033013c7ad804f0046006400586cf02520004082814a8047002c00c86cf009e)) (q (ReplayFast.packedGroup 4 0x3488880e717490046002813d000e000401093530005003e0148003000a001c09e8001269200240a2802101421344006911101ce2832006c029027a001c0008145001e00260148009027a001c00081452311002601480050026000c003813d00024d240108145001228941e48984801300a40038003000a04f40009349004214941b482c9034e01940f587190de23b4c0048c6522220eb40aa4009805204f40038001028a3002003c00d000e000c172807c800f000c0038009005d001e01480050026001c001802f00d60b341728011144a4d0c4c240118052001c02491e102262752006c06b005d001e0038003008a00bc172806a800f001409e9349000500160148005000e04f40008145007d001e0028003005e001c00e800985ce01aa003c029005e000c0a2806b23c20b3400a4005805a00a4002813d00060514000802f0226478403582cd0049001609e8003000a001c0008525007613440158cbf071a04ec020800c800f000c017803300d50016014813d0006051400091e1005e00c403540038052000c048836900020084002802902d20e9c2928091000e0022005d11107850026014809102d200245aa800b001f0e040148a65143d00265aa80090017319443083a123a900265128c3d08ba307a003c007001201f4230845f12ad) (q (ReplayFast.packedGroup 1 0x4f40038001004205140058029000e000c002813d0002051426880090142039c4fa400980520024008800f000a04f40038001028a008400180a109a2) (ReplayFast.packedGroup 0 0x580290012001c002813d000205140019349002225b2005c0290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29324 : (runProg 6 (evenMask 217) (s29324,get4 s29324 0) p29324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R (R Z5037 u76 76) u106 106),Z1063,Z1063⟩,⟨Z2109,(R Z5837 u103 103),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4418,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,(R Z5177 u106 106),Z1301,Z1301⟩,⟨Z2342,Z6155,Z2342,Z2342⟩,(R Z3227 u94 94)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4756 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5489 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3455⟩,⟨⟨(R u15 Z739 15),(R (R Z4917 u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5625 u103 103) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R (R Z7047 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4070 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1118 88),(R (R Z5054 u76 76) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2145,(R Z5853 u112 112),Z2145,Z2145⟩,⟨Z3108,(R (R Z7288 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u102 Z291 102),(R Z4526 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1349,(R Z5333 u106 106),Z1349,Z1349⟩,⟨(R Z2369 u38 38),(R (R Z6204 u18 18) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u44 Z569 44),(R (R Z4809 u72 72) u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1501,(R Z5518 u120 120),Z1501,Z1501⟩,⟨(R u113 Z2636 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3525⟩,⟨⟨(R u15 Z760 15),(R (R Z4958 u76 76) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5657,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2932 49),(R Z7125 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4111 u76 76) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),Z5109,(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2230,Z5890,Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z7635 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4666 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,(R Z5369 u112 112),Z1389,Z1389⟩,⟨(R Z2478 u40 40),Z6256,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z648 79),(R Z4838 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,Z5541,Z1517,Z1517⟩,⟨(R u113 Z2732 113),Z6819,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4977 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1906 102),(R Z5704 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2981,(R (R Z7180 u18 18) u82 82),Z2981,Z2981⟩,Z3816⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4258,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1273,Z5137,Z1273,Z1273⟩,⟨(R u44 Z2261 44),Z6072,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3198,(R Z7701 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z459,(R (R Z4735 u72 72) u76 76),Z459,Z459⟩,⟨Z1406,(R (R Z5412 u112 112) u120 120),Z1406,Z1406⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨Z706,(R Z4892 u72 72),Z706,Z706⟩,⟨Z1629,Z5580,Z1629,Z1629⟩,⟨(R u102 Z2787 102),(R (R Z6908 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3632⟩,⟨⟨(R u20 Z980 20),(R Z5000 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1967 102),(R Z5748 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3013,(R (R Z7224 u18 18) u82 82),Z3013,Z3013⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4006 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1072,(R (R Z5041 u76 76) u106 106),Z1072,Z1072⟩,⟨(R Z2131 u106 106),(R Z5841 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R (R Z7251 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z249,Z4450,Z249,Z249⟩,⟨Z1311,(R Z5184 u120 120),Z1311,Z1311⟩,⟨Z2347,(R (R Z6172 u18 18) u82 82),Z2347,Z2347⟩,(R u63 Z3234 63)⟩,⟨⟨Z512,(R (R Z4764 u72 72) u112 112),Z512,Z512⟩,⟨Z1455,(R Z5493 u106 106),Z1455,Z1455⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3462⟩,⟨⟨(R u79 Z744 79),(R Z4938 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5633 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2881 u24 24),(R (R Z7052 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4090 u76 76) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z5076,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2149 44),(R Z5858 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3118 u108 108),(R (R Z7292 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z300,(R (R Z4622 u103 103) u106 106),Z300,Z300⟩,⟨Z1362,Z5339,Z1362,Z1362⟩,⟨(R u102 Z2383 102),(R (R Z6220 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u44 Z584 44),(R (R Z4818 u72 72) u103 103),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1505,(R Z5525 u106 106),Z1505,Z1505⟩,⟨(R u20 Z2660 20),(R (R Z6754 u18 18) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3538⟩,⟨⟨(R u15 Z764 15),(R (R Z4963 u76 76) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5662,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2947 113),Z7135,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),Z5113,(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2238 u108 108),(R (R Z5964 u18 18) u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z7646,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4686,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5393 u103 103) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2518 49),Z6292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z4855 u72 72) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1522,(R Z5564 u103 103),Z1522,Z1522⟩,⟨(R u113 Z2743 113),(R Z6837 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3593⟩,⟨⟨(R u20 Z924 20),(R (R Z4983 u76 76) u103 103),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5728 u103 103) u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2988,(R (R Z7187 u18 18) u82 82),Z2988,Z2988⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4305,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1283,(R Z5144 u112 112),Z1283,Z1283⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z6104 u18 18) u82 82),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3202,(R Z7729 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z472,(R (R Z4739 u72 72) u76 76),Z472,Z472⟩,⟨Z1410,Z5418,Z1410,Z1410⟩,⟨(R u113 Z2538 113),Z6555,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3392⟩,⟨⟨Z715,(R (R Z4899 u72 72) u112 112),Z715,Z715⟩,⟨(R u88 Z1650 88),(R Z5584 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2797,(R (R Z6915 u18 18) u82 82),Z2797,Z2797⟩,Z3639⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5006 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1989,Z5752,Z1989,Z1989⟩,⟨(R Z3017 u106 106),(R (R Z7229 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4034 u72 72) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1084,(R Z5045 u76 76),Z1084,Z1084⟩,⟨(R u44 Z2137 44),(R Z5845 u106 106),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3085 44),(R (R Z7256 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z269 u38 38),Z4466,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1330,(R Z5189 u112 112),Z1330,Z1330⟩,⟨Z2352,(R (R Z6187 u18 18) u82 82),Z2352,Z2352⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z519 15),(R Z4786 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5504 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2621 113),Z6719,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3467⟩,⟨⟨(R u79 Z749 79),(R (R Z4945 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R Z5637 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7096 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4096 u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),(R Z5084 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2153,(R (R Z5863 u112 112) u120 120),Z2153,Z2153⟩,⟨(R Z3122 u108 108),(R Z7349 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4642 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,Z5350,Z1370,Z1370⟩,⟨Z2401,(R (R Z6227 u18 18) u82 82),Z2401,Z2401⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z619 15),(R Z4824 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,(R Z5529 u120 120),Z1509,Z1509⟩,⟨(R u100 Z2687 100),(R (R Z6761 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3543⟩,⟨⟨(R u15 Z768 15),(R Z4967 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5688 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7169,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1256,(R Z5123 u112 112),Z1256,Z1256⟩,⟨(R u44 Z2245 44),Z5999,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3177,Z7666,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4710 u112 112) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R (R Z5399 u106 106) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z688,(R (R Z4881 u72 72) u103 103),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5568 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R (R Z6884 u18 18) u82 82),Z2753,Z2753⟩,Z3613⟩,⟨⟨Z962,(R (R Z4988 u76 76) u120 120),Z962,Z962⟩,⟨(R u102 Z1959 102),(R (R Z5734 u106 106) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2992,(R (R Z7194 u18 18) u82 82),Z2992,Z2992⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4354 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R (R Z5165 u103 103) u106 106),Z1288,Z1288⟩,⟨Z2313,Z6123,Z2313,Z2313⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨Z482,(R (R Z4745 u72 72) u76 76),Z482,Z482⟩,⟨(R u20 Z1414 20),Z5429,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3397⟩,⟨⟨(R Z721 u94 94),(R Z4905 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6997,Z2806,Z2806⟩,Z3645⟩,⟨⟨Z1045,(R Z5011 u76 76),Z1045,Z1045⟩,⟨(R Z2002 u40 40),(R (R Z5821 u103 103) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3036 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5050 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2141,(R (R Z5849 u106 106) u112 112),Z2141,Z2141⟩,⟨Z3093,(R (R Z7269 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z281,(R Z4502 u120 120),Z281,Z281⟩,⟨(R Z1338 u82 82),Z5327,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2360,(R (R Z6196 u18 18) u82 82),Z2360,Z2360⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z555 79),(R Z4797 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5513 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),(R Z6737 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3514⟩,⟨⟨(R u79 Z753 79),(R (R Z4949 u76 76) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),(R Z5649 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2921 49),Z7112,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4106 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z5103,Z1167,Z1167⟩,⟨Z2189,(R (R Z5869 u112 112) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7577,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,(R Z4654 u106 106),Z354,Z354⟩,⟨Z1381,Z5361,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6236,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z4831 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5536,Z1513,Z1513⟩,⟨(R u49 Z2707 49),Z6776,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5694 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,(R (R Z7176 u18 18) u82 82),Z2966,Z2966⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4170,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,Z5132,Z1264,Z1264⟩,⟨(R u44 Z2252 44),(R (R Z6035 u18 18) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3194,Z7687,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R Z4722 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1402 20),(R Z5404 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2530 113),(R Z6520 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3323⟩,⟨⟨Z694,(R (R (R Z4886 u72 72) u106 106) u120 120),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5573 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2774 u38 38),(R (R Z6904 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩,⟨⟨(R Z966 u84 84),(R (R Z4995 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5739 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3004,(R (R Z7215 u18 18) u82 82),Z3004,Z3004⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4391 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1294,(R Z5173 u106 106),Z1294,Z1294⟩,⟨Z2327,Z6132,Z2327,Z2327⟩,Z3220⟩,⟨⟨Z491,(R (R Z4749 u72 72) u76 76),Z491,Z491⟩,⟨Z1433,(R Z5460 u112 112),Z1433,Z1433⟩,⟨(R u113 Z2568 113),Z6600,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3432⟩,⟨⟨(R u15 Z730 15),(R Z4910 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5604 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z7041 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩,⟨⟨Z1052,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1052,Z1052⟩,⟨Z2104,(R (R Z5828 u103 103) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3994 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1064,Z1064⟩,⟨Z2121,(R Z5838 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4419,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z5179 u112 112),Z1304,Z1304⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,(R Z3228 u94 94)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4757 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5490 u106 106) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2593 u82 82),Z6628,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R (R Z4918 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5628 u103 103) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7049 u18 18) u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4074 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5055 u76 76) u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2146,(R Z5854 u120 120),Z2146,Z2146⟩,⟨Z3110,(R (R Z7289 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u102 Z292 102),(R Z4538 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1350,Z5335,Z1350,Z1350⟩,⟨(R Z2370 u38 38),(R (R Z6211 u18 18) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u44 Z578 44),(R Z4811 u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1502,Z5519,Z1502,Z1502⟩,⟨Z2645,(R (R Z6751 u18 18) u82 82),Z2645,Z2645⟩,Z3527⟩,⟨⟨(R u15 Z761 15),(R (R Z4959 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5659 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2940 113),(R Z7127 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4114 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),Z5110,(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨Z2231,Z5959,Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R Z7637 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4668 u106 106),Z406,Z406⟩,⟨Z1390,Z5371,Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z4842 u72 72) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,(R (R Z5559 u103 103) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2733 113),Z6827,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3579⟩,⟨⟨Z917,(R Z4978 u76 76),Z917,Z917⟩,⟨(R Z1923 u103 103),(R Z5706 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2983,(R (R Z7184 u18 18) u82 82),Z2983,Z2983⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4266,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1274,(R Z5141 u106 106),Z1274,Z1274⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6080,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3199,(R Z7719 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z460,(R (R Z4736 u72 72) u76 76),Z460,Z460⟩,⟨Z1407,(R Z5413 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2535 113),Z6540,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩,⟨⟨Z708,(R (R Z4894 u72 72) u112 112),Z708,Z708⟩,⟨(R Z1630 u24 24),(R (R Z5581 u112 112) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2788,(R (R Z6911 u18 18) u82 82),Z2788,Z2788⟩,Z3633⟩,⟨⟨(R u20 Z990 20),(R Z5001 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1968 102),(R Z5749 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3014 u106 106),(R (R Z7226 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4018 u72 72) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1074,(R Z5042 u76 76),Z1074,Z1074⟩,⟨(R Z2133 u106 106),(R Z5842 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,(R (R Z7253 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z250,(R Z4454 u112 112),Z250,Z250⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨Z2348,(R (R Z6176 u18 18) u82 82),Z2348,Z2348⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z513 15),(R Z4766 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,(R Z5495 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6700,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3463⟩,⟨⟨(R u79 Z746 79),(R Z4939 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5634 u106 106) u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7055,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4093 u76 76) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z5077,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2150 44),(R Z5859 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3119,Z7294,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z305 15),(R Z4630 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,Z5341,Z1364,Z1364⟩,⟨Z2384,(R (R Z6223 u18 18) u82 82),Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨(R u44 Z585 44),(R (R Z4819 u72 72) u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1506,Z5526,Z1506,Z1506⟩,⟨(R u20 Z2665 20),(R (R Z6756 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3539⟩,⟨⟨(R u15 Z765 15),(R Z4964 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1860 100),(R (R Z5683 u103 103) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2952 113),Z7136,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4134,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z5968,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z7648,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4690,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,(R Z5395 u103 103),Z1395,Z1395⟩,⟨(R u49 Z2522 49),(R Z6408 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z660 79),(R Z4857 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5565 u103 103),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),(R Z6838 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3595⟩,⟨⟨Z943,(R (R Z4984 u76 76) u106 106),Z943,Z943⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5730 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2989,(R (R Z7190 u18 18) u82 82),Z2989,Z2989⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4307,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1285,(R Z5145 u120 120),Z1285,Z1285⟩,⟨Z2295,Z6107,Z2295,Z2295⟩,⟨Z3203,Z7733,Z3203,Z3203⟩⟩,⟨⟨Z475,(R (R Z4740 u72 72) u76 76),Z475,Z475⟩,⟨(R u20 Z1411 20),(R Z5423 u103 103),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2540 113),Z6559,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3393⟩,⟨⟨(R Z718 u94 94),(R (R Z4900 u72 72) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5585 u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u102 Z2798 102),(R (R Z6916 u18 18) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3641⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R Z5008 u76 76) u112 112),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1990,(R (R Z5817 u103 103) u106 106),Z1990,Z1990⟩,⟨Z3018,(R (R Z7230 u18 18) u82 82),Z3018,Z3018⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4038 u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1085,(R Z5046 u76 76),Z1085,Z1085⟩,⟨(R u44 Z2138 44),(R Z5846 u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3087 44),(R (R Z7257 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z271 u38 38),Z4470,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5191 u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2354,(R (R Z6188 u18 18) u82 82),Z2354,Z2354⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z531 15),(R Z4788 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5505 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2622 113),(R Z6720 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3498⟩,⟨⟨(R u79 Z750 79),(R Z4946 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R Z5639 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2912,Z7104,Z2912,Z2912⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4098 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),Z5087,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2154,(R Z5864 u112 112),Z2154,Z2154⟩,⟨(R Z3123 u108 108),Z7426,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4646 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,Z5351,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6228 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z621 15),(R Z4825 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5530,Z1510,Z1510⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6762 u18 18) u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3553⟩,⟨⟨(R u79 Z787 79),(R Z4968 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R (R Z5689 u106 106) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2958 113),Z7172,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨(R u44 Z2246 44),Z6008,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3182,Z7674,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4714 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),(R (R Z5400 u106 106) u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2527 113),(R Z6496 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨Z689,(R (R Z4883 u72 72) u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5569 u106 106) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2757,Z6891,Z2757,Z2757⟩,Z3614⟩,⟨⟨Z963,(R Z4989 u76 76),Z963,Z963⟩,⟨(R u102 Z1960 102),(R (R Z5735 u106 106) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2995,(R (R Z7198 u18 18) u82 82),Z2995,Z2995⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4370,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R (R Z5168 u103 103) u112 112),Z1289,Z1289⟩,⟨Z2318,Z6124,Z2318,Z2318⟩,⟨Z3214,Z7768,Z3214,Z3214⟩⟩,⟨⟨Z483,(R (R Z4746 u72 72) u76 76),Z483,Z483⟩,⟨Z1421,Z5430,Z1421,Z1421⟩,⟨(R u49 Z2546 49),Z6572,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨(R Z722 u94 94),(R Z4907 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5594 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z7037 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3647⟩,⟨⟨Z1046,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1046,Z1046⟩,⟨Z2083,(R (R Z5822 u103 103) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4058 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1105 88),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2142,(R (R Z5850 u106 106) u120 120),Z2142,Z2142⟩,⟨Z3099,(R (R Z7279 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u102 Z282 102),Z4506,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5328,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2361,(R (R Z6199 u18 18) u82 82),Z2361,Z2361⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z556 79),(R Z4798 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R Z5514 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),Z6744,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3517⟩,⟨⟨(R u79 Z757 79),(R Z4950 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1801 100),(R Z5650 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2926 49),Z7116,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4108 u76 76) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z5104,Z1181,Z1181⟩,⟨(R u44 Z2191 44),(R (R Z5870 u112 112) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3140 63),(R Z7584 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4658 u106 106) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,(R Z5366 u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6243,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z4834 u72 72) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5538 u112 112),Z1514,Z1514⟩,⟨(R u49 Z2719 49),Z6790,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4974 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5698 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2972,(R (R (R Z7177 u18 18) u82 82) u94 94),Z2972,Z2972⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4174 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R Z5134 u112 112),Z1265,Z1265⟩,⟨(R u44 Z2254 44),(R (R Z6036 u18 18) u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3195,(R Z7691 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R Z4726 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),Z5406,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2531 113),(R Z6528 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨Z695,(R (R Z4887 u72 72) u106 106),Z695,Z695⟩,⟨Z1606,(R Z5574 u120 120),Z1606,Z1606⟩,⟨Z2775,(R (R Z6905 u18 18) u82 82),Z2775,Z2775⟩,Z3618⟩,⟨⟨(R Z967 u84 84),(R Z4996 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5743 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3006,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3006,Z3006⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4406 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,(R (R Z5174 u106 106) u112 112),Z1295,Z1295⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,Z3224⟩,⟨⟨Z502,(R (R Z4750 u72 72) u76 76),Z502,Z502⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5481 u103 103) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2569 113),Z6608,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3434⟩,⟨⟨(R u15 Z732 15),(R (R Z4914 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5605 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2824 63),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩,⟨⟨Z1053,(R (R Z5034 u76 76) u103 103),Z1053,Z1053⟩,⟨Z2105,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2105,Z2105⟩,⟨(R u127 Z3050 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1070,Z1070⟩,⟨Z2125,(R (R Z5839 u106 106) u112 112),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z244,Z4422,Z244,Z244⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨Z2344,Z6159,Z2344,Z2344⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z510 u106 106),(R (R Z4761 u72 72) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,(R (R Z5491 u106 106) u120 120),Z1447,Z1447⟩,⟨Z2594,Z6659,Z2594,Z2594⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R Z4919 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R Z5630 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2870,(R (R Z7050 u18 18) u82 82),Z2870,Z2870⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4077 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5056 u76 76),Z1129,Z1129⟩,⟨(R u44 Z2147 44),Z5856,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3112,(R (R Z7290 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u102 Z293 102),(R Z4542 u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1351,(R Z5336 u112 112),Z1351,Z1351⟩,⟨(R Z2373 u38 38),(R (R Z6212 u18 18) u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u44 Z580 44),(R Z4813 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1503,Z5520,Z1503,Z1503⟩,⟨Z2647,(R (R Z6752 u18 18) u82 82),Z2647,Z2647⟩,Z3528⟩,⟨⟨(R u15 Z762 15),(R Z4960 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),(R Z5660 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4116 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R Z5111 u112 112),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨(R Z2236 u108 108),Z5960,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7639 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4678 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z5372,Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z657 79),(R Z4848 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,(R Z5561 u103 103),Z1519,Z1519⟩,⟨(R u113 Z2738 113),(R Z6829 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩,⟨⟨(R u20 Z922 20),(R Z4979 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5707,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2984,(R (R Z7185 u18 18) u82 82),Z2984,Z2984⟩,Z3826⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4282 u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1280,Z5142,Z1280,Z1280⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6088,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3200,(R Z7722 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z470,(R (R Z4737 u72 72) u76 76),Z470,Z470⟩,⟨(R u20 Z1408 20),(R Z5414 u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2536 113),Z6547,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3375⟩,⟨⟨Z710,(R Z4897 u72 72),Z710,Z710⟩,⟨(R Z1631 u24 24),(R Z5582 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 Z2789 102),(R (R Z6913 u18 18) u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3635⟩,⟨⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R Z5004 u76 76) u103 103),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u102 Z1969 102),(R Z5750 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3015 u106 106),(R (R (R Z7227 u18 18) u82 82) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4022 u72 72) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,(R (R Z5043 u76 76) u112 112),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R (R Z5843 u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u44 Z3074 44),(R (R Z7254 u18 18) u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z259,(R Z4458 u120 120),Z259,Z259⟩,⟨Z1318,(R (R Z5187 u112 112) u120 120),Z1318,Z1318⟩,⟨Z2349,(R (R Z6184 u18 18) u82 82),Z2349,Z2349⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z517 15),(R Z4767 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,Z5497,Z1471,Z1471⟩,⟨(R u49 Z2607 49),Z6713,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3464⟩,⟨⟨(R u79 Z747 79),(R Z4941 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R (R Z5635 u106 106) u120 120),Z1765,Z1765⟩,⟨(R (R Z2883 u24 24) u40 40),Z7065,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u76 76) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),(R Z5081 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2151 44),(R Z5860 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3120 u108 108),Z7303,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4634 u103 103) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,(R Z5345 u106 106),Z1366,Z1366⟩,⟨(R u102 Z2394 102),(R (R Z6224 u18 18) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z586,(R Z4820 u72 72),Z586,Z586⟩,⟨Z1507,Z5527,Z1507,Z1507⟩,⟨(R Z2668 u36 36),(R (R Z6758 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3540⟩,⟨⟨(R u15 Z766 15),(R Z4965 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5686 u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2953 113),Z7159,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,Z5116,Z1236,Z1236⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7650,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4694 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1396 20),(R Z5397 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2524 49),Z6411,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z669,(R Z4858 u72 72),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),Z6846,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3596⟩,⟨⟨Z960,(R Z4985 u76 76),Z960,Z960⟩,⟨(R u102 Z1955 102),(R Z5732 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2990,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2990,Z2990⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4310,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,Z5146,Z1286,Z1286⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨Z3208,Z7755,Z3208,Z3208⟩⟩,⟨⟨Z478,(R (R (R Z4743 u72 72) u76 76) u103 103),Z478,Z478⟩,⟨(R u20 Z1412 20),(R Z5424 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2542 49),Z6563,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3394⟩,⟨⟨Z719,(R (R Z4901 u72 72) u120 120),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2799 102),(R Z6971 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3642⟩,⟨⟨Z1023,(R (R Z5009 u76 76) u120 120),Z1023,Z1023⟩,⟨(R Z1998 u40 40),(R (R (R Z5819 u103 103) u106 106) u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3024 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1086,(R (R Z5047 u76 76) u112 112),Z1086,Z1086⟩,⟨(R u44 Z2139 44),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3088 44),(R (R Z7261 u18 18) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4482 u103 103),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5192,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2355,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2355,Z2355⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u72 72) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5506 u120 120),Z1493,Z1493⟩,⟨(R u113 Z2623 113),Z6727,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),(R Z4947 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z5647 u112 112) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2914 49),(R Z7107 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),(R Z5095 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2155,(R Z5865 u112 112),Z2155,Z2155⟩,⟨Z3124,Z7430,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R Z4650 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z5352,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6231 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3264⟩,⟨⟨(R u15 Z622 15),(R Z4827 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,Z5531,Z1511,Z1511⟩,⟨Z2700,(R (R Z6763 u18 18) u82 82),Z2700,Z2700⟩,Z3559⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4971 u76 76) u103 103),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1886,(R (R Z5690 u106 106) u120 120),Z1886,Z1886⟩,⟨Z2961,(R (R Z7173 u18 18) u82 82),Z2961,Z2961⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4162 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R Z5130 u103 103),Z1260,Z1260⟩,⟨(R u44 Z2248 44),Z6019,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3183,Z7677,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R Z4716 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R Z5401 u106 106),Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z6504 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨Z690,(R (R Z4884 u72 72) u106 106),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5570 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2766,(R (R Z6901 u18 18) u82 82),Z2766,Z2766⟩,Z3615⟩,⟨⟨(R Z964 u84 84),(R Z4990 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5736 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2998,(R (R Z7199 u18 18) u82 82),Z2998,Z2998⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4374,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1291,(R Z5171 u103 103),Z1291,Z1291⟩,⟨Z2319,(R Z6128 u94 94),Z2319,Z2319⟩,⟨Z3215,Z7839,Z3215,Z3215⟩⟩,⟨⟨Z484,(R (R (R Z4747 u72 72) u76 76) u112 112),Z484,Z484⟩,⟨Z1424,(R Z5439 u112 112),Z1424,Z1424⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3418⟩,⟨⟨(R Z723 u94 94),(R Z4908 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2811 63),(R (R Z7038 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3651⟩,⟨⟨Z1048,(R (R Z5030 u76 76) u103 103),Z1048,Z1048⟩,⟨Z2084,(R (R Z5824 u103 103) u112 112),Z2084,Z2084⟩,⟨Z3042,(R (R Z7237 u18 18) u82 82),Z3042,Z3042⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1106 88),(R (R Z5052 u76 76) u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2143,(R (R Z5851 u106 106) u120 120),Z2143,Z2143⟩,⟨Z3101,(R (R Z7282 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u102 Z283 102),Z4510,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5329,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2364,(R (R Z6200 u18 18) u82 82),Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z557 79),(R Z4799 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),Z5515,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2634 113),Z6746,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩,⟨⟨Z758,(R Z4951 u76 76),Z758,Z758⟩,⟨(R Z1817 u103 103),Z5652,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2927 49),Z7117,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3746⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4109 u76 76) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1210 88),(R Z5107 u103 103),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 Z2197 44),(R Z5871 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R Z7587 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4660 u106 106) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,Z5367,Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z646 79),(R Z4836 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R Z5539 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2727 113),(R Z6807 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4975 u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5702 u112 112) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2977,(R (R Z7178 u18 18) u82 82),Z2977,Z2977⟩,Z3813⟩⟩,⟨⟨⟨Z139,(R Z4178 u120 120),Z139,Z139⟩,⟨Z1267,(R Z5135 u120 120),Z1267,Z1267⟩,⟨(R u44 Z2255 44),Z6040,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3196,(R Z7693 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),Z4730,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R Z5408 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z6532 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3325⟩,⟨⟨Z702,(R (R Z4888 u72 72) u106 106),Z702,Z702⟩,⟨(R Z1627 u24 24),(R Z5577 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2776 u38 38),(R (R (R Z6906 u18 18) u82 82) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩,⟨⟨(R u20 Z978 20),(R (R Z4998 u76 76) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5744 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3009,(R (R Z7217 u18 18) u82 82),Z3009,Z3009⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4410 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R (R Z5175 u106 106) u120 120),Z1298,Z1298⟩,⟨Z2338,Z6147,Z2338,Z2338⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z506 u76 76),(R Z4754 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z5484 u103 103) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2572 113),Z6615,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3436⟩,⟨⟨(R u15 Z734 15),(R Z4915 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R (R Z7043 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩,⟨⟨Z1057,(R (R Z5035 u76 76) u103 103),Z1057,Z1057⟩,⟨Z2107,(R (R Z5833 u103 103) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1071,(R (R Z5040 u76 76) u106 106),Z1071,Z1071⟩,⟨(R Z2130 u106 106),(R (R Z5840 u106 106) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7249 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z247,(R Z4438 u103 103),Z247,Z247⟩,⟨(R Z1310 u18 18),(R Z5183 u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2345,Z6168,Z2345,Z2345⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4763 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,(R Z5492 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R Z4920 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5632 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2880 u40 40),(R (R Z7051 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4078 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1151 u24 24),Z5074,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2148 44),(R (R Z5857 u112 112) u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3115,(R (R Z7291 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z294 u72 72),Z4550,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,Z5338,Z1357,Z1357⟩,⟨(R u102 Z2382 102),(R (R Z6219 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u44 Z581 44),(R Z4814 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1504,Z5521,Z1504,Z1504⟩,⟨(R u20 Z2654 20),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),(R (R Z4962 u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5661,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4118 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5112 u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2237 u108 108),(R (R Z5963 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7642 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4680 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5390 u103 103) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z6280,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z4852 u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R (R Z5562 u103 103) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2739 113),(R Z6835 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩,⟨⟨(R u20 Z923 20),(R Z4980 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5725 u103 103) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2986,(R (R Z7186 u18 18) u82 82),Z2986,Z2986⟩,Z3827⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4298 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1282,Z5143,Z1282,Z1282⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6103 u18 18) u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3201,(R Z7727 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z471,(R (R Z4738 u72 72) u76 76),Z471,Z471⟩,⟨(R u20 Z1409 20),Z5417,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3380⟩,⟨⟨Z712,(R (R (R Z4898 u72 72) u112 112) u120 120),Z712,Z712⟩,⟨(R u88 Z1649 88),(R Z5583 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u102 Z2796 102),(R (R Z6914 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3637⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5005 u76 76) u106 106),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u102 Z1975 102),(R Z5751 u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3016 u106 106),(R (R Z7228 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z5044 u76 76) u120 120),Z1076,Z1076⟩,⟨Z2135,(R (R Z5844 u106 106) u120 120),Z2135,Z2135⟩,⟨(R u44 Z3079 44),(R (R Z7255 u18 18) u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z261,Z4462,Z261,Z261⟩,⟨Z1324,(R Z5188 u112 112),Z1324,Z1324⟩,⟨Z2351,(R (R Z6185 u18 18) u82 82),Z2351,Z2351⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z518 15),(R Z4785 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5503 u112 112) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R (R Z4944 u76 76) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R Z5636 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7095,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4095 u76 76) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z5083,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2152 44),Z5862,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3121 u108 108),(R Z7332 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4638 u103 103) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,(R Z5348 u112 112),Z1369,Z1369⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6225 u18 18) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨Z618,(R (R Z4822 u72 72) u112 112),Z618,Z618⟩,⟨Z1508,(R Z5528 u112 112),Z1508,Z1508⟩,⟨(R u100 Z2681 100),(R (R Z6760 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3542⟩,⟨⟨(R u15 Z767 15),(R Z4966 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5687 u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2955 113),Z7162,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1241,(R Z5120 u106 106),Z1241,Z1241⟩,⟨(R u44 Z2243 44),Z5991,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3175,Z7651,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4698 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z5398 u106 106),Z1397,Z1397⟩,⟨(R u113 Z2525 113),Z6448,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z671,(R (R (R Z4879 u72 72) u103 103) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,Z6883,Z2750,Z2750⟩,Z3604⟩,⟨⟨Z961,(R (R Z4987 u76 76) u112 112),Z961,Z961⟩,⟨(R u102 Z1956 102),(R Z5733 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2991,(R (R Z7192 u18 18) u82 82),Z2991,Z2991⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4342 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z5147,Z1287,Z1287⟩,⟨Z2312,Z6119,Z2312,Z2312⟩,⟨Z3209,Z7758,Z3209,Z3209⟩⟩,⟨⟨Z481,(R (R (R Z4744 u72 72) u76 76) u106 106),Z481,Z481⟩,⟨Z1413,(R Z5427 u112 112),Z1413,Z1413⟩,⟨(R u49 Z2543 49),Z6568,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩,⟨⟨(R Z720 u94 94),(R Z4903 u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2801 u120 120),Z6981,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3644⟩,⟨⟨Z1025,(R Z5010 u76 76),Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R (R (R Z5820 u103 103) u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R (R Z7234 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,(R (R Z5048 u76 76) u120 120),Z1096,Z1096⟩,⟨(R u44 Z2140 44),(R (R Z5848 u106 106) u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),(R (R Z7268 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4498 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1337 u94 94),Z5316,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2358,(R (R Z6195 u18 18) u82 82),Z2358,Z2358⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4795 u72 72) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),Z5510,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2624 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3512⟩,⟨⟨(R u79 Z752 79),(R (R Z4948 u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),(R Z5648 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2920 49),Z7108,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4102 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1165 88),Z5102,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2156,(R Z5867 u120 120),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z7567 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4652 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1376,(R Z5356 u106 106),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6232 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z631 15),(R (R Z4830 u72 72) u103 103),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1512,(R Z5535 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2706 49),Z6767,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),(R Z5692 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,(R (R Z7175 u18 18) u82 82),Z2965,Z2965⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,(R Z5131 u106 106),Z1262,Z1262⟩,⟨(R u44 Z2249 44),Z6028,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3184,Z7684,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z446 65),(R Z4718 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5402 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R Z6512 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320⟩,⟨⟨Z691,(R (R (R Z4885 u72 72) u106 106) u112 112),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5571 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R (R Z6902 u18 18) u82 82),Z2768,Z2768⟩,Z3616⟩,⟨⟨(R Z965 u84 84),(R Z4991 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5737 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3002,(R (R Z7200 u18 18) u82 82),Z3002,Z3002⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4390 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R Z5172 u106 106),Z1292,Z1292⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,Z3217⟩,⟨⟨Z485,(R (R (R Z4748 u72 72) u76 76) u120 120),Z485,Z485⟩,⟨Z1427,(R Z5457 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2549 49),Z6591,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3420⟩,⟨⟨(R u15 Z728 15),(R Z4909 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z7040 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩,⟨⟨Z1051,(R (R (R Z5032 u76 76) u103 103) u112 112),Z1051,Z1051⟩,⟨Z2099,(R Z5826 u103 103),Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4066 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R Z5053 u76 76) u112 112),Z1112,Z1112⟩,⟨Z2144,(R Z5852 u106 106),Z2144,Z2144⟩,⟨Z3106,(R (R Z7287 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨Z290,(R Z4522 u103 103),Z290,Z290⟩,⟨Z1341,(R Z5332 u103 103),Z1341,Z1341⟩,⟨Z2367,(R (R Z6203 u18 18) u82 82),Z2367,Z2367⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z4806 u72 72) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R Z5517 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R u15 Z759 15),(R Z4952 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5656 u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2930 49),(R Z7118 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4110 u76 76) u120 120),Z88,Z88⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z5108 u106 106),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2229,(R Z5872 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7633 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4662 u106 106) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,Z5368,Z1388,Z1388⟩,⟨(R u44 Z2467 44),(R Z6252 u94 94),(R u44 Z2467 44),(R u44 Z2467 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),(R Z4837 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z5540,Z1516,Z1516⟩,⟨(R u113 Z2731 113),(R Z6818 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4976 u76 76) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5703 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2978,(R (R Z7179 u18 18) u82 82),Z2978,Z2978⟩,Z3814⟩⟩,⟨⟨⟨Z141,Z4182,Z141,Z141⟩,⟨Z1268,Z5136,Z1268,Z1268⟩,⟨(R u44 Z2258 44),Z6063,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3197,(R Z7696 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4733 u72 72) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1405 20),Z5411,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2533 113),Z6535,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3326⟩,⟨⟨Z704,(R (R Z4890 u72 72) u112 112),Z704,Z704⟩,⟨(R Z1628 u24 24),Z5579,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2778 u38 38),(R (R Z6907 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩,⟨⟨(R u20 Z979 20),(R (R Z4999 u76 76) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5747 u112 112) u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z7223 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4417,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,(R Z5176 u106 106),Z1300,Z1300⟩,⟨Z2340,Z6148,Z2340,Z2340⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4755 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5486 u103 103),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2573 113),Z6619,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3452⟩,⟨⟨(R u15 Z735 15),(R Z4916 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5607,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7045 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3680⟩,⟨⟨Z1058,(R (R Z5036 u76 76) u106 106),Z1058,Z1058⟩,⟨Z2108,(R (R Z5834 u103 103) u112 112),Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3974 u72 72) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29324 ok29324)
