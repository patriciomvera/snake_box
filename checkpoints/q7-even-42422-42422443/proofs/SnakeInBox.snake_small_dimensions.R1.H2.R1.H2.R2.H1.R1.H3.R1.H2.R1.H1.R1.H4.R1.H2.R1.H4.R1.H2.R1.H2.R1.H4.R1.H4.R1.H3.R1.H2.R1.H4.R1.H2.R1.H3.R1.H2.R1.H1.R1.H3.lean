import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 108857825738788) (lf 57349)) (node (lf 1237135) (lf 3087368208) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 1116992771199516718) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 666607517815701512) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 8560199070791429079082) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 83565971079192) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16443285653) (lf 9150566947541339553850) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 6124985642184786214924) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1099005860212703288) (lf 1204243)) (node (lf 65424767508519) (lf 9298275989428408090648) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827023) (lf 666607518017028104) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 8560172032700990390284) (lf 1958111) (lf 1958111))) (node (node (lf 720660063086346376) (lf 963877535123947578) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058205) (lf 119852807602220) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642313) (lf 1098971775352168490) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 846758099980615700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3359067) (lf 765703199876530214) (lf 1204359)) (node (lf 319523) (lf 123151745138704) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 1135024762163740718) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 6936741458422261956616) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 10939293740) (lf 846774592655032370) (lf 2885902347)) (node (lf 102816619602099) (lf 963853888912736280) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 9150548940839411433544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 909804095509135372) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 100066497314860) (lf 9003074060844199149628) (lf 15944596496403)) (node (lf 31339772813337) (lf 85769423536156) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 76972189581324) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 123156241842252) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 981884780365135916) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 103360469106748) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 9003074038853966594068) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 7231970444888118886438) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 109956263641104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 981883680853688372) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 1044909887320424456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217674763) (lf 138549404860432) (lf 8707908135768241799218) (lf 42334217674763)) (node (lf 33538661834789) (lf 819738702581776408) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1008926169741606988) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 7453250294686092181516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147957909) (lf 98966985670702) (lf 8560199086184591867974) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 7896107269240841109532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 801722103908155412) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 747678905762365460) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 123156241973344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 117653516156972) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930605) (lf 111057050501194) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 1098971775351734308) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79187223900077411688054791) (lf 3375473) (lf 846770192461004842) (lf 79187223900077411688054791)) (node (lf 102266058326154) (lf 1117015860944044048) (lf 102266058326154) (lf 102266058326154)) (node (lf 1835208) (lf 7896044233139708969014) (lf 1835208) (lf 1835208)) (node (lf 16712130775) (lf 7453376393276635529224) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 963877532842246168) (lf 1062957271447273528) (lf 1140973575)) (node (lf 93091568025198314593337380) (lf 1134990677303197720) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 1008923971792142422) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 909804095509299212) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1008905283517022260) (lf 1099008059235991644) (lf 12282159251)) (node (lf 33539064438813) (lf 9150548916650155622428) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 6376095780) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 8560090972305744085012) (lf 3227925) (lf 3227925))) (node (node (lf 270363) (lf 837753097467133968) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 123152819290156) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 6272523563778688778248) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 129749620293668) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548869) (lf 3539279) (lf 111056849027108) (lf 548869)) (node (lf 6509830173) (lf 5100634128) (lf 6509830173) (lf 6509830173)) (node (lf 15638012041) (lf 102262098051118) (lf 15638012041) (lf 15638012041)) (node (lf 8255332403) (lf 801715503818375176) (lf 8255332403) (lf 8255332403))) (node (node (lf 9740205143287027277828) (lf 3416479) (lf 1098971775352143914) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 900803493190008856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154513055892) (lf 927851479636213832) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905708437736) (lf 6936642381429482881036) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 882808887232200764) (lf 5570207763)) (node (lf 65424633159703) (lf 963856087935975452) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 801715506838388744) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 8560181039900245147660) (lf 8658067569) (lf 8658067569))) (node (node (lf 87971199107208) (lf 1116994973108994106) (lf 87971199107208) (lf 87971199107208)) (node (lf 1135011022429913244) (lf 819754091852234796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13282196222757368004680) (lf 1098976173398679602) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3244381) (lf 801731996895559718) (lf 1335443)) (node (lf 1400995) (lf 900818886352863248) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 136347495825454) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528306044981) (lf 9002776794681489833992) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11476770955) (lf 10939121680) (lf 882803389674061874) (lf 11476770955)) (node (lf 133603213631667) (lf 1116976278525034520) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510272537) (lf 9150593976835685220424) (lf 6510272537) (lf 6510272537)) (node (lf 16846119099) (lf 1098955282677268492) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331474) (lf 5100822572) (lf 9002902928456405270596) (lf 10182836931263069331474)) (node (lf 1405154423445291032) (lf 810733699934355484) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1892547) (lf 76972189745164) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 765693303332306964) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 113260637323342) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512800755778) (lf 963872580610506796) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726059) (lf 945863680263340100) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 846767993437601828) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 9002857875967457067046) (lf 13221568645)) (node (lf 1368201) (lf 117653516156944) (lf 1368201) (lf 1368201)) (node (lf 16040714443) (lf 8265105214304626065460) (lf 16040714443) (lf 16040714443)) (node (lf 16980549861) (lf 7305757404690416893960) (lf 16980549861) (lf 16980549861))) (node (node (lf 42334217707533) (lf 83567380365336) (lf 891816085010481208) (lf 42334217707533)) (node (lf 64324987412517) (lf 837753101091291160) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 1117015860944044108) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 9002776796880513089548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6641530511650192507012) (lf 117658683621422) (lf 9003056051943247773766) (lf 6641530511650192507012)) (node (lf 103916399583387) (lf 9298059818845317169180) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 909808494965243924) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 1135030262339436640) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 136347495530540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824868412175078228012) (lf 115455097012306) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359035) (lf 891810587452260388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 945849385739550762) (lf 13355786375)) (node (lf 1053944578863022218) (lf 702645107706527768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 1135007169977614390) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 9002902895471056437256) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 1116982327987077144) (lf 1062958370958917688) (lf 3154239495)) (node (lf 134702322573461) (lf 963853890657894424) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718491165) (lf 1135024762163953750) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 1062926485121597452) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 1135014320561684532) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 9298140883638609985564) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 129757338239012) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 882786895388934164) (lf 3375389) (lf 3375389))) (node (node (lf 221199) (lf 981868287690473488) (lf 221199) (lf 221199)) (node (lf 7047028807) (lf 138546787516460) (lf 7047028807) (lf 7047028807)) (node (lf 131407344877774) (lf 7453115184498247565320) (lf 131407344877774) (lf 131407344877774)) (node (lf 3162439) (lf 909830483788398628) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 1062964968028782628) (lf 286739)) (node (lf 10805813401) (lf 123151745122320) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385855918146) (lf 981894675969933358) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846332147) (lf 891787497707962376) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268778629) (lf 3539325) (lf 882803388063350834) (lf 10268778629)) (node (lf 63225610018867) (lf 1008889885857513496) (lf 63225610018867) (lf 63225610018867)) (node (lf 5839151175) (lf 109958679593032) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 8560181066288524214332) (lf 10134659219)) (node (lf 100617327796375) (lf 1116978477548273692) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 909801897895477256) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 909804096717406220) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 1008916278633300040) (lf 3959660571) (lf 3959660571)) (node (lf 1548449) (lf 963869282075574316) (lf 1548449) (lf 1548449)) (node (lf 136904835899593) (lf 111057050353720) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 9002893894868871446548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8707664934791293583398) (lf 872488965)) (node (lf 10773348927599370608674) (lf 1008905279020367888) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 51132458688525) (lf 7379535397975390371892) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681396) (lf 801715506637062152) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476885643) (lf 109962102112272) (lf 891810588928819250) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 810731500911099928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967241) (lf 981897974504865868) (lf 8120967241) (lf 8120967241)) (node (lf 68727732019293) (lf 7231871351402665394188) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86321931657363) (lf 123156241842220) (lf 8707773037675025088580) (lf 86321931657363)) (node (lf 1405189058262892568) (lf 9150395794262824747036) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1925283) (lf 945832893937762316) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 882786895388770324) (lf 3326211) (lf 3326211))) (node (node (lf 51129505521677) (lf 117658683834454) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940561512599404548) (lf 1116994970222805036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 1098986069003329604) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 93462246801444) (lf 3326259) (lf 3326259)))) (node (node (node (lf 882786900221427845) (lf 3228009) (lf 8707755006783841157158) (lf 882786900221427845)) (node (lf 15570616456) (lf 963883575726948368) (lf 15570616456) (lf 15570616456)) (node (lf 16040714383) (lf 9150566944242804670516) (lf 16040714383) (lf 16040714383)) (node (lf 8121147495) (lf 8560136001704948105224) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771370446980) (lf 83567380381720) (lf 1044938474622779448) (lf 85771370446980)) (node (lf 64325524332597) (lf 9150485864056349065240) (lf 64325524332597) (lf 64325524332597)) (node (lf 1126021967331868826) (lf 1135043453861691468) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224653501) (lf 7453286323483111211020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691192343) (lf 123158389325870) (lf 1044946171204436042) (lf 3691192343)) (node (lf 1126003273486450858) (lf 1008892084881031196) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16443580645) (lf 1062930883168428052) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7231889370199221420052) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 138549404860528) (lf 103914654638221) (lf 103914654638221)) (node (lf 118210990497927) (lf 1008923970718318636) (lf 118210990497927) (lf 118210990497927)) (node (lf 16913375466) (lf 127550328922204) (lf 16913375466) (lf 16913375466)) (node (lf 3506491) (lf 1098976173398310948) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 1098971775351849002) (lf 13355901063)) (node (lf 33538124898317) (lf 7379400274593406222360) (lf 33538124898317) (lf 33538124898317)) (node (lf 16309215443) (lf 9298140897932261146678) (lf 16309215443) (lf 16309215443)) (node (lf 2039929) (lf 9002920909869565952008) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 89620667007004) (lf 1062960569982206008) (lf 13892706439)) (node (lf 134152566751380) (lf 981868289167409176) (lf 134152566751380) (lf 134152566751380)) (node (lf 105181121531399715726917660) (lf 9298167939321234718810) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 115457138689183988937637950) (lf 846753701934104588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 963877534855512118) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900734477227884572) (lf 1116978477548830748) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257831) (lf 1044926379995160614) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 81370034929684) (lf 3522845) (lf 3522845))) (node (node (lf 516111) (lf 1134990677302771728) (lf 516111) (lf 516111)) (node (lf 4899512329) (lf 98961147199534) (lf 4899512329) (lf 4899512329)) (node (lf 1657386792662171752) (lf 666607514057605128) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293511) (lf 1062952873400696868) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1062977062656868388) (lf 1204357)) (node (lf 15100813465) (lf 98959536537616) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 136347495530542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 1062924286098178056) (lf 16577880243) (lf 16577880243))) (node (node (lf 900803497552822404) (lf 3441023) (lf 1062947375842525234) (lf 900803497552822404)) (node (lf 63225878437907) (lf 810731499300438040) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 8043708267617806041160) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 76969572335628) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 4496670764) (lf 1044938474623041596) (lf 12013723795)) (node (lf 135252212596902) (lf 900805692213280796) (lf 135252212596902) (lf 135252212596902)) (node (lf 106994141370981130044981282) (lf 1062924286098661384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 8707809035685718540300) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 1135017070347386952) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1116991671687872556) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 134148203995192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260715) (lf 1044916484390486036) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 891803990382542886) (lf 1409392645)) (node (lf 1368103) (lf 963870381587218448) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 837768494254080052) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028083) (lf 891787497708126216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 123156241842192) (lf 945853784457363506) (lf 1155085)) (node (lf 33538930286643) (lf 9150395792063801491480) (lf 33538930286643) (lf 33538930286643)) (node (lf 1549304248956272712) (lf 1008923970718318668) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 68727329235005) (lf 765688906225369100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657349) (lf 136350381572140) (lf 1062957271447470148) (lf 86321931657349)) (node (lf 67623924949035) (lf 8264979100320919928860) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 1098955282677751820) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 1044916484390027284) (lf 3383707) (lf 3383707))) (node (node (lf 51131384569869) (lf 1008926176385433690) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 1008916274136809516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722712109) (lf 1044943972181205062) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359031) (lf 909820588183601188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 7231925411090868355114) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 1117010363385823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034073288) (lf 9298167918430513791028) (lf 15034073288) (lf 15034073288)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771370446980) (lf 878304192119652376) (lf 909834881834975288) (lf 85771370446980)) (node (lf 33538661720085) (lf 981868287690899480) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 981897975981359182) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 9002812825677532119052) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893331) (lf 819754099167117364) (lf 1044950569250947154) (lf 10268893331)) (node (lf 1548349) (lf 9150512887853136592924) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 122608700391460) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 6936777493816350752788) (lf 3490065) (lf 3490065))) (node (node (lf 846764701413228692) (lf 83565836697616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7896134315035445444742) (lf 1008926169741606956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 1099005860212703327) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 111055640920100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 8707709972986590625834) (lf 13745036271621)) (node (lf 59927477723173) (lf 8264843990133075312664) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206034056095482002) (lf 1116992771199991862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034745) (lf 8707908112678497615880) (lf 8658034745) (lf 8658034745))) (node (node (lf 1224988445433233416) (lf 837759151358033948) (lf 127550328897592) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 9150593950447406153752) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 9298276029010826690656) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 7305793435686459179020) (lf 2105567) (lf 2105567))) (node (node (lf 3825475609) (lf 1135007172595253302) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 102258474074156) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 891806191083634730) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 7231970434992514236436) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 900805692213133328) (lf 1319063) (lf 1319063)) (node (lf 128106595147973) (lf 1116991671687872558) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990771) (lf 6936642379230459625480) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 107758314094628) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 1044943972181000228) (lf 90117)) (node (lf 999887088542466190) (lf 98959536521232) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638012101) (lf 102259682132014) (lf 15638012101) (lf 15638012101)) (node (lf 7986896979) (lf 8707529810309797806088) (lf 7986896979) (lf 7986896979))) (node (node (lf 9740205138888510980100) (lf 3219847) (lf 8707773023381373927466) (lf 9740205138888510980100)) (node (lf 11068532865973856059404) (lf 810731499300421656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16376283332) (lf 9150593969139103825978) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410315284712) (lf 6272559594774731063308) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1543675923) (lf 981874339434151964) (lf 1099008059235991608) (lf 1543675923)) (node (lf 65424767508503) (lf 85764994334748) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843297) (lf 74771018842120) (lf 1843297) (lf 1843297)) (node (lf 1153058960071049438) (lf 8707745985290935238668) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 720660063086346376) (lf 1008908582051905594) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091061) (lf 123151745138732) (lf 16980091061) (lf 16980091061)) (node (lf 108807751488355205487820872) (lf 882803389875388466) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260709) (lf 8560136008302017871892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335431) (lf 3391835) (lf 6936741474914936373286) (lf 1335431)) (node (lf 352291) (lf 136347495284752) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 123152819290158) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867123) (lf 7453250292487068925960) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033517067) (lf 89620398407696) (lf 8560136024794692288562) (lf 5033517067)) (node (lf 100617462112403) (lf 981868287690653720) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 9298122893429356281928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 76971988254732) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496389) (lf 102265520603180) (lf 7453376426261984362564) (lf 15944596496389)) (node (lf 66524279136309) (lf 1116978477548290076) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 747674510333100044) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 9003056020057410568204) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 123158389325900) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1008906378532012076) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1044938474623066172) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 765703198936973348) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 7305757421183091310630) (lf 4630814725)) (node (lf 12282290311) (lf 963880277192015888) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 1008905279020564532) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 1062924286098341896) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559941) (lf 734172511369134104) (lf 9003056040948131495986) (lf 15944059559941)) (node (lf 33538661834773) (lf 837753098675372056) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 1117012562409111628) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 765688908641288204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312389) (lf 100066497314862) (lf 8707773038774536716358) (lf 10537312389)) (node (lf 103916399648939) (lf 8043681221830785957916) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 81370236256276) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 6936723450620822208532) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 123158389456992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 119852807847980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722466349) (lf 1044946171204460618) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211577) (lf 97860293378084) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 882798990016839722) (lf 9597689991)) (node (lf 128655344099490) (lf 1135030259721961488) (lf 128655344099490) (lf 128655344099490)) (node (lf 1728595) (lf 8264979114614571089974) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 891787499184635912) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 981891931351760920) (lf 1098986069003108408) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 8043708241229526974488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057741) (lf 9150593984532266614870) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 945832893065134092) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1008913530995081268) (lf 9003074085033454960744) (lf 14429642899)) (node (lf 68723570860077) (lf 9298122869240100470812) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 127550328922148) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 8707664924895688933396) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 83567984181264) (lf 270351) (lf 270351)) (node (lf 4899528773) (lf 1117015860944044076) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 630578718380752904) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 134148203675684) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 90119) (lf 3162451) (lf 1044946171204288548) (lf 90119)) (node (lf 2214797329) (lf 113254932512784) (lf 2214797329) (lf 2214797329)) (node (lf 1044945627757707400) (lf 1116994970222805038) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7718199347) (lf 74770549080072) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268778631) (lf 3441021) (lf 8707908131370195288106) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 83567984345112) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134154513055892) (lf 963880277192048712) (lf 134154513055892) (lf 134154513055892)) (node (lf 140754200477928) (lf 7231790286609372577804) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5570256915) (lf 89620667564060) (lf 8560172059089269456956) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 981870486713892892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 74773166489608) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 8707754992490189996044) (lf 8658067553) (lf 8658067553))) (node (node (lf 87971199090824) (lf 1135009371618508858) (lf 87971199090824) (lf 87971199090824)) (node (lf 516155) (lf 837768490630152236) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 107756703440952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 882786896999645204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3277149) (lf 6936777503711955402790) (lf 1597587)) (node (lf 1466531) (lf 98961147199504) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 1135043453861691438) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727329300533) (lf 801715504221143048) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624254603) (lf 98966985670672) (lf 8560172053591711318066) (lf 13624254603)) (node (lf 133603213598867) (lf 1134990677302951960) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885321) (lf 9298167929425630068808) (lf 8120885321) (lf 8120885321)) (node (lf 9298289549712696230074) (lf 6272640659568023879692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836929063844724740) (lf 117658683621420) (lf 7748542345840383574084) (lf 10182836929063844724740)) (node (lf 1405189058262908980) (lf 8043591149838238384156) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1892515) (lf 882782499154460684) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 801722100888141844) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 981886979388424236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 107758515617860) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 882796790993436708) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 1908903) (lf 119852807847952) (lf 1908903) (lf 1908903)) (node (lf 13893197967) (lf 9150548929844295155764) (lf 13893197967) (lf 13893197967)) (node (lf 16980549813) (lf 7453331357280361742344) (lf 16980549813) (lf 16980549813))) (node (node (lf 42334217805837) (lf 107212584615960) (lf 909830483788398648) (lf 42334217805837)) (node (lf 64324987412501) (lf 900803493458673688) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 1135030259721961548) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 801717703244398604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237015) (lf 117660831105070) (lf 9003074066341757288518) (lf 1237015)) (node (lf 138001394393259) (lf 927827290380402716) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 945837291984273428) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 6567806583544469602324) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 138546787221548) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554371817700) (lf 1044950569250971730) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391803) (lf 97862709297188) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 93464662835242) (lf 11208351879)) (node (lf 33538124898341) (lf 702645107840745496) (lf 33538124898341) (lf 33538124898341)) (node (lf 12470512451469747699730) (lf 8265105215404137693238) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 909801897694150664) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 1116999920173121560) (lf 1098987168514752568) (lf 5301723143)) (node (lf 134702859460757) (lf 9150548914451132366872) (lf 134702859460757) (lf 134702859460757)) (node (lf 12839492374438441861196) (lf 9298276023513268551766) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 974959) (lf 1098955282677432332) (lf 974959) (lf 974959))) (node (node (lf 7896026202252887867526) (lf 837769597188259894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 1008892085954936860) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 134148203995172) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 891794094777892884) (lf 3391773) (lf 3391773))) (node (node (lf 778267) (lf 1008889885857349648) (lf 778267) (lf 778267)) (node (lf 4899528713) (lf 1135043453861691436) (lf 4899528713) (lf 4899528713)) (node (lf 62129856946281) (lf 630578720796672008) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 945859281344233508) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 127550328897572) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 7516553232) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 1008916274136809518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662547) (lf 909801896485879816) (lf 16443662547) (lf 16443662547))) (node (node (lf 110511187370117) (lf 3359103) (lf 891810587452309554) (lf 110511187370117)) (node (lf 32439150206995) (lf 83570400264216) (lf 32439150206995) (lf 32439150206995)) (node (lf 7986667603) (lf 1117002666804346952) (lf 7986667603) (lf 7986667603)) (node (lf 8389615675) (lf 747674506507878412) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 909830484996472892) (lf 10403094675)) (node (lf 135801968418983) (lf 1134992876326191132) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 945830694914506760) (lf 843811) (lf 843811)) (node (lf 17249050873) (lf 8560199054298754662412) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 1008916280780783688) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 981883680853491756) (lf 2105533) (lf 2105533)) (node (lf 16712016101) (lf 6174531640) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 9002902902068126203924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 9002812839971183280166) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 98963563118608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710733) (lf 837768491838160948) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 9002812823478508863496) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624369291) (lf 10939367440) (lf 9002902918560800620594) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 7896017195049270280216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510157849) (lf 1008919572671742028) (lf 6510157849) (lf 6510157849)) (node (lf 70926889558125) (lf 7305658327697637818380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876947) (lf 123158389325868) (lf 9002920942854914785348) (lf 10268876947)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 76972190040076) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 891794094777729044) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 1117010366271782998) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369576645) (lf 1135009369000722476) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 909835982755938374) (lf 15772246187) (lf 15772246187)) (node (lf 3375413) (lf 846770192460890148) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3309929) (lf 9003074048749571244070) (lf 1105927)) (node (lf 1400875) (lf 981902372551442448) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 9298140896832749518900) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 8707709954294892953608) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 107212584632344) (lf 1062952873400696888) (lf 85771370446980)) (node (lf 31339638464533) (lf 9298059816646293913624) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331803290) (lf 8043744299713359953998) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139104664527037) (lf 801717705660317708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691175955) (lf 10939662382) (lf 1062960569982353482) (lf 3691175955)) (node (lf 1126003273486450842) (lf 1116978477548535836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15638241477) (lf 93464864047140) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 8707628896098669903892) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 138551552344176) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 117655261069356) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 129749620613212) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522875) (lf 103358120001572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 7231970447087142141994) (lf 13356032135)) (node (lf 59927477723179) (lf 702645109854011416) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134419) (lf 1008906379606097974) (lf 14430134419) (lf 14430134419)) (node (lf 8121131113) (lf 1044909887320719368) (lf 8121131113) (lf 8121131113))) (node (node (lf 113259295359110) (lf 89620667023388) (lf 1098989367538040888) (lf 113259295359110)) (node (lf 1098981675319574676) (lf 9150566928849641881624) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794719) (lf 9298276025712291807322) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8560136003903971360780) (lf 2105595) (lf 2105595))) (node (node (lf 1677893641) (lf 1008913531129298998) (lf 1677893641) (lf 1677893641)) (node (lf 11658900734476825231388) (lf 9298275991627431346204) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16040911047) (lf 1062940778773078054) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1044916484390191124) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 85764859985936) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 981883680853491758) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723052) (lf 6272559592575707807752) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342663) (lf 1098981670956531748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1099005860212703268) (lf 1335429)) (node (lf 1843361) (lf 102258474074128) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 1008923970718318638) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 1098953083654012936) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 3473791) (lf 1098976173398360114) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 819738698689396760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 8265069196502723313736) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 846753699786424332) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 98959536521251) (lf 1062952873400959036) (lf 12013756563)) (node (lf 135252212596886) (lf 963856087935991836) (lf 135252212596886) (lf 135252212596886)) (node (lf 1892581) (lf 1098953083654234120) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 1044912086343974924) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 117658683621452) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1135006070465789996) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 1098959680724238356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 91265639579686) (lf 2483134469)) (node (lf 56628540203047) (lf 1008906378532012048) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 9150422829054728552500) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712114419) (lf 909801896486043656) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559947) (lf 10939662352) (lf 9002956961756329164850) (lf 15944059559947)) (node (lf 31339638579237) (lf 9297969744653746339864) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054145536024) (lf 117655261069388) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 68726792364093) (lf 6936741460621285212172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339658901) (lf 136347495456812) (lf 8707908145663846449220) (lf 99516339658901)) (node (lf 94902964506261946789871642) (lf 9150422815860589019164) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 81370236092436) (lf 7315726437) (lf 7315726437)) (node (lf 3408135) (lf 1062930883167944724) (lf 3408135) (lf 3408135))) (node (node (lf 85835946946058649289785356) (lf 119857707090010) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 109958679560236) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 1062958370959122502) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 93464662720548) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 801734198334734378) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 1135024762163740688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1687752) (lf 1116991671688364084) (lf 1687752) (lf 1687752)) (node (lf 7986667575) (lf 8560172030501967134728) (lf 7986667575) (lf 7986667575))) (node (node (lf 10470137988) (lf 89620398833688) (lf 945863679390810168) (lf 10470137988)) (node (lf 64325524299813) (lf 1008889885857775640) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 9298140911126400680014) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910140) (lf 846753699786588172) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268893319) (lf 837768497676632116) (lf 9003074072938827055186) (lf 10268893319)) (node (lf 33539064504365) (lf 8043744272225569259548) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611204) (lf 108858027065380) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522833) (lf 7231925398996240449556) (lf 3522833) (lf 3522833))) (node (node (lf 846764701413228684) (lf 83565970915344) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486430125394151096454) (lf 119854284357676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 1099008059235991647) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 115454224302116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133315338245) (lf 3375481) (lf 8707746001783609655338) (lf 40133315338245)) (node (lf 59926403915789) (lf 702645112269930520) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443400389) (lf 9298276005921082507318) (lf 16443400389) (lf 16443400389)) (node (lf 8121032761) (lf 9003056017858387312648) (lf 8121032761) (lf 8121032761))) (node (node (lf 1224996691971784716) (lf 900809546141335580) (lf 129749620588600) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 9298167903037351002136) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843423) (lf 1135043453861691504) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7453367388276404027404) (lf 2056439) (lf 2056439))) (node (node (lf 3825410057) (lf 1135014320695902262) (lf 3825410057) (lf 3825410057)) (node (lf 103916399665309) (lf 109955994992684) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 909820589593149482) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 7305757411287486660628) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 927827290380009488) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 1135006070465789998) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986913395) (lf 7231790284410349322248) (lf 7986913395) (lf 7986913395)) (node (lf 3260747) (lf 1044942872669356068) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 1062958370958917668) (lf 155653)) (node (lf 2214830105) (lf 102258474057744) (lf 2214830105) (lf 2214830105)) (node (lf 13490495625) (lf 981886979388424238) (lf 13490495625) (lf 13490495625)) (node (lf 7986896947) (lf 9002677715489687502856) (lf 7986896947) (lf 7986896947))) (node (node (lf 9740205143286557491204) (lf 3375485) (lf 1044928579018391594) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 819738698689380376) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 9298167921729048674362) (lf 14094467220) (lf 14094467220)) (node (lf 1153058410315284712) (lf 6567707499954620760076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1812111379) (lf 981891931620196380) (lf 7305793462074738245692) (lf 1812111379)) (node (lf 30239992635415) (lf 810733698323677212) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 74773166325768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473))) (node (node (lf 87971199107220) (lf 1008913531397734458) (lf 87971199107220) (lf 87971199107220)) (node (lf 16980091037) (lf 136347495284780) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 97862910967858) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 8707709960891962720276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7231889380094826070054) (lf 1204363)) (node (lf 417827) (lf 819754091852234768) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 1117015860944044078) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329415221) (lf 765686709618032648) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722763) (lf 89620666875920) (lf 9002857882564526833714) (lf 9597722763)) (node (lf 133603213615283) (lf 1008889885857529880) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510272585) (lf 8265123239698251857992) (lf 6510272585) (lf 6510272585)) (node (lf 16846250203) (lf 1044912086343516172) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 109962102112300) (lf 8560181070686570725444) (lf 29139004497941)) (node (lf 66524279136281) (lf 6862999529118679597084) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 765688908842614796) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 9003074034455920082956) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 10939662412) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 1116992771199516716) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 891820484734795844) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 801731996492808228) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 8560136018197622521894) (lf 9463472261)) (node (lf 15503646887) (lf 1008916274136809488) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339913230) (lf 98963563315252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 1098953083654176776) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 83565836787736) (lf 9003074055346641010738) (lf 24740957921293)) (node (lf 64325524299827) (lf 8043618169236979400728) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 1135026961187029068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 8560054939110678544396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147990677) (lf 102265520603182) (lf 1044943972181180486) (lf 12147990677)) (node (lf 103916399648923) (lf 8265042150715703230492) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 7231871355800711905300) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 123151745384492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792233005) (lf 1062960569982378058) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277113) (lf 846774590507466788) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 891806189405798442) (lf 10134560903)) (node (lf 128654337392778) (lf 136347495825424) (lf 128654337392778) (lf 128654337392778)) (node (lf 63228026183699) (lf 9297996782744185028662) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 8560181037701221892104) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 1008895936929988632) (lf 108857825738808) (lf 5301739535)) (node (lf 103915996995733) (lf 8265069170114444247064) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332555702301) (lf 9298167937122211463254) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 76971988418572) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 98966986162228) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 8265123215508996046876) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 127558314950692) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 927825091356721168) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 1135030259721961516) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 6936606350433440595976) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 882808885621522468) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 1062960569982205988) (lf 155655)) (node (lf 6509830169) (lf 117653515894800) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 1135009369000722478) (lf 1663051) (lf 1663051)) (node (lf 111830139851395719213236274) (lf 846751500763168776) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 110511187370119) (lf 3473789) (lf 9003074050948594499626) (lf 110511187370119)) (node (lf 1466419) (lf 963853888912719896) (lf 1466419) (lf 1466419)) (node (lf 16376168596) (lf 981894675969966152) (lf 16376168596) (lf 16376168596)) (node (lf 140754200461544) (lf 8559955859918876213260) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 5570453523) (lf 1116982328255512604) (lf 8707746011679214305340) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1008892084880769052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942181) (lf 882780300131205128) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 9002902897670079692812) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 900818886352863276) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 107758515421240) (lf 16712016103) (lf 16712016103)) (node (lf 3227943) (lf 8560172037099036901396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3293533) (lf 7231925408891845099558) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 963869282075574288) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 8264961099116549947444) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 7231925392399170682888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 100066497314832) (lf 8707746006181656166450) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 6862999526919656341528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839069209) (lf 9298276015816687157320) (lf 5839069209) (lf 5839069209)) (node (lf 2072701) (lf 747674507715854348) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931262867980292) (lf 117660831105068) (lf 909834883042984004) (lf 10182836931262867980292)) (node (lf 11511308765289750364184) (lf 8264952078723155656732) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 81367618846740) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 1008923975214694486) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1008908577555300396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 1062940778772611108) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 8560172046994641551398) (lf 13221601413)) (node (lf 15637733513) (lf 123151745384464) (lf 15637733513) (lf 15637733513)) (node (lf 16040714439) (lf 9298122882434240004148) (lf 16040714439) (lf 16040714439)) (node (lf 9298276040563618513076) (lf 7748479262460251439112) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81000834017446539126980612) (lf 83565971005464) (lf 945859281344233528) (lf 81000834017446539126980612)) (node (lf 33538930286629) (lf 7896107267041817853976) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126021967331868874) (lf 136347495825484) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304224719085) (lf 6936777489418304241676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910035) (lf 119857706909742) (lf 8560235117180634153034) (lf 1677910035)) (node (lf 102816351084699) (lf 963856087936237596) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 81370236551188) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 765693304271880212) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 136350381572208) (lf 88521223348365) (lf 88521223348365)) (node (lf 113812943986823) (lf 1117005965339246636) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554371817700) (lf 1062964968028889170) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440955) (lf 1044932977064558628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3424627) (lf 1044928579018096682) (lf 13355835527)) (node (lf 24741897609229) (lf 6641530511643681980440) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668770955282) (lf 963870383332311094) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 8560199052099731406856) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 1134996726496591896) (lf 111056849027128) (lf 5301985295)) (node (lf 103366241173652) (lf 9298122867041077215256) (lf 103366241173652) (lf 103366241173652)) (node (lf 12839366271999406604316) (lf 1008926170815397978) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974943) (lf 7231970430594467725324) (lf 974943) (lf 974943))) (node (node (lf 1253401) (lf 900819991971561526) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 9150593952646429409308) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 909808493555810324) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 83570400100368) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 819754091852234798) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186217) (lf 8559919828922833928200) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227975) (lf 103360267517988) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 129749620588580) (lf 1106053)) (node (lf 15100813469) (lf 136347495268368) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 117653516156974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 74772964999176) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004101) (lf 3383707) (lf 97862709346354) (lf 13490004101)) (node (lf 63225878454323) (lf 1116976278525018136) (lf 63225878454323) (lf 63225878454323)) (node (lf 7986667591) (lf 1135017065582264392) (lf 7986667591) (lf 7986667591)) (node (lf 8255332411) (lf 765688905285795852) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 3087368227) (lf 8560199080687033729084) (lf 12013707411)) (node (lf 135801968320663) (lf 810733698323693596) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 74773166784520) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 8707773006888699510796) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959644179) (lf 109962102440008) (lf 3959644179) (lf 3959644179)) (node (lf 17181409440) (lf 1008905279020367916) (lf 17181409440) (lf 17181409440)) (node (lf 15638241481) (lf 127550328922168) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 8560199058696801173524) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 846767993437749286) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1116991671687872528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 8043618184630142189620) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936101522781798452) (lf 846751500763332616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624500363) (lf 117658683621392) (lf 909824987438334002) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 8264952076524132401176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967193) (lf 1117005965339246668) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366109) (lf 8707610877302113878028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312403) (lf 10939662380) (lf 8707809066472044118084) (lf 10537312403)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 1044912086343999500) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 909808493555646484) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495621) (lf 109956263641132) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 882798990016725028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 801734195918815274) (lf 1006706695)) (node (lf 32438747504683) (lf 1008923970718318608) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 1008905280094470196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 9002857859474782650376) (lf 8121147447) (lf 8121147447))) (node (node (lf 9463480452) (lf 819744752580083736) (lf 1098981670956531768) (lf 9463480452)) (node (lf 64325255864357) (lf 927825091357147160) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 8560090967907697573900) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838659591) (lf 136350381572142) (lf 9003056054142271029322) (lf 5838659591)) (node (lf 1126003273486385306) (lf 1134992876326453276) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16443613413) (lf 6375800868) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 9002776801278559600660) (lf 3408145) (lf 3408145))) (node (node (lf 6936696433977169445004) (lf 1135043456478969976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 1117010363385823276) (lf 118211393151111) (lf 118211393151111)) (node (lf 16913375460) (lf 134148203995228) (lf 16913375460) (lf 16913375460)) (node (lf 3178813) (lf 107756703383588) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 846770194608521258) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 7895909108658213191704) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309248211) (lf 9150593966940080570422) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 1062924286098636808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143082815497) (lf 810737553593761820) (lf 1062964968028782648) (lf 18143082815497)) (node (lf 134153036538004) (lf 9298140881439586730008) (lf 134153036538004) (lf 134153036538004)) (node (lf 778331) (lf 1117015860944175200) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 8707709956493916209164) (lf 2105591) (lf 2105591))) (node (node (lf 3825410069) (lf 100066497790006) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 98959536537644) (lf 12685107381) (lf 12685107381)) (node (lf 16040911015) (lf 1098969576328912934) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1062930883168108564) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 85764994203664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028745) (lf 1008905279020367918) (lf 7047028745) (lf 7047028745)) (node (lf 1657395039200723048) (lf 6567707497755597504520) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 891820483057057828) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 1099008059235991588) (lf 1597573)) (node (lf 1335331) (lf 109955994992656) (lf 1335331) (lf 1335331)) (node (lf 120410416439435) (lf 117655261069358) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 9002758780282980319240) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 3506559) (lf 7231970451485188653106) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 900803493190025240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 8043744296414825070664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 882782497342259212) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 98966985670700) (lf 8707908141265799938108) (lf 14161436819)) (node (lf 135252212498582) (lf 981870486713909276) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925349) (lf 1098953083654496264) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 1062926485121892364) (lf 2105569) (lf 2105569))) (node (node (lf 12550643867) (lf 119857706909772) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 100060658843692) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 909830485197799484) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 8707908119275567382548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1062940778772758566) (lf 4630618117)) (node (lf 56628003266567) (lf 1116992771199516688) (lf 56628003266567) (lf 56628003266567)) (node (lf 12249124504285601153036) (lf 900818889037381684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549875) (lf 945830694041878536) (lf 16980549875) (lf 16980549875))) (node (node (lf 42332338626571) (lf 136350381572112) (lf 1044932977064902706) (lf 42332338626571)) (node (lf 31339638579221) (lf 6863008534118911098904) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248956272664) (lf 1117010363385823308) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792889672658419804) (lf 7231889365801174908940) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537345173) (lf 136352529055788) (lf 9003056050843736145988) (lf 10537345173)) (node (lf 94905178124558541550665770) (lf 900805692481929244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852597349) (lf 122605478903828) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 1098959680723779604) (lf 3457287) (lf 3457287))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687899719) (lf 1117002666804314156) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722662957) (lf 1098987168514957382) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424567) (lf 1044928579017981988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3342701) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 1008926169741606928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1835214) (lf 1135006070466281524) (lf 1835214) (lf 1835214)) (node (lf 16712130803) (lf 8707745983091911983112) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 107212584878104) (lf 107758314094648) (lf 1171471)) (node (lf 64325524299797) (lf 83570400526360) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605901) (lf 8265123247394833252438) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703804) (lf 882782497342423052) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12282175639) (lf 963877534721294388) (lf 1062977062656868444) (lf 12282175639)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 111057050353700) (lf 1892455) (lf 1892455)) (node (lf 3522835) (lf 7305712375291212873748) (lf 3522835) (lf 3522835))) (node (node (lf 846763051944411276) (lf 810731499300257808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486466154191170060422) (lf 1117012562409111596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 5460866824533992112136) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 6174474276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 9002893906963499352106) (lf 40133852274697)) (node (lf 59927477723149) (lf 9150287705672744402968) (lf 59927477723149) (lf 59927477723149)) (node (lf 14161584277) (lf 900822185156345914) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 9003074032256896827400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 900827138327379996) (lf 134148203970616) (lf 1224996691971784712)) (node (lf 65424767508531) (lf 1116976278525575192) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827035) (lf 630578720997998600) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7748515293456293724172) (lf 2056431) (lf 2056431))) (node (node (lf 84122774184073) (lf 900822190994817082) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021045) (lf 5100650540) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 93464864456746) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7453331363877431509012) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 1008892084880637968) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 981884780365135918) (lf 15638012103) (lf 15638012103)) (node (lf 8255348851) (lf 7305577260705321746440) (lf 8255348851) (lf 8255348851)) (node (lf 3293515) (lf 1062957271447273508) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 1098987168514752548) (lf 286725)) (node (lf 2214830097) (lf 109955994976272) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 1008908577555300398) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255332435) (lf 765686706262540296) (lf 8255332435) (lf 8255332435))) (node (node (lf 9740205143287027277830) (lf 3391869) (lf 1062942977796309034) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 837753097467297816) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283284) (lf 9298276008120105762874) (lf 16376283284) (lf 16376283284)) (node (lf 140754200477940) (lf 666609714423037964) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 1008895937198424092) (lf 7453367414664683094076) (lf 3422724115)) (node (lf 65424633258023) (lf 900805692213264412) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589668512) (lf 765686709819359240) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 7453376395475658784780) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122707067016) (lf 102265521045562) (lf 84122707067016) (lf 84122707067016)) (node (lf 139100905971869) (lf 138546786975788) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282160193960349040712) (lf 1098976173398417458) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 9002857866071852417044) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3178845) (lf 8707628905994274553894) (lf 1335435)) (node (lf 1368227) (lf 837768490630152208) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1135030259721961518) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867061) (lf 8707628889501600137224) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 10939105296) (lf 7453367409167124955186) (lf 10403029131)) (node (lf 102816619585683) (lf 83570400280600) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967255) (lf 9298140907827865796680) (lf 8120967255) (lf 8120967255)) (node (lf 16846250171) (lf 1062926485121433612) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 10939367468) (lf 8707755023276515573828) (lf 10182728842672787832836)) (node (lf 66524279119897) (lf 7379508363183486566428) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 801717705861644300) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 747678904554389524) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 136350381572172) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1135007169977434156) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 909834883244310596) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 91263223513124) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1117002666804314128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1135006070465986612) (lf 13893198023) (lf 13893198023)) (node (lf 16712114357) (lf 7231970428395444469768) (lf 16712114357) (lf 16712114357))) (node (node (lf 42333143965709) (lf 89620398571544) (lf 882808885621522488) (lf 42333143965709)) (node (lf 29140480991253) (lf 8264979098121896673304) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 123152819290188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8707628891700623392780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12147925125) (lf 109962102112302) (lf 8707908146763358076998) (lf 12147925125)) (node (lf 138001394393267) (lf 9150485866255372320796) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 891794096455729172) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8707610881700160389140) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 7516815404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016382146554406048989228) (lf 1098989367538212938) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326265) (lf 882803388063301668) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 909820588183715882) (lf 11208302727)) (node (lf 1053944578863022218) (lf 1135043453861691408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 100063074943030) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 8707754990291166740488) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 1008913529116033048) (lf 1044943972181000248) (lf 3154239499)) (node (lf 134702859460787) (lf 8265105198911463276568) (lf 134702859460787) (lf 134702859460787)) (node (lf 68725987057693) (lf 1117010363386036310) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 1044912086343680012) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1135006073083625524) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 9150566931048665137180) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986798631) (lf 129749620613156) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 846758097833099284) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 963853888912556048) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 136347495825452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 891816085010481188) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 1044950569250865188) (lf 155659)) (node (lf 6509830161) (lf 119852807585808) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 963880277192015918) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577896691) (lf 882780298319003656) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490004103) (lf 3506557) (lf 846774590507515954) (lf 13490004103)) (node (lf 32439284441139) (lf 981868287690637336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1008916274136842312) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 8707529812508821061644) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 1116999920441557020) (lf 9002893916859104002108) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 85769423519772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 891787499385962504) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 7748542315054057996300) (lf 8658034785) (lf 8658034785))) (node (node (lf 1946378259) (lf 963880284506996808) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 98961147199532) (lf 516143) (lf 516143)) (node (lf 15638257865) (lf 108858027065400) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 8707745989688981749780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3342685) (lf 801731999311478822) (lf 1089541)) (node (lf 10773132750418740527108) (lf 981883680853491728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 59929625469003) (lf 819754095744565300) (lf 59929625469003) (lf 59929625469003)) (node (lf 112434676557187077582389300) (lf 7453286321284087955464) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 102265520603152) (lf 9002893911361545863218) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 7379508360984463310872) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120885273) (lf 963883575726948428) (lf 8120885273) (lf 8120885273)) (node (lf 68727732084845) (lf 6936723446222775697420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931263069331460) (lf 119857706909740) (lf 8560199085085080240196) (lf 10182836931263069331460)) (node (lf 1405189058262908952) (lf 810733702350274588) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925315) (lf 909804096918732812) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 846758097832935444) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1008923977362178134) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 102262098051116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 801734195516096548) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 8707745999584586399782) (lf 13221666949)) (node (lf 1908873) (lf 136347495530512) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 8265123228703135580212) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 846751502910849032) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017453136196747268) (lf 89620398587928) (lf 103360267518008) (lf 81000834017453136196747268)) (node (lf 33538930286613) (lf 8265042148516679974936) (lf 33538930286613) (lf 33538930286613)) (node (lf 999919527894007962) (lf 138546787516492) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304224719037) (lf 7231925394598193938444) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910023) (lf 123156241842222) (lf 8707809069770579001418) (lf 1677910023)) (node (lf 846779546229620890) (lf 981870486714155036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15906709733) (lf 1044916484390510612) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 6936741465019331723284) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 136352529055856) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023060679) (lf 981902372551442476) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906717924) (lf 1098993765584724050) (lf 15906717924) (lf 15906717924)) (node (lf 3473723) (lf 1062947375842476068) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 1062942977796014122) (lf 11208417415)) (node (lf 59926403964965) (lf 6715317487938654404632) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698602707) (lf 9298122883533751631926) (lf 14698602707) (lf 14698602707)) (node (lf 9150697582724241866934) (lf 8707773004689676255240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 1044946171204288568) (lf 13892706443)) (node (lf 134153036538034) (lf 8265123213309972791320) (lf 134153036538034) (lf 134153036538034)) (node (lf 12839492374438441861148) (lf 9150593986731289870426) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 7453331359479384997900) (lf 909407) (lf 909407))) (node (node (lf 1677910037) (lf 100066497495094) (lf 1677910037) (lf 1677910037)) (node (lf 11658900734477227950108) (lf 9298167905236374257692) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257863) (lf 909818390569893926) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 945837291111645204) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 1116976278524854288) (lf 778263) (lf 778263)) (node (lf 7047028805) (lf 900818886352863278) (lf 7047028805) (lf 7047028805)) (node (lf 13577380161132323242088) (lf 8707493781512778776584) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 1044938474622779428) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 134148203970596) (lf 1138821)) (node (lf 1319065) (lf 138546786959376) (lf 1319065) (lf 1319065)) (node (lf 99740291233316286277107722) (lf 123151745384494) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 1044909887320260616) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490135177) (lf 3408255) (lf 1044932977064607794) (lf 13490135177)) (node (lf 63225878470707) (lf 1134990677302935576) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 7896134315027861192776) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 801717702841630732) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 10939121708) (lf 8707773033276978577468) (lf 14161191059)) (node (lf 100617260679318) (lf 837755296490569756) (lf 100617260679318) (lf 100617260679318)) (node (lf 942115) (lf 1044909887320743944) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 9002920912068589207564) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 1117002671837872200) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 98963563118636) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 129749620613176) (lf 16712016073) (lf 16712016073)) (node (lf 3244331) (lf 9002920916466635718676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 882796790993584166) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 1135006070465789968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132458639373) (lf 8264979113515059462196) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936103172250566708) (lf 882780298319167496) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7453250302387237781643) (lf 119857706909712) (lf 9002920932959310135346) (lf 7453250302387237781643)) (node (lf 1482805) (lf 810731503327019032) (lf 1482805) (lf 1482805)) (node (lf 8120770585) (lf 981902372551442508) (lf 8120770585) (lf 8120770585)) (node (lf 68727329366077) (lf 6567806579146423091212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147925139) (lf 136347495268387) (lf 1044942872669552708) (lf 12147925139)) (node (lf 32439015923739) (lf 7896044218846057807900) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 1062926485121916940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 81370034765844) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369543813) (lf 963880277192015916) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 108858027245638) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 891806189405683748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 6936777505910978658346) (lf 1543577607)) (node (lf 58827831894059) (lf 117655261069328) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190345) (lf 9150593965840568942644) (lf 15101190345) (lf 15101190345)) (node (lf 7986896951) (lf 7305793433487435923464) (lf 7986896951) (lf 7986896951))) (node (node (lf 10470137994) (lf 837759151089598488) (lf 891820483057057848) (lf 10470137994)) (node (lf 64325255864341) (lf 963853888912982040) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817037) (lf 8265123242996786741326) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131196) (lf 8707664920497642422284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838921751) (lf 138549404860462) (lf 9003074068540780544074) (lf 5838921751)) (node (lf 1126002723126591642) (lf 7896134290838605381660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906676933) (lf 107758515421220) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 801722101290909716) (lf 3457297) (lf 3457297))) (node (node (lf 720662262378037388) (lf 702645106632753168) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489772093634) (lf 1135024762163740716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 1062977062656868447) (lf 1957999) (lf 1957999)) (node (lf 3277117) (lf 108856349229092) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3342709) (lf 8560136020396645777450) (lf 1122313)) (node (lf 33538124849165) (lf 8043483061248158040088) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 9298167919530025418806) (lf 14698569875) (lf 14698569875)) (node (lf 8121131065) (lf 1098953083654471688) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035172900632860393480) (lf 819744752848519196) (lf 1098993765584617528) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1008889886931681304) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1135030259722092640) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9002857861673805905932) (lf 2105583) (lf 2105583))) (node (node (lf 2214797321) (lf 1116992774085738550) (lf 2214797321) (lf 2214797321)) (node (lf 12685107357) (lf 100059182383148) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 1098959680723943444) (lf 3473695) (lf 3473695))) (node (node (lf 1319067) (lf 810733698323546128) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 98963563118638) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200706664) (lf 666607515399782408) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195211) (lf 909834881834975268) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 6567806593440074252326) (lf 1138823)) (node (lf 303139) (lf 117653515911184) (lf 303139) (lf 303139)) (node (lf 129206509461643) (lf 1117010363385823278) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 765686707202113544) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 3539327) (lf 7305757427780161077298) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 83567984361496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 8265105225299742343240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 891789696731217932) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 98960543219756) (lf 9003056046445689634876) (lf 1220629)) (node (lf 1107986125593821334) (lf 1008892084880785436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1098955282677727244) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 119859854393420) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 963870381587218476) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 945859282216828988) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 9003056024455457079316) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 1098969576328593446) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1008908577555300368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124504285601103884) (lf 963869282075770932) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662517) (lf 74772965163016) (lf 16443662517) (lf 16443662517))) (node (node (lf 42333143932939) (lf 136352529055760) (lf 1098976173398655026) (lf 42333143932939)) (node (lf 64325255864371) (lf 8264961083723387158552) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900407449786056728) (lf 1135024762163740748) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 114852675792889672658419772) (lf 7305676342096147333132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268876933) (lf 138549404860460) (lf 9003074065242245660740) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 7600959364060951412764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 765693306889125908) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 6567788569145960087572) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 1135017065582231596) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930637) (lf 945866978798223434) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473719) (lf 1062942977795899428) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9002812842170206535722) (lf 4765048839)) (node (lf 129205167022219) (lf 123152819290128) (lf 129205167022219) (lf 129205167022219)) (node (lf 15034073288) (lf 9298276004821570879540) (lf 15034073288) (lf 15034073288)) (node (lf 16712130791) (lf 9002893888271801679880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 963859940656201752) (lf 1044942872669356088) (lf 1140973579)) (node (lf 64324987297813) (lf 1116976278525280280) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398229021) (lf 981902374027870294) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609204256956) (lf 891789696731381772) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14429659287) (lf 981891933230809140) (lf 1099005860212703324) (lf 14429659287)) (node (lf 68723570860085) (lf 963856089681149980) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 115455096930340) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 801722103706828820) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413179532) (lf 819738698689216528) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8486466157489704943750) (lf 1135026961187029036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 630578717038575624) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 127550328602660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 8707755008982864412714) (lf 9739988966106397196292)) (node (lf 11068532865973856059428) (lf 9297861658262689251352) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16443400341) (lf 9298122885732774887482) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554793) (lf 666609713080860684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971768328) (lf 89620667269148) (lf 1062977062656868408) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 1134990677303492632) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 666607515869544456) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 882782498953134092) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 102265520750650) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 117653515911212) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 1044928579018416170) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 7748479269057321205780) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 1116978477548142608) (lf 1269903) (lf 1269903)) (node (lf 13490512009) (lf 1008906378532012078) (lf 13490512009) (lf 13490512009)) (node (lf 7852679251) (lf 7453151213295266594824) (lf 7852679251) (lf 7852679251)) (node (lf 3342667) (lf 1098986069003108388) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p33133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116a5e5c7f511021df2119c03d044609b42a6823295c7007c00b80a501321fc60bf817d04051fa6084812c8fab152c16f82368f1719b40b4849e8f130e742ff810908d91d8e09686f98f061b7e42f87628d7319fc34087028ac301341dc45398d3a13421b7c0a901a104461d1811083e3167421785c8822316cc05a842481bb14442c4407b8152099203cc14900130094068400782260444101400381ba039403c807b01c607c40048561000600d41cf8033005e036c06a80a70156001c1b783b90a721ae469e83f70ba2173c2d1845508ba1c5410a85068d730e7c1dc80d50156036c24081d307ee17442e785a50b461b6437c871508aa117229ccd691e76403424081d308fa04f480e8ff10dba405480884cf0d72130c57a436f806a00cc29c85570ab23cec80e81d31fe2405435c878b1fc1001e003836f0dbe462c79c46df88fa04f41cf83b923160fdc6b2900b2026403c2e784cf0986168c22a8ae286df001c8c59018800f154c2ab90188007158401b8035006600bc00380031ab23cc47fe80db01aa17440e381cd03a602a405586ad04063f947da8ff70b421e247fd87e90b9e16942d186df0d9a1c0c3f583150f223f1c7ea82b9066a09743c987210faa0dba3f5c07704a11fa601b80350a7215547ff8fd50f1719d4168863710e21c943e183308f13174401b80351ab2153c2e785250b4a168c3c486cd0e0619fc2cc824b07fa3eac3f88ff48f13153c36fc5d10b9e169438b86d88ac300dc01a8031006600bc8c48e7f1d3a3a9c1cf8557077212041fb8ea91d3e14f43398563235e46aa004c0e300f601e407280dd0ac21b7c3c58bcb232a14ec01a803300ee00bc06a80a901563ca48da8f350f123c9c79b8f330ac646ac3f487eb0e421c9442687950fee161c8d985c300113cde0548f29003e0e7c1fb857b07ba3cdc7978273151208440c54f3781563cd40538d3d03a23cdc101842f02be2b2a5e5c6df0f1600d45e54fb9873e0fdc22383b90a3a10925e5c02f01b603540e980a9015612042da86dd17960fdc800813d15023ee48c98008a00314ec3fa87f70e421c94426886f0fd646ac80090070d6a19cc8d251939f7210bc7f6917984e63eea7dccfb904e63fa25e5c13d15962a242e28ad28dbf00d4019802f0f161b7c8d18f388dbf1e2c01a802f0902036c06a81d3015202ac8d185b50dba406c8098fef1f7a402c35b8273085e2f2a36ec6dd0de61b7a3c8c22b05d245e23c5c037006a00cc798802f01b603540e980a901563fe47f28fb51fee10bc13991b323260026004800323391e2629d8009000615948dc87890f161c84392884d0f2a1fdc2c391b30b861052399c7330f211fc60048007000215a411f83c50f1e1cde41887f08ac3038c03d80e5006e00d401880331cfe3a748cf8e93232e462439b851b0a7600d401885610e4219cc8d686b51d45467e8c4856523721e243c787210e5e21343f891ab233d463e8c78792a3831bc42fa8893237f225443051bd91021fd28ddc7210fd146e600380010aca08fa8dbc7e911022132401c867100546d62cf859d1f714666440879283e306ac8ca919900f6039401b8035006200cc0178009000239fc74e839f03e23a9c2ab83b907ee120474f8ea90ac60f14339853d235f1fc42c4872f10a507c601a8031006e3a740198e7f233201ec07281f10e6e465e2408ea88e6f14ec01a8031006e3a741cf802f001200041dc83f71d3e3a8c2b183c50ce61ad48d741f1806200d401b8e9d0ab23aa428d91990a76465c749803300f603942b0872103e21adc33991ac83e307a40f181bb0ce61dc40f88737113d158601a8031006e3a741cf800900061fa43fa91ab1d3e01cc1fb83db088e3a848da8ea283e314ec0f981f1109a46b42c486b30d5e157c2b086f0a35f46bc3f451b58b3a10bc20a51b3800e000c2cf8258a363057c10147c78e661f1a8d7c721235b213443791a490231cac40851ab801200048d4c5630789469e392884ea34b1624288862ca347154c8c547af8e561eba8d0c7250fd5465e0d580e300f603940178009000e00048cb8565047e1e243c787210e5e21343f883c501b6467e01b8035006200bc74e8e9f073e0fdc1dc85390ab216243398ea8a33b167420a519b8ff221e440751998356465e8c49195805e036a8c9c7fd0f35462601b8035006200bc8c48e9d23163a928c8c5c90fea463e4408856a31b1c242fa518b873e100c1dc47fd8e5e1ff28c4ce9d0aa63a928c3c8810f111eb63d6918590f21e5a8c1c0ff230320e48bfc8670ead17560b18167005917462ea851d0ba1056e0b28161005905660ad8159005945f607180fc8e7307c40f4869306821b0c3e4889511091cd62ef871109ea038c1078505106620e439c873510421d5c43284c701f610cc2f9517b844e09828bcc1150c2a0ac28bbc1f903fa076a8bad17521ba10b48765175886210dc86c517395be33242548cbca2db45b4878843921b145b6219842d21c145ae10f82328553089c29382a9048d45a68b5916922da3fcc15d90a4a2e319ec0bd8adea2d745ac16882b9059a3f428b7c6f3033a0d4a8b6c2bf05aa3f128b4d16922d745ac16282db1f8545ae7f182c1213545a67e9908f059243528b3c06b00de080a1d5c397075545968b29167006200d473f5167a2ca37c401d8ddca2cb00cc01c803f1bbd) (ReplayFast.packedGroup 6 0x22243da479f91121e7a421c89510851cee44a873a904322544104805912a20123e4c8950f911ee644a87b890bf217c439482b90be20aa40dc85f10351f5e42f87d68f8b217c3e2482990f220a23fcc8790ff11d2e43c874a9033220c40c47c391061f0a3bcc8810ef11c7e440871e9017220440546f191361bc2425c89f0de1212644b86f0908f2274378484591321bc2421c8930de11836436860c8a33211c28c4841908a14623bdc8430a311de642085188eef212c28c4775909214620fac77903e91dce3bb81f48ebb1dec0fa473d8eea07d239dc77303e9043e3ae810e80c31cec03047318e7a0182009c73100251cb639680128e531ca400947278e4e004a391c72300251c7e38f80128ed708242798505106a22243b58191037e221c34986c1106622543e482cb067d0cee1c5833a867f0e2c19f434187160d02262c4f50989111627c844488270e6c20944178736105a208c39b082111b61ce846ca4bf08a493044fd89fa497a29cc4fd0a71141e27d8506a43f13fc90f5275841e47fa90ac5a12429108e1d18422a3e3187c8f851d78746475a8cbc547232d49ce10a91cca35701a48d551cf8716473a8eec3a323b947161cc91c4a3970e7c8e54561873e15828eac4fd23a91156280845484c308a4130426584520992131c22904c50ee61cf83b8899b13f4266442187461082123c227048d45ee056917a855b08ac15642b184560ac223cc3a508f10f761d083dc894713fc25144a189fe128224fc4ff093d0ad611582b4855f08ac15742b384560aca134c22904d10f7e1d083de87b70e841ed43d787420f5a1ecc3a107b110961d18424884f0e8c213449b89fe126a24ec4ff0939135627e84d489a313f426844cf89fa133a269c4fd09a5496e1d0925a84cf08a4133478b89fe1e2a0efc22b03bd49c602691a2a4df1544326526d88fa3f6a935c041075d49a6293864c8f7b21fc3de526780d6080a931d2630c65499631983af24c71f9443a5261815a099292fc1a70a71497603380730815496e039857b07bd0ebe1cb83aea4b3198c92bc15d063549560c881bea4a7082441f81bf0ee31f6c3b852518d3e0d42927c15d062d4936926924f036e06e46ee524f9c0206cc6f5524d9bf237940da8e4e9e2f10ac21c8f16a4971bd437d86d4a493012c1b745078432141a3cec7d90f394916922821103fa0762923c5790aea1c0a14ec225053949161088180a4871a7c1a9519f8b3e088c139919ea4831c5c1ca523f8ac6016c2c48085247b214c3a2c8310e8948ee10b8383072946fe2fa87a1a37e1e8291cc0e3051548de2b38605060e14641208733109548d634f8354a46706740ed42678b6602d413352318a7e1622917c223013a096a916c40b089a0f7a915ca41167a03145da472184ea1c82914c4b7193d32a625784a9095a32a2913ca7d13de031454a4f1182f605cc7434efb9df63c4477f842b1e393c4677d8f1108523c0a78ac3f30a7e0eba788c42f1df73c5478884351df5489670f81731e99488e37d86f30d15488638486c0a43f057c24f521d886210b489c521b807a0ec290cc1f703fa060a90bc6110c2a0d4290ac2230146096a909c61309090ec62a283b08e4310e42a2859f072e088c04e803d0e411f9641887e4a42307dc0fe8188a41f042401f82df0faa483637c812a8ecb20c43b2520b8aaa1b4c32652098fce1d9e3ec87668d57149429386aa8f2f1c7410d83948f1b1c5c36d4757841e1c4427985df071e038c19988331072225443387730f42224c3ab8865240e0a2c07d80fd0be617d4129856500b20274018859f0a76096c3cd8797106221e439688450f1a004c28c824102a6195c0fa86f1031a1a3c1aa52078bbe0e3c0718288a40b1c2434885bf09ba1b0c2f99203910e222443152018bbe17042f951ff89e61c44282484f8a8600d442746b78a861adc2e451fd8a8e167c111809d232e09648fdd1990ef947e60bd81731ed147de05182588f5722043d551f5a3ea17042e18ccaa3eb2f142df8be4a3e747cc2a58547227d47ce7fe85431ffd062e29b86390b95061e0c381f9031547c608e8478861f0e3418751ef8e821f7a8f6c0370759108e0cf819b084547ae44a87a0837b13cc28281bd23d320d48f3c8890ed5479610b91e382be06228f0c69b0d3214da8efc4db1785036e2d585e881af035c00b80daa3bb02ac21251db83d203ea8ecc5df0be9475e0558426a3ab1a8423a84d0a3a7153c8e8c5a70b9d20ee41e883a8e4b057439251cf8d2e065c19f51cd89f6141a8e5c04f0771472632186d883bf187c08e82b083bb07740fb81dea33f14648cf85c8a38f150411a51c58ad2017c1e351c3810646e63bf874191061d02427c21f05b609e411b4725842e0622346c7dd075d03763ef8725109e0372344c68d0dea1a228dac8590f0146ce35a843b0b9146be8dd87dc87530e5c1d451ab8a42146c1ff83daa33f215c4408840a33b1ad431a5197843e00ec13d8236a32b16742e35193808a03528c5c397076146262cf82750b8d404610b8184a01f08440c2500183a603427d5c0d1038e07341014f37875a172479ac7e110b321e442c4f2785b6356635b86348f2735643c9472f8fca1cbc6b4c78522d51cae39588730c691c8612d87930e421f741d84d658cda05a418d4ae3814e2b8a3fac7f51ab322043ee4d3d8882)) (q (ReplayFast.packedGroup 6 0x2da627184e509ae2da29a9c46f09354d460ce8202a69f084c920530d82ae4c329a6c59904a14d2e15b931f22d14bb697683aca69316a41325347832e1f241a05345833a490a9a1c1ff24be0d529a0c2070e12031c9564b3190862cc28e3c2070eb21dbc8e3533d818e4cf299fc0e5267b081c99dd2cb2303460407d5339826604fc0164b99973203ea99bc04501a14996237849e837749940dd533580b20902999c5b104d14cc610492caa65f1a44361532d85ae0b2c1875301a60206fa995c047013105860b08316a653038c93c8896a64f0c5c33382b2a64b066409a81d6a6470a3c8e75321851e0cfa98fc11505594c760b484a0a637483c36046e184aa1b8290dc70b24354c669078504a62f1bec2685315874a0e8c267531384aa481c97f8340a6230954903530f833a0762986c65b061d47b68f68189030e04fc0ac51ed811602440ac91eca61700840a453098e12081c2e09307818a21aa404c75d10114c160ab865b236549de93b80fca60722440e053018ede1f4297fc7cb0f4549fe2e0927e8ed7139c3b552fd82be46a297dd1a70ef54be604b91e4a5ef11bc3c552f5832a0cfa979c25b00b24bc6396879aa5df1b9c36152ed8b124bae8d387dea5d3011c8e4802ca5cf15dc1ee52e582ba061291bd237112d4b369668442a5c7094c1aa4823904620d2969c0e501f54b1695c83aea55b16fc96747af829e053414e87af0e51315e0c88c5698bf1e842f94c5b8332066c0164c5786ca4b125fcc19f03b52e668bf8772966321842f94a35a5a628d462b4ab98fea0eba51acb9918b628d459892ad17f2084c55c924118bd2ae6388820f25ae49d42e08ab901724b3a96bc5df01c620cc41c91eb22fe219490392d701f51cd60cb86970e694b8637a86fb0db54b7e3328702a5bb178c22146198c321c0a96dc5e305114b661099232a5af09d42f951db8b1231468d3877e98971a9c1aa4ab9a55a45dc8ed84d903ee08446288ab90952312c96ac46f09a21bec24f51dba55a13648ed81daa5a74ab43cb52d18e2a4732967c0e30bbe21aa966d27701f530ee07180fa966330ec59852cb89ce1c2c2824c3ba55a1e5c51a8c3b18ad4b2612992069877081c9568c5b17322fe438880c501c6177c95b886b187616d42e08c5f258f1a7c3c652c58d260d02961c5a904c546c627f91b0a5831a7494f4139827204c401652bd84aa0d02956d2ad070a4af295fc13d030d4af662f8c5b255a0d641bb8b9918761ce45fc52ad98b628d45988207255a2cc41bc8b9917f230ec95dc0c5256d4a7634e929ca5731e1c3f352b781c6095407d92b5a40e4ace8f58752a563056c18e52af81da1112956cb3118be2e6451a8bf918b6081c06280e30bbe1c242e0886aa5571d6c07d52a989ce4a22953c6a909a94a2610480c524ea4a2441c81e922fe03ea952c04b01a50aae35181a105560d5a448c771112149860e0926101f54a8e0ae831ca5431c2c27185c52437486c28240f7a4c203da94fc19f09a54a7623784cca53715ec1ee52998326138494bc691098d4a56369848ca52709ec8cb9291a36a1722944c20925114a36108813d03ad49fe384928d24e91ce634988970bbe095443091eb0f9249fc14446e18d261b0c39c888523d60a222fbc1a90d52134a2f8c5f70dc217c2947c2090a094a3641a883910da2194945c6c30dce17ca944d27523d20702943c19103814a1605580d8a50707048f48504a5031a74269527f83d20d0293ec50524f720ec43452798eb603f293bc8050ea5499607f9261a2fe1db291fc8110fc548e634884c4a46f480c361521d8402062290dc6c3241f21b441a5201a4ea460407e51fd8fca1dd28fbc79d0eed47b601681330309476e0cf8c50a307083c06491830a09472603180650405471e8ed81c0a36707d4423486b81f617cc3adc75b10d546b62a49264a3530f2c25051a581ca03f28cec7d3107d3eae08e861f056509fe3cf827e9e6f1b042a186c28d1b15243464f2780963eaa0c5c55503153c561cb8f36913f14f48d2473589ae1cd244ec221246d226e1f6923e837b08240de48998a7a46b244bc709240122562a1919c9127152c79348898a8646ca443c4332439220e21c921a910300dc78a487f871e48e243cc21f241d0ec61cb83b090e709ec8fe4867872e47b241ec5a123ed20c61cc91a88fab00fc3ea4825843e471a3edc713239101ee114807a845f087c1174289871e0a2212dc22304b50976111825c84b3088c12c441987361062282c4f30a090f061cc83c0878f0e641e342418442090211fc221047d0a2e1c7828a882b0e6c20a430d871a0c32185c38d06150cf61c5833c846b087c11a4231843e08c211bc21f046d0a7e112829e8537089414d43ad872e0eb2235c39d08d50f0e1cc83c2878b0e641e243c987320f22233c39d08cd11a61ce8468898f13d4263444389f2110a3aec7db0eb9043e3ed810e8fa71f6c3e947c18fb61f023d4c7db0f511d6e3ed875a83eb20f40fa476f907a1dba403c83d100d1f6641e88248eb320f43ac40138fb2004a3c3c7d90f0d1d463ec87508e8f1f643a347b18fb21ec2396c8310e5920b6418882c903b20c440e474f90621d3a409c83110251cc6433873090cb219c43247a590ce1e92306c87f0c191ede43f87b690db222444348239112208a400c88910011f2e44487ca8f6b) (ReplayFast.packedGroup 6 0x109c260846d0bf2520270ec52d0b660acc714833328c9346e024802f009e38140848e1b0ebe39f4a53949a8ebf0124a548e711c36087c0278e050212346c68e83b7005e006c00c8017073e0e7423185a7084e13043af9199101611b4a2384690a2a14342fc8e330e9a14dc72a948f294a38a404e922f04b21c7c19980e91c3a05541598e7b056e520c3c28765025a06bc0d681f50fa252aa3afc0491c36013c7028109005e1d7c1698e448ebf1d7ca53812ca95301240278e05005e52a473b94ad813e04240da8431098604b43af91bd1016105c28a846ca957181c305833ea9530124a5484311ced52a600b80491c36013c70282c71c660b6472a94a5013e00bca55916b0a1652a43a491bd082e130c73b54a9805e01240278e051c36005c1638e3305b23954a52809f295152ae04f87850e9e52a606794a7836a39da70ec5710ade387402f8e689ad31d3c6b4548185660ccc1a19480a94b09ec1368e7d1c5216a4a4654a38ade0f6aa40d4651c511d3613b94808dbf1b7c3a654a1a8220acaa4fc7310ee552761a18266a9371d8c8cb54998fd211b4a4bc80b0ebd47de2a182b70596382415983330686381c11191f6a92b0f746fe5493a7c2119aa48c2db04ee08daa47c5a926e209a2a46c34304d1522e33984b8a9131a7426654878b52174aa42c5a90b9d520e2a0916aa9030b640d98763046d51fe2d38424a8fb18b4a3dc5bf0b0551e616f821f0bfe04240da87e90ebe1b7c405878308da1f5426084c304da39bc71394778b66109aa3acc5122d551ce69e945ca8e3027c21980cca8df0ccc15a546d8aca016411f546b86860acaa2ec09f0b3a51728fbc59f23ee5192a34c56307da016c1e254678b3a10526acc2dd1ab206cc43a87650fd151962cf8275245d518e34f86d6a8c3159499a545f8ac60fb42c4545d88661052906d20d232d516e21c83aca8b3147428d844707b6515e00f8424a8ab010c11b5191813e167421991910829514e01d80351bcd514691f918aa89f12dc5b6544d8a9a010c11a5447821a511aa25c54d008645aaa24c72f2315511e305846ca88b0be4196544382e60212a20c85f10b550fe21a83b0a87b111c22d543b87fa1662a1cc019004a0352a1bc01f01a94f1e02293c6a86b13dc23554338ade1662a18c54f0b3135662ff8d58a85f4f0c43b542d8a3e50ae29685d2a853016404254278032008404c400980320022a12c27b22d5508e2cf8888a843130c20b541f8f0e08c22e3d1b50b8d50761f693f8a83713840f8523d810648f42c354198cf61622a0bc5630b0d50563cd874f274d4f2e35d93caa82708d495c83aca82314b4134540f85aa08d2a06c037075e47bc041540ba37650263ee83aea80f00dc3f387df0e8e469c042832524614f3613193cd04c150163a293f88e7b1ef439e54038a4a172aa00c51b0a4a173a9ffd1a70b094ff608a82b4a7f74e143d0887ea7f3016c0425375807e05c49ba53f78a5a19329fac04327e74b1411a53f1813a03329f7c44110614fb63bb93eb8f0e45aa9f4d2c522d54b3601b83ed0f0a1f9443384390856158c1f6805b0efa1e143bf91bb0e8a469c41880850106161c10580e50bd64b3297dc60125f616229abcc510b0d45ce2cf877895af45cc65c935715ad4f762a082d327b94f9e2d08414a2e7123c8b984a7095e2b6a9f2c52508494f8e1e3851108d54f8640887eea7bf15049eed1db10492bce57984d715f14f6e01a8824a7b346e404253d7895e12d452a4a5994b227bc2548a60a7ab46e48b553d3867e48529cec107058e4e729e8c46d10261e129e7c57b00e6091a9e6c525003e091a9e5c547046e46d40f853c98aa6100c8e553c781324f1600f80d2a7871e1c11a53c182f602129dfc09f0f0a1d3c06753bd888e04429ddc56307814ee603483dca76f028c2d08416a76b027c06753b38ce618ca9d8c11d0c3e0ad29d7c5a70b954eb602483b8a75708bc9d2d3a501994ea63d4884aa74f027406753a58e961e029d1c3f1075d4e863398a34a73f02a4130539d82561be4412539b87da158c02d83c6a73300fc09586f904694e5e1f2856324614e56021935ca72715bc1ee53918c160434235538f849e1a2a9c6c2370c664e2e42f8782a71301248d153878c0218ca9c2c5df0be54e0e1c5869310854e06021872f07513d46021803f1ea1186630e8618a6ff1a4c361537d807e08ba9bdc5590ac14de637a84a0a5bb03b496e418382be060a98cd3190d794c6e41d87d90a0a078426352cb89b21a44385820925960dac98d537787de48c29bac085237208d29b9c059006e02148f783aaa6e306a435484d0a6df1c4c3218686a6db1c64939536b83224da6349833ea6cf1c2c26c8504a6cb1c648e652d3841e4b4a9b1c4e703814d863e58848a6bf1e1c3bb535d8a9a0eba362d20f0d8933ae25a84a919d548a62ee85f299c721943b64ca9995247d45f04ca9a3ea33dc2e28cc695cf2b9c87f867722c52b9e339867b22052b3e6548af9159e12ac5734ca9995248a46714aeb97c62ee425b8a90959b2bac566535b896612c453e5359a6b22f7c26d8b12a6b313642738b0a95d712cc5754ca18b821b12568c4d914fd2b365688ca1096a2b32568c4a709522b42575c4b1094a2baa8a9c19903a944b677d8887225a10e48a95357896a45ca53ac4a714e94d562e185bf17d5))) (q (q (ReplayFast.packedGroup 6 0x9d49d34e158b3a10bc26184108e571cac3f14e1398862ca426d8c409c0310b48c54dff880a4eb26acc2752845346e30a82b299ff010ca244c7d886e462a624c38103b1042e0858c4915de139c57a4c4989b6138457d4ad181da4b6a409c2091026141253bc4bb14b320643ef48798e2249d4409d27b0be91d8634b936126451d7e08b84788e6312bc6244727874a47c232cc2df046919462d384208bc31c5493945138d5206a41aa44c780e64a6a085ca7715a229e2075d2eb0b0d02fe1f7853f28310186024804f0ebe018405f8df11c5201240278df1021217fc017801701d6384c21384c108da20543b3810a877b4f5c52c40eb8092013c6f8802f01d508fe29e93b282171fa40da8e14817f01843af85ff005e087c2a5810b017e0b7c3a6823f051a144c1de826d0faa1df43c287832332202c3b2885f08da1fa431a8633035a06d438386910d86223c44287d90f924f4c263451385be17fc1da8049005e005c8cb949b0efa06d48de880b08da130421394731cd50ef6017810b0ebe152c05f82df043e17fc1de87d50f0a1e0c42f85130c650ef611f802f02161d7c2a580bf0e9a0b7c03085ff076e0134024804f002e17841de87650fd23894134834324990ef62a5878510ea18d435685d329025234729423f805e042c3af854b017e0b7c03085ff076e012400b823f04f609b41de85e184f60b7c2a585ff036a51e409685d30eca1ab443a86348a271d94409812b095e11aa1dece311c4a09a4199829f0f5621bc31a86ad0ba639d211fc54b05be087c2ff83bc82ab017c11f40bf82161d7c2a580610bfe0edc024804f005e005c05f8e7102aa09ec2e78e0282ab055411b40bf802e013c0248061017e042c3af854b0bfe00bc8b581558efa202c23684c1084e37fc2618e008217013c024806102121d7c08582d51bed042e2ff854b005e005c0278049021204346fa80bf046e1e0c42f83b70a9618d435685d31c061ad470040bf84ee09b46fc948d1be501863af8049009e00bc00c859b0216018408681091bea37c46ff80bf0efa46f411e8e00817f152c29680bf056e144a030c75f021614b42ff83b50092013c0178019002a01846f88dff043e152c04f81550efa02fc15b8e710a270b6c1598df9068637cc136916a82ab14942cd839d10161de438f846b091e0efca4a40bfa32e08dc701826d0b5237ca030c75f021601240178061059602fc0758e12817f1d7c03082cb0bfe00bc2a580bf232e055490640bf8ebe152c03082cb044a17fc05f83bd8faa21e40aac77d0f06202c42f846b095e18ca05fc02f0ebe01841658049002e09b405f94791ce902fe3af810b009200bc2d48e23295a3892030c3bd02aa152c16f804900c202fc085859b0bfe0ed4017839d102a21dc3bb846b0c6619c42898563077e08d4292877d0e3e027c73794311cd9144e1da80150a4a123c1ee82df021601240178e61295a398a1dec02f02aa152c16f93c282ab0124085859b0bfe384c0aa880f0ff2385411ec09f086250820aac04908da130c70a40bf843e088c70c85a91c0d0186085852d0bfe01240178019073a150c6ac8061043e144c7098e0d23ee03aa030c5430b3617fc1ce8061017e1de2030c061005e150c6ac810b0a5a012400c877d01d2384c7038e091c1a0d0c15982b701d752b470a40e984f61f5205fc061005e150c6ac810b0a4a17fc1da8049002a0e748de880b08da11ac24783dd01d202fc38f83bf28e6398205fc09f1c2638bc7258e231cc20b7ca4d8343077a02fc63e40e989ea46f41c591cf0d2e065c3e887d901d21c7c04f8e13098e0b7c0da949a81d305541df8e111cc20b7ca4d945d035e03ac0fa4061805e150c6ac859b0bfe0e74111827501d201843bc40e984ea088c2cd877d0faa03a2030c09d04464664917806104b1042e2cd85ff076a0124027802f002a0e742d385b30e4e0a340858df11c32381c084854304ea088c04e8d591c3a48bc12c80e900c21de2074c04910ae1d82030c39d10161c7c236846b02aa03a411e83bf239e1f2c030410b8e4e0a3400c802f009e012468d85b30b4e166c2ff839d043e152c32c94810212042c3be87831a0233fc7018df323321de442f827b112621cc91786350c66178434987070ca221243e5833e8e4f012402787270cb204340848df48cb3152c00a8019005e013c02483b51a3617fc2d385b329021e0c42f86330c6a1c1c3c08859043e166c1ce877d0ef2202c292846d08d613d4247869107ba523c13d88891c4a196410f809d10e61c7c1c785e102aa03a411e83bf0e621bc2a47ce271cce02741df871ea903465c11b8d0384da389a393c015003200bc0278049076a346c2d985a70b3617fc6828df11a0638647038e090212150c13a8223013a520419b8e1d04b21c9c42c876191123852393c1090bfe0e74407876110821c9c23587e902aa03a411e83bf035e527a70ec5250b360e743cd918510261cb4420846b091e0efc70e5481853e1eb4a324d1b9a3639c673882c9059637c2738cdf505be382268dc2b70a5a0acc1998d1b1be238a616b8e0a9c3b0f747084d1b8b66169c16f854b1c0637cc13d9465233238723afc049005e386c3af8e7d04f6151c68d8e1d8efa45aa68dc049005e013c70281091c361d7c73e85470e9a3954a548e710032005c8cc880b1a360adc1638e331c3a) (ReplayFast.packedGroup 6 0x265e4da84a5132d264e4d784ab1325563e1048ce6ab1b14742f44c6b8caa31aa640c19303223202ac5c4e909c23302abfc6fd0e021bdcabf5589814e02941015587809a0342ac2c11b068a0ab2ac1c5ad04c94c36147930cab0302c4101557fa48e091aabec0972ad555ee0fe831aaaf3121424686130c9955de1d2839f090555d600f83da9883138c26c8c40aae70e949b889be97db0c945f655718b5a098aab7c06502d555b62e085c3188d55ae0a08186aad3149c29685e8a9e70d44a798352aacf1f4419f447188e2127aab2c1fd0a71558e0fe8356aac30f2c24d555f80960522aaec5a30b99556e113822b0631556637e86f70db14c069b5836503224c02aabc56b0b3155562d185cea98f0f2caa345e78bce531a152c2a506a511d623a94dcaaa7127c24d816707b555461d283a10935553e11583a50c3e14daaa6c6f70dfe020e2cb868a80ab015404148cb918e232c29b493d927224f429b4933926224cc29b554b8d2e065c2624bd5aa962f8c2528bd4aa9712c42558bd0a007400c1f38ffaaa9311c490f554788e2126aaa2c15f24c9550e34881930d82224644881beaa8313d43b0553f818e2c1aa9ec4b514690c7e012802101e505a60b4831e8d8b139c998836b0d8954865f1832517451d861c68760a4a7494c282548180b64e6ca4080829ce339c4a90553b86f20e0c159528783ee13427aec0cb09ca3d723a0c15129c11c8e3a087229ebb08241b092869e673d747994ff587e60fb47fa55398ac64f7aa9bc043231554d6003816aaa670f2c2f45531895a2f52a97c569079154b621583b0aa57042423551c3806a53bc1f6805b238554a6426918702a9549e021803b1e0554960b4831caa3b00d401d8dee82ab15a40aa5517aa2e5452a8dc11b2a354fc601d8d6927e14c0e0c99303265d399ea8e8e6707c63972a8ec3f107d6449a738ce711c0a0b1c719546baa3a134a5e5cbcb082d07161a182f08387070c0f081c4a5d700fc8b5500788de4dc2673c4e7266247a40e2476b8e161daa63cd23125d60ea2512ccf515fa12a467349df98f228944ee832313bd28961928327144931e651e8a35064227ba617cac1146a30bc1928ab6958331e41938323158131e663c832115f93f26173946a9e67401c79982cb1f9154160cd81a5071132ee66684a719754036a82900d1ffa10a480a5523896a27b2a90ce711c35547e7348e7b07ca397aa8ec1a9033e0e22a8dc34505654f1600a93c4aa332a442538a8caa2f12d42578bd0aa2b2a545f184a917a9544e3a2879a80f3012c03c5511aa22383c1f18e10aa230fac1f88ff481b3029c0e580d8aa1f12c4544550d973616fc5c7550b822a0ac2a84c007029101e60e98078aa0f12d45865505aa0a3fe42178ff6aa0b10ac21a9008aa0300dca805503880201a4a515501810653fe8f78866a9fb44fc8ab842d1e4953ee22491dca9f301a41ed40eb81d60eb2a7bc12d29eb003c06754f381620992502c9f3140a0d9450b468d872e1a3203fc03500fd3c562a28f14a847150ca1153f38a7e4fca966c54525994e7601f939ca7f7177c9fd537585a64dd2650c70919414d8e10493628e730d8c39c476b86be1daaa6ac56b29a9531610794c4a967136ca59542580765092a52c03f2949380601e8e00a96314fca5840e9843e03a205fc565017d31f601e8c7ca9e30db495454ed8a9a53b2a74c27529d1533e0b294cea9df00d4a4154538086514a9b5c36526d54d3e1c0934e91070e5c4414881872e220241ec22310791f5610f87d4a4771c5c91d54ed80860eb2a75c19d06ad4ece29f93b2a50b013494254e9813a09662cf8258a9cf15249d1531d8cda4c72a72c56b0ada1c0aa22c2bb2889538e2a98560a9c3195418754df88de53760cf84d0a9b70b4c16b8e1aa9b301c41ec54d783fa07e40eb54d58b46153c29b54d38ae60f6aa68c06d0405533e121831c9ebb3d7416482c71f253d767ae82df216501fe9ea807e91c3186415948df91be238429b54cd9052203a4d9c9b309522712a65d4cb086a10ac88954cba21210bc88354c9984a038c53042e3851e0b8aa63c5e50a6d5316071918124e9530e2e087090be5111607285dd0889530610d871d239952fe0548268a97b1c4c34154bb84260e52a5cc6470d1152ce0c994b2a96f08240df54b5841e4d9aa59c209038152c61f2926aa95f136457053778cf64f0c9bb54ad8c2611e2a55c6150c991d8e01f8763046952a60e99248a94f182c8b954a585a608d2a15c55524161b4ca15549f86864e7aa4dc3430711525600083ae8e6f1cdc3c25357a6ae08d23a6c03f0e99523e0e992a48cb300fc32c548d807e04aa9f9c04307de4fcaa40c7470fe51cc6a4087311569520625384b5156551e62ab8560a8ab02a406a5173844614ec8b9544985620d5a2c1c5b70b05508e35a862c9e6b0e5c6ac8f35110550862ff8632a80f00940a453d78fce1d449f853d3822a05229e1d2eb075d4ece1f98866a5b70fcca0344658e3e11943bc529b96a6136c66448099012110a280c115056513ee27d850108b948362619446a3ef0cd490a51f18c2a045417482b28e5f0e5c441827b0076150439751cf8b5239d62aa86d30b9939ae91f94469cc31534a2a4e2f808a0262714d1bb101611ac2348511081e0f02712c5591bfd388e02f856907891ca640887289c3b)) (q (ReplayFast.packedGroup 6 0x161a0f3c7b90f92079a3dbc7b70f99490e1bc9242acdf198424d566d8c8a18ec29b566b8ade0f5a0d1c1a7034558d60229634acd315542e556678d4214dc20d84d2accb184430994dcacc7085c1ca56618ade4ee2b2fc6612351594e1d185552ca5068e0d1802ca59347ac96452a783524a9a350c6a10d4a14dab2ec46f1981596e2a48c7ca7c34f841e1523f8a9248fab2cc78729f5595eb1281b50ff620ac27656558f0e207ab29c5a70a6d59462378cb0ac9f00f4b1287f50759593627c84f50146168420c564b89f213d427b84f319ba0f2c66b561dac525874b1956498156464ab23c785105a13b2b22c84f1b351ade13c86b6a91713dc279948aac87167c94856418156012c06a563f81560352b1cd639075d1a369dd91bb0d1958f60d580d6ac770b7c9ed563994b212e2b12c4f909ea589291fc3af247e58de2ff84f509ee119aa66c4f509ee17fcb1994cd08cd58ce27a84f32c6558d6055802cac6313d427b85ff2c620ec2b19c6b509d558c691f8466ac5f13dc2798173097658844058816ac5b4f84b10562b90361fbab14c4f909ea167420853bb89f213dc9dd5627903612eab12c09f0825588e0da84ecac4313d427b810908d1587e209961da37a209ab0dc117005958668dd939aac2f016c1e140a1a332028412d81950e3d58562ab83b8ac27182c14e553f8b3a105a96dc56500b21f7496d9187266951de3318702a2cf02d4a3b4e1780e6385a801c01b004e03527fad167048d3cce064953e9da73a8c1648ed29c2338447fa90029c2f15ec1ed4e119c2e383c1f28e10977f2efc5c68627177939c673883eb1e654cce1a59332a71b152c9c6461b8c36185c3815611840a081c4f1560f8c22183c381560d840e0db406281c0a60f081c983560b8cbe197429b54bf8b5252fab04c71b2c0d1a0e3308682ac0f0e04a5d56058b16581220ec41d08a958162c891e0811339fc1658e96810f02240008086ac0715dc3815601a9ca1662abdd57b21d557fe34d86daa95b1234a568484abbb177cadc47a18bbe0a2c3d095b8ab93177c2f987a1051556e638695b8a75313e41c785e327520a2a0c0c15d03014d36113852b0a464d32ae1c13d03b1500e28d9402ab7709cc7f75303840e0db40629302aa93190c36e52dd87064b72aa3c21b25a14b7632586dc825f2b4496e88070f4d04a609780050251204e3888812888707a422153a380664e8aa92c54d2bb954662da95c8aa2f1a7cae144718cca11c23a0c3250e8154563329546a55f178c95754e7806e539aa7dc547284911d63508474a9a71994aa453d78cda54929a2c5ab29f50dfe1bf934488cb0e74232480989f220223d7c1510f5d48b6ad5922ca5371134a694cc3aa2a545ca8c49b384f63ec24d6d3d7075923a694d8cc291cb23944d988e891cb56ec47284af135956ee25a84a711bd3ece74a95ba9d7b3af413d82751f693af675e826f1d393a5674a8fb2a11740648458f209d2b09f413982791d293ece7d98e9b04de3aea7d9c27b1f6515ae2b585e8abfb0f2c98e55fb9fde3bcc1369076a71708c49c58636abf307f426855f789d657d641487e0a82715340219412abd757ac13582771d7957c6af895eea4fb1c4493e85f2abe709bc83655f19f6209d474c55ef9fc23ba4136906e9f6709d413e8fb2abab575413a827b1c0d57b61f983e722914f9e05193e6abd73ed41388e9c9bc309ac6f055e989fa51faaf3c2711c0d57962ab9554a58b153402192c4abc7152480d55e19cc24ae4a7651b9806a02048dc8236abbf15048b155dd8a8a14fc80c55db8a82151c2a6913aabb340f413790208c6b180431a55d78bfe18d203fc05900fd57566f0826f1bbd422e136908a9a0737bc6818e1881b7114c06d55d39ffa41ec135910caba305640c455cf80b60164759505180b6016482855cd84f64a429d5c09d04da4eaaae5c547046957262a291f2ab8f387c1378e0aab8b418c1378fd4ab870df41aa55c1a1fe09ec7ef55bf979212d454555bd9de609ec7f755bb9dea41e41368ff0ab7316042fa55b78326136ca5b4c6b8ca631aa9c0c54d270149ee93d85f0ab6b051417a55b382e63d9aad8c56527bd56be54a84b317794fc613693f0ab5b2d1425a8a70aa1f2bac25a950eab570e841cf840aaa671a440c984e10989224644886c2a33b4cc48ce8c56a50715cca9947b78f6e0b8a898c4e30a0944b61c5865506460a3c42587c10fa6079ea7081e7067d3bee0cf928c9093083c42448879df644b4443843b086e44c2424c0c709ca4a0a3e5c28f10921f2c9b555a980be0902ad3c14503b956960fc91ccab231d9c42a47bf8f4a1efa933cf67211e0b1c7e947018e0256449338246aaf739141f390e2aa5f0a84abd835287ab017ca97407587aa01d29ead3d50109531e37f94c70bcd307e2548c1eab4712d42578c1a877b05b41de55a1822e120aacfcfab23e21212acec3cd00e9566e0fc831cab3331441184ce187ca505a574c429086e3c4a185c151061528965128ce115d22bda670c4b5095e3382574c4a715d1565e2b983deab2b16fc90d55938c2a0ac29bac54726e95646037957eab1b56341f783f51c8d563688583f11ca12b3e98e8992959b1544aab49978a3656324c9cacd159d263e4cb89932b22129c4c74997932e271aac8c4b1132548b691685730815303e25884a7181d) (q (ReplayFast.packedGroup 6 0x5b4637d86d6ad7f038cb49c20f01f5124e24984c4a303083c489d1810a091b861b186e0920b2414b5f8912ad235a4cb4856cfa2fe20e428256cd841e49f29bfc5c126fd5b2e0fb8394ad935b0c06856c7ad8e271c38889cead8f1c3438789c2ad7314cc290839f074a1214b5c8482ad8b1704af756c384260e1492056bfad7e272ab60c02b073e00741d284850906191c0a456bf89b626fa6f0cde51bc2377a80bd0171f960afc7ee4ed39da63c7a482c90509c2139c4dc49059212136448256bd82be1272b5dc2a105dd5ae60a2864cab57165cad556b784324d92b5ac6612aa15ace1b2937ead631c5428356af8c8655dab56c3a3074a5222b55c1fd03f20762b54d179223641d41378feca2f35aa48bc9014ad5309ac13c9086a5a7095496956a7833e4c52969d2d325662b42624c21318915a962df927c838b071417a56a38aaa173ab50c15f03090b1616282db2d210b16b508f3d058a3caab50c2c305ba3f42b4fc44728fd5a760ae969b863a15dc33693b8ad332eb40a98ba2ad2f082426d9252a437139c104921aad0f168c2d28702a7d315349f456278cc64dbaadfd5bf17894fde28e93f6abb70b4c9e85525abb654947fe853b1ff5190631c86410a6d4fa602193e8aa471c6c95d54938dea127a600c321180152360b1849ea8c71c5ca31547d84ca0984a3dc5b106a550660e9955ea82b027c06653f5aa46297a075c53f0aca03aa9f7cfdf0ce63f8a309c6132ca505be0b7810329194f462a693f49acb3eac6b253c182be46e6330849e9047064c41150bd8412136c28250b98b86139493e47b38c020afc3d941698cda05a285ad41528c9060610b8180a163440cb438eeaa1531594a0c4fb982f64fe27afc05927813ccea49939a9c6315ec6b28246802310e4008843b21511dee7998a068b67111c70b4583816a16cc1324517ac4e1fba212c5270a3e1662040c4c122cd004621d84250022145c21d80811ebd145e8e585532179004628b808108763d7c1f4853b090211f485f801121711096040843b1ebe100c1f085170876120485f90bd0a86004423e90b8802312442b183990ce617fc2128011001a0f1c3f791bb2342217c426877b0b0618b228bc43308765a5c85a90b1076f516422383b9002a005c9f283da810310ec2198081002e0edcb4b93d1077110962ff85630a861244339846b101a202c8d3886f28f90ede040801708760edc85f855908f60ee4212851721710ede21d8543076e10942a98fcb217a0b7c07485630f061dfc42f91a707d219cca3d43b78876020421990b5016a416c13a805b1f9605cc1f591b8810310cc21d83b70a4a38c4040847b216a42fc2d9817320b609d47dc90b100b60fac7e591b98a8646e27dcc3f727de3ee2040c081087642e2040ce31076e147429284330876145c1dc8015010242c41ed8447216902060b98109073a00e402d83eb0101145e0b98109073a00e41f083f72162016c040c4912d32145c28883c70fe61d9c3a38013024e02ec040569982e6042401c805b092211acb4c8814a7df00549f0c44707b538c621d83b70a3a10966ff8e30876f10ec1db8dff1c6210ec21993e1216a42e4212847b217e111c2a190b102e60fac02d8fcb04f646e616f80e923721e14063876502514f861db84330876042485a8427084a37fc2608441088e38c4858847780b60fac24893e108d10ede21d8559217e0e7c1db852308ee00b402983b30aa610cc21d8fcb01d21df48dd90b5217a4f4421283e927dd4f4685a9459216111de2ac84330876040423b8433087642d47e590bf2172109c2ff80e909824f4223bc477084e42d2b4cc7670e8e049c0638080ad2f0fdc8585405a80a1e12b4ac44128d151eea3d8636ad270b2416d82df1eb15a46b4882c705b24292b48cf8705823d9239ec1510e7a1d02b47c207018e4b3a8dfc5df237e481a8c7c2730b92463c90a41c183220d940e056638e36598a411c20909b647fc41184c4a427484c326561b813e06e421880cea5bf0a3c84744ff89fe4b7aa4cc61905690d161a282b4a923152ca48474d8a9a31f20f1c1090e9a0b64286949881ff011cb0d40f981f2078c07f568d871a05443ae527781ca49dc22242a58d460a92b45c36924fd5a2693d9274ad0f09d4838415386be054ab42c71b2975076e0cf92c103b259040ed558184c202b4ac052bb8cc61a2a46ec2072575236e46e88db0059584e0869612ad07150411856818b4e109ab3fc58d0b2614daa9ad535040559f6753826b1d8d59ee13e8e98acf315342a090deabc714fcaf15677a6aa2f9c2e28cfaaceb14c429185caace7146c1ee56718a4a14742cc55918cc64a8aa17c097030d3af675e907b1ffa09b4781512d888e540a628c5470b8e53ea43dc5650b0d1ee62cf85c88f67159417c8589109a461c3d58241001a0a722afc223013a1c7a236c49127350cf60549192861b152ca1795d685c3153c2e641e78bfe11b20cac54129de3144a2f415386460a3c32a86930e0e189c0f387b310f6221417182e10cfa1afc29d81530f9a4dac19f833d03d60654137912d0bd6157c01f916b0f0a1dfc3b291a7024e12dc2c341538c4e1a4c383828f0646079c44286bf0d82195443d867d0a761ecc17182e1007e047c3de830d0e8253842b2814b03de054c89685eb0f7253048088af68f73139c25881272b22) (ReplayFast.packedGroup 6 0x25540d5802900360adc1938125029226161158f5705923cb24c0c94712aa25344ab81ab0ee225141158027044e08a400d923b1282493c4a1891706460a3c7e1905504da03447654947929a255ca60894f0c424dbc34486611292165c2528946929b1dc44a289851302233c102898f023e245c4a6818d0ede223c4c68952931f18843b889450456089c3d682f112862504190828f024a3d5a4c0c9850d5a18844c0498d8e124dfa4c0d6630ee206ac1c4822b13012616310822b12aa189c4a08891119e26060a082f0912322444a6c4e71299224610289550e0e1dc44a28693032208ac178811f122e22442e089528ee308ac114877106ea00aa3b8c22b045200ac4a08771129b53044a7477186f2255c1158229081e23cc487894d130a188431389550ee226024c2c37912ae08ac114840f11e6243c965894c8ee31f043b8822b044e08a438d96d50f5a1a1c1a889430c9e19844b9835912922504adb815726592606487894d0e16136c104883f0a09243e0d4890e92f708540eb49738df61bd41ba96cb06a525c61bb851292d3120423e915a85370904288829a92c70d4c1a785b100f5257e84b86732135257605592a492a332ac5a284e11949252e2b285410b1124b601b8f14921f08ac11486a906ad242623793c081ff007410080ef01e2062407f818483c706cc0f14905920a391c1f6910a920b0f9c1f28e50920315241d748fd841e4b3a477c3ed21ad23ae1c182ee91cf38e41f28e4091c70f9c1f990e691bf571c72148d9abaa340a3e1c7c30efd234e38d839503f222fc465c24b257522fe331831c8f970ddca5d4769806e53fa3b0d1751dc91c8e37d86d88cb744dc7808431225d14cea7e8f17226610cc782452f9dda10a47774529a996445c8868429223514863918084892746dca2f448984021152221c21706f24902207c3772dc10e9682d82c921110e8e31396e28743201c3ec840f08864a5a1cfc37b261d06361b2925480570d3c1a881f70de60e5200ec02b073e00741d083a5031a554424e94510dea07e4241848507460524175839487470634b5a96c32d710636465818d0a425adc4e1818d11961484b5b96af139612244b18f0711a6242446f84f70a6600ac1d183a51dfa1c2424992a7099a2614159868f24b225cc32d87ca8927063446585212d6e5abc4e587091dfa234c484848912c60dac1d2839f0906188478388df09ee24144dc81930d22488444788850fb2124c4214521919614841cf83a502821212290c18d1196148446c89628a43237c2948653031a13dc46585330a420e7c1d2848311b219344c796ad012e26e44e196c71dfa085c392924112e60d641bc8761130914a60c688cb11b2271a0c6c8df11a6232c29985210a5e0e7c29483a5094e06344878483090a047c0a08a350c9a5ab44de876906ce24f23b4c4db2b6e479c41a89cf24ea22fa362d53b2481063646f84a511a6232c0c6912311f906364658f0f031a0e941cf84830c42121408f86c509b6064ca5b91e7106a5abc10491ff13a51b1626d82090e16550a0c6c8d3119655dc362818d0e16598c321957307110636362864303191b1624488ca831b188446f84a511960e7c1d28485023e1b140c684e722462662362c20911be26fc4af8ce70d8a02e42da8ef9133d063608f862107460e949539315099a47c40c6868f24b252dc3b4876f0f92223c3608969131a4c844bd48df91a6232c1cf83a3074a240424184850c42047c0a0895d11b226bc10488df0c8626dc273870b06d6550c4d592a7130247c49809259051e25c246fc8d31202232c46c89af04120e941cf84850282257408f84830a6614844da864d0e1e5ab44d5819309b6494c1b3892c91b30e941cf84850282120c299852104324d94968864c91a7232c1cf83a5027a1212465c8cb11a653044d748d391a65b04a6088e691a7234c47385e12d71234eb5385330a4214bc1cf8529074a4db44dc84830c42190c4e5895104261a448a1835906ee24cc4c28255032e0d043e4888511a61c244e148d39372272c34886c12db2268a465c39f074a140c24188df095223acb6086432d4e23bc47184d90e161a4431085330a4214bc29482132286234c1ac83770d82232c9a388d891bf0e941cf84830c4214cc290852f0a52237c25a89b52d82190cb5389b71356136438586911296084c8a1835906ee1b044968981268f221412a934691cf239c25789c691d7129c25488eaa25707f40c25123812e56aa78cc5970d1112261cf83a509113c3e1ac96629e0f0e3c4a84efd8bbe254277cc39f07420e947878f07224610cc77c8efc9e1f0e841d28f0f225610b478c84911e153be62488ef8a2470e7c1d083a3074a448a783c43908563c1a787c39f07420e9489a8491224d3c1e1d083a3074a3c1c2488f0ea29f050417651438e360e52895c3a107460e948a78491228512263238488a24744ac2489122adcf031ca6256e58cc61a1ab71cfe320e209b477548e391c612a44dc545187420e94b5e520d80861534214945124191eb63318318853f043419a829f0f5a4852700d1bd0fba3802244c14109115b860ce834eadbf153470040f78386081c07b56dd80261ffc20c4cff8a9a33fab6dc749237a08f2b6cc9cb09ba26e296dd2db27655b5e16a93d0a9ff53fc04256d58df61bcc34356d389864edaad4c5692b51))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e3cb85f3045608a41a7925106b60d3c11588ea8be7191c49884f311e208241158229069e494449181910f1a0b8c1c782270be63ea47e28287050a24d43888307129224822f9c64711e21e34013801b01a20b8c45380e3126213cc104822b04520d3c92889230322095c3568227126a1c444a488491242230c2f995c92056151c14792928be72524490834f0e2e1c4417185df01c613cc115822924a2248c1c783070be60bfc84745f38e2213cc39d81f510c21f442f9833f0b6a1a3c36d48c385c6038c1c7822b044e3abc76683051731191e3c6822b04520d3c92882e3004e089c00d825511f2260c32388c304da09bc06888af1d5e038c14389870e224c1a461c64705c60954013801b01a208ac114834f24a223cc74d4647845608a41a7925105c6095447c820906b609c4139864713121c3c45792cf130d1e36461834f05c6229c4788931126a481c2ef87110f4e47ac41d8861217a17cc49785b50d3a1e32476c2c90c024e32461c22b04520d3c92888c3130608ac114834f24a20b8c013801b01a222bc74a88cf130d23ae32582ee918708a417180270036034474a88c3120e229448588cf8bbe1c4462f9206918708ac113822906c2408c82b8ebb018a252445682f9051e2534455489d92d60d7c4c44309861207d21a0c33f113a0d02454c2112b85103e26c91cd120d0d7e11582270f590d4648e893902a6248a1a7c2e30456148c2988229129222a41a7897506a2103c4b585cd124217041b1825520f10d46454834f129223dc29180270a6208a400d85cd01a224841b68fb2869f08ac1a782ed0c8e051446787971152148c01385310452006c2e680d106a23ecc1b688c311d50d4649c88c7096a24c21a7c8a9069e0d444b2434f8a6a08ac0148523004e14c4114801b22d2193438d966329760e540a481f7069e1734068835f1f66499c19088c686a30b8c1158229115623b43798351129f256c39c891c91db1e5c4b094bb11ea53c448e48a991da14d411585231152233c326916912cd25261158227128b0c6418b89438dea25060fc8394915323b43cb88a9139123b61158029044e08a400d871b2cc6191ca5d83950f5a23b44b38911029207dc4bc8125069e0c841af8f66922f084c5fc48f391f20314457489d84ae2272475c22b04520db41b18983081e241a472c2172481233e115914e8c8f08ac32348c3918612d448648a991da12d44ea435b91520d6c491836711f10d6e1ad835d11e122a648e895b06c223d21afc35f123a256c1b1896686bf22a41af8369124522a649f835b13152246115822702d214d429185310a56493c3d688e4910b190c344487d9e760af47e747bb80ee1ed62be82508673089c33e430786720c1418391b28c8f191c1774771845608a4a754741a612249a33ec59704a10b8e171891685e71c7493942e39292250c44288cf05e6009c2988227045222a44aa8655064a253c171894107060e0444889570e0e1d0443e867d0afa094473a8953266e5b123a0c94f05c625041c189570ee2251434988eb05e621b44c642e3929e25244a18885119e22a44aa832511d60bcc3b88945051e054c3a089570f760e143da88f3024a0b8a4a7c9491286221446788a912aa0c944758771128a08ac4a692df1281253611585230a6208a41778fd320c2192c13785cd21a522a64a4894311d608ac013822700361c6c454894d297623cc06880c51d5e3b6c17c8ecc929b22a411389531292250c44288cf0456148c0138531003625341908941070658244ab85cd11e603442e080c51d6a0be476b494d9292250c3b889450456253c4a0828f129a3f0a4a7c9530a46009c298822900360e0cb0489570b9a0344b624891910a233c47583830702255c44888f292932214467822b044e05a44a487ad095e2552442c22b044e22149278942910b085c47582f30ee225144428981128248ec4c7895711e6245c34981911152253c3b7888f131b254c35fc7090b821afa4a7c0c526c64d944a74981910a598c3b88945051e0bcc11580270a6208a400d891712a625347e88faf1cea3f3c2e0827512ae5b2474b494d92a6245c179822b0a46009c298822900362534169898d1302173473a96c320be03441368ed8931b245c1158027045209bc2e0827b1e96255c75b96c325492606115802704523d8c82e826d291e3b5a4a6c22b0a6208a484d90551cea09bc84c488591d60bcc3b889450a6a08ac1148955110a250414783232136423c82a8fc32416253484c4885931e23cc3b889452476255c349895512a61c3447582f30a4614c411389170b9a170435f88850f924dac4c08fad05f23f824c0c8eb12aa254c38682f30ee2251491d89570d26245c2e086bf110a1f2429185310b9a263c4c68980931f08ac09d838105d9263648b8771128a009c113801b11e64dac62b82f904da034475a4981804e08a486995ef07024cdcab5494d84de245a475c3590ee22514115894d12820bbc176864b12ae0d944c642f391d60d643108771128a08ac4c0894105e6245c1b0898d828a23ca4c0c8eb129b1dc44a2835b122d23ae4a6894111d6255c31389550ee2251411585230a62089c3d68943051e245c4a985cd0b82426416a8fce91d723acb6188f2929b23ac47986210456251e1c0814505e523ae310822b129a255c4a388eb1281251e4c088cf128e) (ReplayFast.packedGroup 6 0x8ac013822900360e8c84d8fe32dc60b1c06881d31eed0e8e1718023069e054412a83930a46009c298801b0c4e05dc0cb80d11d32266447983790b99065e1a787cb070a262a0bbc02302a20d3c1158027003609b416482df1d9640044c24151845608a482a8fb1059241c203fc34f06b20b8c1c7822b044e08a445d85df02a222f4386807f116e13d40bb88ad06320c5c32786fb03fa0d5c4578697032e229c9b092bc82ef01fc45b88bb02a222f438682e30bbe008c1a78359004e08a400d83230caa550445788a706ee0de406883a3118101fe0a888bd121e22bc115822700fe228c0bb88ad02d212bc45a407f80460b8c1158227045205b492788ad06460a3c84d905520523f0c4af862904aa093c03f8e2a82a30d7c4568151121e22bc0bb833906175adc2304177851e0b8c115822911460c8482a8255114d054645b840f09ea0d7c4568023069e0d64171838f045608a4b6a86890ee2093c457828f2646065c3e687d10f7a4afc451832102a20c2c7159055050a05dc0fa440f916e0d7c45688bb0046103c1278813114a5b543db48a5914a008c15b80290036228c0a48125130a3dda3dbc34f06b20b8c1158227045205b4908818706ae047c457828f0f6e38ac82a90291f8609542a5807e902722dc1af88ad05c6177c01182b7069e0d6411582290642228c1c996d524221a1c1ab864f071222bcb5895410e2222e2207c0230d110d461a7838506ee0d42011c2b7069e14d4291840f0c9a0e14207821b05c6008c22b88b10bbe204c45988a511723bbc453481391fe24344e289a709ca204a47fc70d120e0b8c07185df121623fc34788f092171c3448382e301c6177c48589a10d1e24c2485c2e31026139426d899d121e25fc46e892690270b8c07185df044e3c543dd8812916322ec4e6890b040e0b8c07189c10e1e22c4282883922fe47b4b4948b19382242c27289a480470adc2918535081e19341a7802300360de49a6807701325ac445889cd132a12c44e048b185c63abc458892512fa237447d4eaf9d5e22f425888b89d5f0b8c2ef85350a4614c429580e3120e3abc4c4893d11ba2432483c20f040e241a895c211251a04f4895514fa3ca19849c75133a38e24d24e4c7110be9103e20788dba9821182207c40f0c86148c19c85970a620d3c73a82270e36400c1c8825124461a2c33089c911b637fc01480270a6244cc443847f29ba109a899c1d7033e52b24e4c2b7069e00a400d81490712243c20294ac881f53044d094c1138222e432182e313924d0420749bb81c63c52497c22b1e7a240e7b282bb1eed086e10d850308b9218e27296e6892b11bc24e421b937624bc24a821b081f0d3c17189c9120e0ddc8a78930843726ec24a892f0e3a49cc48887090e3a086c1a7835905c623c439c85c1112e23e4431890f10da240c207932e937724bc1a783852982241a4d8d15b114d24be49794c1117124be24a892f22660b8c46e94c1130526a61bc893e925f24bc4d494c1139126a61bc834e925f125448782e30bbe24bc0719309226524be384834f06b20b8c45b88a70d2213842e09236900f479cb0645e39246243c4974351927e0d444904495a98222ec900890b05c626a42f184f913820d3c1c7920b13a21c2c1bb8935130e1a4c12a8ad10f4e1e9441d88070de252d4957864f092a26ec1dd93531361482e1c2834ea40322eca6089c1135248044e8834f05c60de449a8987018a4b4a900d33f23db031449a51e184aa0de44c34ec785c608a44d2898713a2171406482551d8d471e12a8986a2870d3c1718377070a450c460915b8e7222ba8a1c34f070a0ddc1719143041e53044e4914f8e72260a8a1c2e318764adc3ac898b10d2225a899d4c11261448e03894d0a237138498151178e224a3a873c0c7238d42e627191fea113316c0eb47b78f6e4c8a83ccff305963f120edc213070a076a82dc4652811415e078802c9153067c4544f1788de55949324f15841e4802787d6c30ba1199624d931d0cca0ac2783c0ab009a035277ec04327b251321d0c4dd0bba0e8277cc7090b7e4cba777c20921713b5e8e681f924c93aee27196a49d5f49e4adc4eab8066510a320c5732c05007600e86409d270074b3f4e31803a59b2681c01d2c69339e00e96668d43007435041a3803a068a62dc01d18b5317e00e960497f30074b054b99803a4ac24eac01d2ba1274e00e94c68bcf00742f349cf803a535209cc01d0271272e00e9338938f007497449c3803a47b20c5c01d031526fe00e91e082b700740ad4159803a05622eac01d0ba900b600e802c8a6f007429b49bd89ba17742df87090d220e8444786bc8e631cc451a408981123aa24dcc01d0d7216c4b3649b78a2a22224cdc03f11d9236e0148023004e006c46d84a9133526d62738878935f09bc13d8eaa93470d3c4b5897506f2268a4d5ce9304ea3e8a4d1c5c112f1267e813826d1d69266611495f0931f19c4a87498d8e124ab2162c359058926060398e3092c310b4b2749578d3a1b521a2c11b0689255601d949092a71534af1494d8a8252924a4c0a926650ede1fb83b691fb082492947af89c2550a112c2250f5d23ae01d93aa91870fb4a4047018aea1c023c6c0f12b390d6e171895b04aa24721a7c35b2d860d3a347c0c90b8621aa323c71111f90ce604b83388be700a400d96b10291)) (q (ReplayFast.packedGroup 6 0x5a633281630939054633983ef07521f8c3ef885f234e227a068c1a90d52144c1a9858303be4a9a013cc4118861374627402380460d3c0a8802711820e0c455402782a2008c171838f069e08ac01382270452006c0718169123a259c1bc838506b6256c47a80d10322081c06281971d6e34940fa8eb902960bec18b895882d30d3c1c18151069e05a410381ee82d305441a7816906ea262a0b4c151127e0d3c0b4819103df0e04488416985c60954071834f06b2065c0b486e9262627420b4c2e3071e08ac11381f5029605a418b897882d3089c114816905f60c14810419785c609541a783590f4e1f440bbc2890dce4af20b4c34f06b20b8c1c7822b044e08a419d901f0fa207d417f905482a3054435681690046259429185310b960d3c49a900306ea3b1a0b4c023069e0b8c0bb8169032e0e044a7419786ee0d3a0b4c023069e23d41ba816882ef0b8c2ef80e326821d020b4c2e311e21ce447c4151869e0d6417188b31176177c90288b7121e26c2044c0c5267501fe74c8eeb05923b2a011c19700460d3c171807f0112054449a91e10671022603f819700460d3c17183930f9644cc0a8407f82d2065c011834f04560e4c03f87cb070a022484d8fe306be0b1c327892e8113065c11580890c9e261416582df1f85022629185310b9a008c0cb815102d20b8c115821d044e0c244908923114224fc14782570c4a18ac7e18ecb2052426411d935f29f501fe1a782e30bbe05a40cb807f0046009c00d80d101120ce41bc835f03de248c47981771d3107be0a882e304560874113825504ae0c0449088a111e2083c14781911f863b2c81481ef0076152c11d869527d90d7e115822921365b8c490828f12450ce6013801b01a2008c0cb8151056e0d3c29185310b9a0e2419983391fc6440c775946523f653ea19cc2b7069e0e2419985230a621734013801b01a205a40cb83090bc62482044c027003603440b481970046148c29882290e221c2418080890b9a24fc858830982ee2662044c0270036034401182b7069e08ac11483791246260c47996e302ee17cc044430182a20adc1a782e304560ccc12a8389124224c414785f321363f0c13fc2df1ead07be17180e3069e0d641c7833f0f9a1f443e787d30f7a1e9443f827f03de1bb4187427f8612212a10dc7090b7e4e120f5c749274d05a617b819702d2008c17185350456148c29882270a5608a41af893d02a20c6418b82550df607f41ab889c832f05a429a822b0a4614c4113852b0452065c17b87ad06320c5c4e686fb03fa0d5c44e893d200609fa0cbc169069e148c01385310036065c190892103d622741bb837901a2173410d41eb832e0c84490897502da008c15b834f05c608ac114825504fe18a403c82bf05ae3d2a0cbc16900460b8c1158229032e0ce420781eb126a0c044ba440f85c608ac11488c70602235219cc2e30a6a08ac29185310a5608a44bb893d06030a3c12a862905aa3eba0f5c02303d615f434441eb8672065c199807f00460adc1a78027003607ac180838501a209fc492840f049e1a22207c34f070a103c2f98186881f14d429185310a5624cc25291e5125509fe03f8023069e0d6417182550436481c31485b50f460b5413f4301856e0d3c2918531071217343b8893e83d70b8c2ef8709060221848f5920704aa248414781ea86031c248ec82e283d71a4c1a7835905c647ac3e4887f067e0c040f59382832f065c20785e382d20b8c03f80e300460d3c1c78939126a248c2f183930bbe0ddc1bc84f511e224fc10381930e121a44982892b0f5f1984343440f869e148c2988393081e1f2c1c289870b9a1dc610d80b92285103e171816900fe0d3c29180270a62006c068821b0b6a17341bc8989130e235c47988f92d6e081c4c18711259d086e115822904360b5415f8e9707473ebc13a8fce8437008c314821b04da0d4613a901c8437008c11587711db1065e0b4807f00460d3c29180270a62006c44e821b0746268c1bb8379032e03442e68f24843701fc11582d5057e0b5c795864f1d2e24840cbc34f018a0ddc47b416980fe0d3c171822b045205a4191832707260e8c10d862705aa0afc16b8faf1e560954327840f032e3a5c06288f6843705a419183270746008c171862904aa103c4ba821b06460c9c46a822704a20d4404b858112d9103e115822704520c6492783170df6558c46b421b804605a4314832706460d3c171822b0a62089c1d1825504360b841bc896b249e235a10dc16906460c9c33883a30a56148c2cc80230c5201fc10d822b081e1dc47e8826f21891dc601182bd05763cf43278ea88c5308ac114905f05763f02207c0c908ae22444b743a38456089c490924f118d0d4611590c30576406a0b4c3a3004608ac291853102a205a43138629081e0b7c4c2864f0b9e0d42327c34f004e006c800440f82d20d3c115802700363f0c1658985081e400474c440f82d218a431383a30a4614c420785cf1fc1103e1158fc3044e3e9c0118151043611048c8840f1fb2215c8cc918728ca0a3cad484471fad103e6ac8fdc86a30b2484c8ecb0022590ca7d416980460e8c03f822b21363f8c1638f77056e08ac0148227003605a40a4924f069e0d6449a892111e21c3414782071246178c3d789a882d319c4115822706a205a492788c7095e24aa1d1c023069e) (q (ReplayFast.packedGroup 6 0x16c4131526b9dca09ec7ee52639bc6382c13d8e42a4b309dc774525584f209ec76d5253946a2ac425a8c42a48f09ec870523d8ab20ee291bcea504ea3ef275bc2611d6e235a4d9d5ef246e09d44d952379d3209bc75c520182be19ba450d1230c8248041a488a0a41715b4337520184c609842929574a3f718741774fc98d9616942e94df38cc205aa6eec17502f637ca600cddd1f912a6e1908c74932b265454d832718012a6e54d8aa8a3df0094130447388e612728f6c54f22b547862a785cea3b32a94ad18c24a3931c3c3838cf6a38f15242a6951920393c462a886c911811a8e1ab86a31e21466e2a888bb0c9929be537832314d9464637f86f70d0d463e09b802c9ad335a446b515b91e6173254dc3231535448e2d89122a2872bdc0928b6a89174ec4245436f86de02a41bb82609e2b074478a51338aaa4fdc2e64eb7803e3ada891c34b04c535966b2878aa20b031459749118e362442858c3cb1d3d41fe45588b8a0f307ec92f85251171410e3358702a03f1bec1a3831a85973f8c7e182cb1e59403e028802c9d8f3f847638f74a00b1c4c45b50038012557a0b4c1df02d140062d286a30a6d13fe27f86690a6d2ca62738b28985b2ad41928c2c85570aac1ab8f118d4e14da701c17b02ea380a6eecf1102ea37727facee91dc210bc7724fc99e22378a7dbc6731dcd19ae33586670a6d1d261de87489d67159475941a38346134a793c2690a5a0ad278ad43901aa05ac45e4eef8b5e1c0a763c2c721313afe2d485369d6f00940b54eaf82ea39fa74fd4c108b935a61a48202998b1b2c368870297db05ec5f6449980e21262655c3ef218d31e663c867b0cee447a0eac21103a9328e33a910e95b32b6488583e922092b661f183ef222127e606580c913f124164828ad9220931e686a867321a11ece33a853d0f653106054896304c126e64dc8ef297db05d46fc4bd5ab6638d230cc619062623cc29b4bcb83fe07ec0ec46858df61bcc3424b6985a64e625aac04d28a92d3e0b5820295c715948214ad9a2220fcc7244ad3842246c2525d0d505be3d9a4f3c5572759274636688ba939b115422e49c78aae173a4e2c0590aca48f24e0c2d71fe526e633a8ef6936322f406a49a99156091a4d3cc5b0405269608a802c9347268c753853b1d49268e2a085471e4126764df86d4913f227c718499982b2403a4caca3517da2a624c5c47b0939097e153825f005926260d184d0930f02dc01649858d4213324c1c0390eca1d3ca7b48bf917e0c742b685988cb3152c32c450b8986142c286823d2336119a4bec03b1ad225f24bfc5d5093925f601d941492f358ac25c4977903612e242bc27b10ad25d6330955292e738c4452496f8b3a2f2a059c0b3015e1fc24b6c619056125964b2896d1e1609b483f496d84de09ec75f496b8b3e463a36fc09f036a00e406786df0251210635084d28a333eac2fb872683cf150c2ce839b098617fc42085190ff220440f349679d323f740da8f2c92cb3a7c80282751f6d257e7dd8ea304ea40524adcbd5177a2edc2538bb892b3139c26c8b42929f06940d0802c92831a1c32e82b0893312649734933809605f40bf88bd1266034c0e388ae927f0574101493d81de117a49cd69120f23cba171c2a106ea0b8a49ac3431f5524ce01188bd009604e406949318a9a54da497c06f00d6080a495c05b07da05c40198084924f15249354925838e080a491c4292da523d602388f492431a7c1bc86d8923b02c410149118cc61a12487c213033a0ddc0ea490d8406316c47a490b8cc21a2a483c3ff094123fe1bc8c3691f323e40bd81731e5923e670581751be113ee27d91228c8313ec32048f789f626e247ac4fb2a1123ce27d968691c313eca9a48d789f6560246ac4fb2931231e27d88e0918313ecb0048bd89f6562230dc4fb0c3522ee27d960e917313ec7fa48b789f651da3f8c4fb0fe122d627d94e48c3313ec30c48b389f64d42458c4fb138d22be27d91c8915b13ec79348ab89f6491a35cc4fb0d71229e27d8ae2800f13ec003470389f61c0a101c4fb040522965fc8686914713ec0e39508914313ec89183da913f13ec2d689b886b72da41ad41ad807600e47964105820a06b4096489d8a7e0eba448c6151f91215e8cb803b2749204e2b487788fa31dfc8d394168f9f064cb4b47cd89220f0a3dbc4a714691eb61f093d08f4b00d49ae91ef0ee11e8e13d843927011e4e1f893e88ee300d4a1447638f260eba3a4c9eb13ce129c4f74741802a4c2a395c047012e4f4a376c727090507be17281ee8dd30fcc9e846a9806a0c32332c26f0f7114d62a682d30a69193e02381488c6b041c0da87628a5732ac2958ad28c5714fc63c43ab808204b490483aa8c53163c29b4625892247122f9cb93172a13645cd41e7aa7e003c0f345e38a960b2431a45cb8f0e512a29ad53725725132295c4a90966328a291d44d0a9a4ae4a9b429f8c160a7a249c54924c654da14fc26b053d103e0a28c4887630314525435fa95e2b621adc33b16aa13645a7433b89b6139c6624339804e311a184c52d0a3e173a182c7451d550c0600a943684af016c12b42ff8c86492a171c9732a5e0c6c3798940851f3c94136908c84af12440b981090976205c8dd880b27c508762d096db2c3507be08a94188353124c9cd41978a9210d435a872b0761) (ReplayFast.packedGroup 6 0x415a46ac11911a91c8e37a8722930f57a432843cd88ba0f342278447130d1b664df86d8aa1306cc78d54ff92a6152c2a0913ca9fb3fb49f49108a20f10c421b9106a9ab1bd4a6a54f7a26e3c6c2169150a9d7009c62c54e5833e133a919c1dd24661402a6fc0c701f15366744842d1ef9535637d86ff09fd53463208536a9973fb479781b51d3516be2d791dca98f07344d84a85950a0c841938ba4a2532e3c5e4832715151a86a8f95ed22520fb489e44d58d421352a5bca11018e2c32a57ca4d018a2d42791c6770cf63c8aa2bc0e30113083c044522b999212ac65c5227937e1b5a48ec0ad123947ee92f8d689bdb22f495249f9822a231a3bdc77b245523be1eb83d90a4a515a473c8e71bda0fbc6f348e787e20fd478048e391de238c473477b93f21dea78ace4507e2438a713c02101e60462703c0d701aa007c78a4ae38ac62b8a0b3ce071c4d01d60b38074952b47ec9fe4a85950a2a541918a8294df489c0628a6e81e30b6c871407581e201d2a3ac4e3259523be86f88ef1c6d5146a289475086e10e487d54759dd210d477252e9a95e51d421a92e8a96b04d40e384fb005952be87090fb085243c2a4cc361190d52461b6836316754e962708ceea55f57148705259a1ba504c7ee4b01a4b24e949574aed95da2bec2538b0086fb0df417a548d8c7a192429b5481856a4ec4a465477886a3f72a3ad0dd085e4362069c8bd01a5514687090dd08763b722e3c5470b8e08daa24ce4505be37daa21cfc7057e3ffa70dce1b05aa0afc7044e1b9c660aec70d5437a1223f5416490e2a7fb0bbc9fe82f4a853431c9c08fd286630cc43e18234a82f035c2f0c5e10ba14f96ae08ee69c2f385c9f25415a7d2431a916d22d2829395e1fa8e56a82b3f042054ed3809e275224cc49908a90e96769901704da0e92a04c56f08a923de11488f6a7db0e4c8918702a43b07ec90e52e7a5ce0e229f2d3d707ae53642bb831c9287126c4a1849ca7c749040fb95169f831c0c320866e8cd719ac18c43519d520d447e053a584e609e47d8528f8da617422d8c5ad0b621ae292cd28f1fc11db63b693a524b23f829e6c1d301ad45ee1c9839122464f34ab8917b0e060c546b452ef84e23ec292ac119056925de3f1867312ed1dbe1378f4c8edb4e9492a967a8c6f33e42578ce483870db438485c1019613a40e1876d0ede219444792ef0bdd18c631b850d0c61446e2e087092235463e0a3918e9f6f3edc775527b84c626ca8ffd27b23fd4f661b485c10d7e480c2f853ab9c7e1ad47215339a67212b2525ca4b1fa54ea608c82b2a74b3b6c7e9827b21a54e861ae836b190d4d5e13b8f20a08756f488e4fb38a8215949ab4f8b961a06445d64e958a96458a49cce951f650b1616289389dff3e2c77f81b71d153e2e0dc81b31f150aae36686c7208506860d082aaa71f0b64730538d83a2072c10152698a3649a29bfc2b32ad2231a9b1cff90ba14d8637d94dea65f44041649096a2eb179c22a4761a2ea1d8499784291dc12ede5ca953d15052a365db8a8d2a622a52546c4ab096e2a329afcf731fbe0b1c84b535d8aaa23cc36385cca6a328c44ee84a91459476e2a091db22d54d36479934c8237564c08cc11b0232080a213ceef084d2f4638b8bd0a69b190cb345347aad222ea777c5ab1ddd4cee4a5854128e9305660a84a9182d045e08b864ea6731c6c3d7533385be4e825dbcbb7151212bc5de532fa2ea3b72804c04320114cb622393e529f14c8e38986d8a64307ec22a531987fe273298ac70d2d1d3c9e1a68f2688e700f42395009807600fc7454ff98aaa1b3447985ce9fef22ac29b4ea19d423fdc7fc84311d393fde214842d1d453a867508ff7086e4022582cb0517360d945c5425f8452097a354c2d50d513ee61f58fb8843b09c410e40ff83f603fa77cd56d2a19041601c81048ccb151c332433b89ca0cea5a4c4dd1df1187630e8b48a3931c348e449218e2e2482200c4012cc1279e20289e6a6270254047802300594c3e1cd96dc8e7b0e3439e40a18446028285ac2752169078e01f81e298a309ec62850398b0e505c2b29038a6170b6416d8f76a60b144c3935303815a02c43f84b99aab62e62974c42b21d94b9e01281a528914b7e21990ec9cdf309c5ff8c2517ea054c6034de99cde37a42158dee9cdf10e42168e6ea5971c2c98c44ff89fe1c0a1bec2f106fa0ad25a4c347055d12b65a492cb095a2a425e8c69d0e0512b696584ad17a14b4e37e86daa5972d2425284b315194aee70695e11c8d329e72883e91c912d265448bb909522eda575d1e312b5263e4c795af15d51ede5ca87b717212566211888692a325444ac8b4909b6329a710c26d1c413eee75182711f754ac613b826b1d85418676d8fd304da418283ad0751de209b47f640ed81da4ea25a7c8af169d4a5e6459297192511ce0208e7e82c7058c23952a7a0c63b741368fd4a52f129c6475027a54e09e4953826f20ed389e7138e18a047409c7d64fa39f4609bc13c90229c4f4a5c71352afa0c23f4c13790d2933f267c7d640eb808603aa956c26f04f63b12703d2ad1c0e09cc70652ad84de09e471052a7ab763ef27dfc2e729553ece7d9967d04e209dc7df529784d6394a949d5a9091e0bdc9054fa39f4609cc7d4528fa0de09ac8695027a04e09ac823528d82b200b40038184a4f3)))) (q (q (ReplayFast.packedGroup 6 0x169c73a4e7f9d063a3c1378e7e88e740242394a85856e2a12a90d521152156267ee8cff21b94b4e37b92d28287050c0eb804d09093b4e0c382191da54f862b783fd27c14a1e21a85229daf11bc76b91cd0df64a1aabbc08b24214f5601d916a968f00d49ea4a47948e03145a352ef80c603ca8a4c3d3094139961f883e31cc9388602796149bc3378497782771c4139a68a483e907ea39a2a20c6b50c6251040f85573ab5a2d1a8a4d14907d639eaa01c70f2805429e40584689da3429c21b84291da1500e3888be6a2bb154c1dc4c43ace60ee22b9d403290e310a06dc57301b54006800915caacb422c1fa88d892a359dc66885c119990f3608583cd096e2542a4cd4992ae553de272835aa8f73ad42b28f208cdf15941204617892e15dc30b866ea823497ca3d88d69c27151cae694fa883f107c22a4de99bd255da574c5471c25196ea7b8ae90cb547ce04f953ea38f471c8f95085844e01cc016507ba0d63f7413790faa003404c137908498870d3c800434d84fa3832058c0b1069a50449d444a3a9aa128a594c26b04f241ea3edc69f0fb51a9659495650d492ca66238b291885560621a8cfe917f092c45f4e1192ca0f8c75e42ff85fe4dba471c8e31c220b54350535d8df61bcc9ae415982b2272c0c25553a1f23dcc0da8ee6a55b131c1284f278a7a3c9a709cb2b2032150c80d4b2b8a8214f429d901c8d4b2ccc2728c5886b72f64ac48bc484d32cac1ad8e1284cf4dc413382690d4a133236cc5d128021b6291bc27d1d49422e84592ad246d4c662ab9484a55b4ab48454e95846a572c74a4f278ce618b2653c20302323c9a627d3592631137e65383f507d644421adc35b09be313aa4cc5032aa623a2a48c58312713b261378ec8987f30fc51a5073a92252645b94f9d84de41ca7a3cb0d17ca0d945d64e8d9f3a10e47464e819e8e10e474055779cba39642198de682d34c740b455758a7e0ea25b0c4a916c153aeb4c8be2a98f035c02594c6a9a323cca6841c98392052266ac0a501e5313662684a918b1314e908921d016d29f687182c9212128b65168a3494eb1e1ca414027804e53aa526c4f309ee13e466a46bd949a129c524435b96562cb219cc7070d79009e19c802709ae314a19dc33b06b62d445b784dd16c9200e53c8a7514f91b0e21f86c310062232516ca31094e28b2ab2c4e309d22cb2981d3031395162e5fc868b0b1625ca850cfed21420aec867553b8e8a003404246798cf25a3aa6cc58f291952d62a095990b11518ea6c8f7881e30b34078534baaee0b720f3c42f03cd4cb69a582dc983f4f14a5a433b8676307a793c0b11e4d06861ff932c805300a40d043cf8cd20f3aa03c37725b1415e2819056a7c71c64485507986f2518a75fc1ff20f1269611589a48dcb08a475f43418dca0d02183c38b060d2bae575898ea4c3081c930495983962562788c6cf1e2118661158618914707dc45153a585aa431a98ccbe517b213845864bd197a22a5a5b3d07304da3bb21e6c3cd16da2dcc26c8b66a0eb2e5425a8a829f771ce459c4f879f0e3eec83a531583f206e40db8e86a5df579c70649b993723b6a7e0c0c516592f465f584b517c92ece00b94068ddb050c09a802c879b4e9427384db19e50d761ae836b176507e67b390cf036a3b6a0a3d2ef20c104de2e89547262a54ec09b81470ba249040fd81f903ee560406b802328021c5caba83090dda2f441e6955926312f4601189cf2ac90f362e8871706120f347e082e325851bb698a82ef0ba2117401194010e2e55d418484490b062f449f193fd2bfa1bb2977c27725dd328e651910aab13137c5864ec184ee57ac13584291d81054629e8150ab0354ec0a29314aa770bd498ac5d111ca54ec78785d10b6a551c98a4fc19f821bec34e845d23524762a9dd53b0612174449095778a0245a2a9dd42f2a753f06205845d089a0f2c7e055758aae1b62a9dc5b51e1e0b743cb9315946a4c5438792532a7612d45368ab72d1e2a62985c0c5171d4ac606489f69f0f4ac483a4af59fc64e048714a4b89ae2bd216ec2dd13833e1c52589c11e5d292e16882cf1e790b76525930b1fc60b74796409381260236046802ca57f025c95f557396da137c677556588ba558e1fe8454aab7023c12181650f19554e27284d716cd400680083549f0f0b4c16682d51f0d0f3601183cd08155546125925d048d550e37a95a4aa8343f433990f8a9ff092c9eb5283a506126a60fd58b183d0f3e1e7849a9fff472c0ee4b2b9656384a61fcc43094e30fa595c4d709ca2caa4e6c9cd08c13fee4fb84e51461187630e958520fd1b7e21886de939b0fdc4e641cf839e07244574953a9fe254c7ff853d1ff5442688485231fd94fae01d93eaaa7b01a41ff929aa96b008c0048d02a3b3120ca9a8478a14f3b3c21890a699e30734a5a4c1f9996137c6784aa1a3b2307c5508aa8983f4764ad18c1eaa7728d451884b513b954de36386cd118154d6ad0848c997732ec66355318dce49f20a9ca6102a628c29d2d3a519f1444e884842d2225054e5318a3b02a628fa550c4a7096a2a8298aca3517ea2cb462a8c43262a28c25e8c72317a154bea1694030aaa594caae8454aa3f131c3c593ceaa33113c20555179f5647c4241550f9fde19cc7f9550d8f22077c24248478bbe211a82bd1c90e161c4467d49bf81de) (ReplayFast.packedGroup 6 0x1f44862837f0f0a1f940818015008a38cc098952d216d04c67e88011215e010c3e890c50a8e0dfc3c287e5075e0fcc1f390c327c242ca081c011215e3f443e890c506fe1e143f2877d237a515482f963f216e10aca7693e707c234f2008c10321660edc85b837f0efa004476c804d28aa417c3e890c507ee46f422d844127ce10bc85f410380223b6493890c306fe1df48dd8103050e3d92081c13120660dfc02f80111db249c486187850e8a040c71983ed1d55040e098903306fe1df48c395a90732004476c92712186159442b8fd10fa243142a3878110b246f410f8d891b0e101485f9649216e167421781f1232a1de435887090bd6195c422845b0c1a110470a401190ae3f443e890c506fe1e143a7877d237a46ec01d8011020638cc202938928e6430c85b83b721660a1c7b290bf036a4e9c9694287826240cc23e90bb07d21892081cf0f0fa243141bf877d237a51cc85b92d31b0e3f4442b837f0efa46f4787803b0f0a1d3c3e890c50a8e51cc85b83b721660cfc86193c91eca461c098903302aa0e6402c8011233251949d393f10abe0a1414390750322081c08188088fa30dfc3be87d113ce38cc2ab948520be46f44b18ed91e1e116c220907521660edc85b93e7086242fa83ac131206646ec1f58e229e1f215c7e883f7080642cc19f90c28fa31f4476c89639e1e035a3e8c7d1215d24fe1f88f5e8fa30dfc3c287e51fa2153463e90be86ff1f448618fd106fe3b64a7d90c5007624fca25822f215e100c7108f6505a6426a49fc7d121863f441bf8ed929f643142a7826d290a417a1bfc7d121863f4493890af0a9a512c1bf90a5127e4314137905f0152523c7b294a5213524fe06b83850ba11f460988fd10afa1f4442b90af289a24fc76c896304a10dfe7e8827904d643141bf905e92c7011415b8fd1213645a44a680d91eca01e4a478947814a1fc249fc7d110ae42bc1f787d110ae42bc7e890bf086e010c09890330a820eb43ef91a7017e426a42bcfd110ae3b64136827b20be4c6486248579fa201345aa80d701aa417c05580a504d609bc85290c503a257942e892d113991f467e88541289653bcb41948327aa4bac8578e33056e00bc76c8f65080a24cc8c2809886ff52fc06b837f0ba1171e02d8eaa869702acb4f433fa9de1df48dd8195027612bc9cd42c58a821f44975413b8a820fb402d8b4682634d640988f650496430c7e89367213504c616281311db20cfc09d8fd104ee4294136905f04f643142d4934906960d241bb839107262ecc8fd815d20fd0cfe0988ed9049238cc12590c321360cfc85993cf1302131c92d891108ae1c94661433f9fa253bc3c2874500763ee2162c94726b20bbc1ac82b70496430c7e893db0f0221643be919902623b64973803b04720dd41c1813b11e245ec82f85d1218a00442cf86650b8e096c42b88730bd60644349833f25fe21fa09dcfd104f609b486292c320bd04c69df82ef02624efc49f82c5214a400c7b2813b036e42fa162c2b720060b1249fd3bf22d206ac12590c31fa204c41248e33277e42949ed87830f8a04ec0e38c4120be09ac84d82ef127e4f3c5c490b3032a0c94541493f85ee1e5c83a832a82770924719824b21863d9409d8171213504c69df824b218605b40988f65058a035c0d5935902773f4437c93da82634efc12580d70262012c86182270422071c09d892f12c600b4052893f0d124cb484d867b146904c60988008a77f426c12590c31fa2092471993cd1eca4d9e4a682d302e21e143c187450f8a24ac85993cf05ee0ca29acc2491c654b9e04f809d216e4b4e2c1905e8df31be409451858e82018c00a88a3039a22ba89ed4fb18a21dfc28793fe8e9702748c2874b10b2519406783650f711cce2b287f323761ccc3c3884d048208d4191894a9cf744f473d83ef1cbd44f61f883f52279483e39b94eea2f300b412182b48c7318e474950838dea5b4280dc059168d2ca65948528a01b008c00c802128724222594d00d165245e413582790852420a65bc4f709ea32da7fcd5f523153b4637f95591ff24b4a751c03b277e4f52640c92f04a112661008498822f530423094c1022d06ee64081ba9be73b9478f82d51d4506ee10380c503752c4e136906c962333e49848b6c822f045c2e84b0ba7de19ec33b901a822f155449085550aae153c3448483091a54d478780d7026e0e0c28f851b05664b0c58581171766102cb4f90b119861a243988689074a2c3e56b8b0d9d421d8415d8ed09617025c392955104a123a6a4c88e896134fd45324b0789d213945f24b0387fe1182534c8b71be527ce127818691e34d9ca838a6913e6083c5838b112cc6085c58588f113862c3c58195930e22177c3a9875923d621a443f92070bea08e4129857d2b221a2491194b90c8618ec9734b07aa0e29a4a608b0d0962129c58392f916112c2ea838a6900ee061c9b3950714d201dc9089599161256742538b110b2e3c6491186210c8611fc2688b1316164d64907559d894a2c1aaccd50714d201dc8f19507042e29a2a83d599160e541c588859729822c3438d890b09522c22a83d4c12a0d5666a6084b31619564e8be8b02a6cf5304586520f8d221c2cb3189f306b2083c360920f26cd562e2d396a2a48f0ff4a514e8f9d1e3f52470c00703922382747d2471db9096e2cf825a9d07)) (q (ReplayFast.packedGroup 6 0xb3e7548f2504f23bda15cc2cd05720b3c795452f9d423e1c7608cf10a5d211e1c7884681a701340694f91929a1e0c42f82d30cea3dde35a86309eab55cc9ad944f14f11aa616f86a89e7b150478dc26d27a93c4e16385229da714fc9764ea5817e0fbc9e147c38f865112748c27b11071534021916b0f0a1f944414e71916a1a2a736c67528bd38ce719827904d63d4a719cf3b04e63ca2714c04d18b60762670cce12ba5049ea7a81269c2710cc8ca4e059c0a06dc0da8ef29c0b542488c4d1b8a865102678d1072225204e1cc8812938b016401b83f3138a170ca804ce199c209e47ce4ce19f6a09cc7f24c95aae24fb21a6cddf069a386224cc58311ae49e4ab884990e0512b64c7866109592ab65568a9904aa2a0a621c5df05152e9664a8c93168f492ca5e4b138ac60fa42c4489580b60fac1e2489385ce346a354c03f0cb24e64a9d878484af05cc094412d825a10bc215913708663c6c12b87d50d5239ca3eac9330fa91aa6096842f085644dc12b85b50d5210cc78d8895006a12048af854708fa45648b585ff0f06217c44993cd223122565aa900084af04b42178f9908663c6c2159137112a457c2ac937b08f637fc1f083f722b239cc12b9144912b04b42178f99112a05d487c4895825a10bc7cc812d085e1aa42198f1b0a8e0b7c01f82350f0a1d94b1e81288d5304b4217901284af00cc084849102e638a439f93f8825b04b4789843b22a104b6096912f086a4542096c12d1f2a120423e915522a2453435a900b0d5224cc12b8e6c8d5311f48a69151090245543548e6d0fab101499593c7028a4612354c6b504af1aa4877412da016035c8a881ab009a00fc589812d22aa15649bd847b1bfe0fdc8a68e6d228204240b98256825b00fc35a82df0faa1df43c2878323761d9442f812d02522254318800d02da05cc28884b7095e39b41e3810322812c4e13794552101095e12b8491024e135ca4b8468898f0d3c26347bb8a8e1eea0e4c1ff03912bf629f8ce0927f00dc49f48a383fe228a12bc3eb04ad1c5638a895691370ffc44d41038092040a24cc6ff093129d61bc92c6924b19a48a44473874e11ca20ec0ef08390cde0e68924860f0cdc18349c9809633c24d8d6752a5d25be2b08ffe92070d3c91342ab8aaa0aaa383c1e910911bc609e96a0871b0e3438386550de11d6e5d284a7173d18a62ca86288553045ca4241f9855214dc12282b083674c540fc8ee503663dc21fdc70907f509c67528fbd04e257ea24fcb131fbd0f6e24f849d0aee0f6a322c0fd0eb627222c8c6450b221a220e2c2f1038a4ec244dc44729f1214e2e896c30ef50466246811908060f761ee81190aa60ee400d8017049e3b4c23043dd87ba118238cd1d519cd0f761ee87191f420464a718e91049e38145a38acb02f63dda38cc119049e39c470243dd8232154c1dc8015049e38144298fa107ba0fac7c943dd8ade0f74a1886610e3238ca429c1190aa60ee400b80151e7a538c74888531f2615bc1ee94a30b321104330871929f63b5c3be8427237a40ca429c119049e0fac70241198232236a10cc023009201a46218103089e057c10c91b118b6034a08cc11910a638123ddc433013e53ec4b7859d086609ec75184e11c25089e53a87fe8233089c7d0811910ae3e5a08cc1190f763e7c7bb8077030e1a248b847bb9fa23a42113cf771f3e04647488f3d0a7600c413d94ef0efa46f48028f93033319ec0bd889a82333e7c57e8f3d0f76089c026963f16aa035406b830112c63e5c7aa80a51f4209bca77877d233248541998f772d86084c4d881990a36147c123811912060bc477c419980ee15841fb817b03312bf603b8f9f1eee061c344867b02f62bf25a3c43b1f350a4e1498012832b016c01a8b4722d606543be84af2c31214e42984051f21214e79e83e120ea214c3f29394a0eb093c7cf8f770cf64e5c1ff8f92a0bf59643ff5033a8ba3e5a802c3b71f2e10cc2ce809f1d46384c20b84e11f353f462188f9a92070c444814f4985760042738c54f00ee3d2493891a32bca271ca4285d106123a4400a80191e7a1694b388f55200a061c389826d1eee0df43d7817b12da4e4c5448e7115053d267c883f11eee05ec1258f490f4a3cf27b2c26d19fd0d6e478835b29ee477a787d3d1218d2eae0c98baa9db31e5c2304e3391e64782525d557281216621afc35f09c6292a679c3e127d13196643832518c931c6679832518e11a5634a829925e92506020812d2412462a47bc5552a6d0666702813b1f25024e108802303aa454c0499218811b084401181d903ba48640538199008a023244fc89f0d4516c63c889408ad716c447b844d0ad507260fe8d688227044c0e44d899c8a0b247154ca39946431a08cc11924aa45e418888bc9b0f180416486730925215e2d389c6908b0adca4d82dc901300ec99d47d185ea1b8616e8a348d632b9c4a5465785da120417744c7929e48d21fdc5df0b821b821f6c71b2dc90dfea6a849a830b07ec1008184867f260426341a9892206a2143c3f127a104c62a58035281d040e03483fb013100467e88011215e1f44862837f0efa46f40818ed90f460f84a3990b7026238cc14390b307ca093c861428786fe1df48de81031db23f4400890af0fa243143d183e128e650f485b413187c20f9ca1e90b282073f4400890af0086) (q (ReplayFast.packedGroup 6 0x47446ed44cb9606371c2e58d1d0062230c1138ddb09f213dc27996151c420edc00b801b023236f4b40947f0732016c3948dcf09961c642ae8173112a0fac28b4729ac4204243944b039df2230c5818db11ad6089c6ed8e210232155c2e58d1d006258943ff94850ea2360413693a7036a3752581c5cb1a3a089c6ed842d2c4a1ffc8de87870fba4ecc6ec854f290a35ac1198d808b97172ca608b028b9735ac2e58dbd044e376c4f38db107ca4eec8dd87dd2729230e1138ddb11861dec6e348c3918634e411389631bb5230e6b583e1044e376c27b803b1e5236c44f383f7080634746de8dd92776230c3f987ed0f0e1fe4a7780c92c493ca62a689609df310c46ea4ced8dde13d40f281f30dc613cc6608bd914ba1a3c6764227844e35aa769c03d07b935d62a283ae87bb1514a2d422787ba36c41138d3904f656046ea422787ba36c41138d750efa46ec8de8d991b8e39946de84471da60f8422d4ed387ba36c49628d749ccb13e427b805b07ce0f0a6ccc42b2c5135d611380350a8e45ac2a38e6500960464a528d9887bb089c01a854707ba34e40268d750efa39948b54d75a4e2376427c91bb237a51a46de83b71b8e58a42178dd487bb089c27c84f707ba36f402d94fb0efa46ec397c3eb07850f7627c83b707ba371a113cd1d044e172e1278dd8844f34741138d390b961cbc6d845cb844e34e401d827b0a8e4e246ec85cb1b8e0edc6de8ed3049235d2769c56309f213dc02f916b0e6e0f222e5c2271a72104627c83dda0be5172113c0451cca10446d89271080a1f546ec83dd007e59246e38dd5085e089cb144411882259246e34411808a399427c84f50b3a10ac20885cb0ffd399613794551b010a6e17c82bb053532561318c9511ae1494296815d2401329e77c8b97188a171462e406f80de090c65341d59faa10e47f0419b833a0ddc0ec408d827a0232049c1d50336024a048c0230122022c3d24e5ba0a2021272bce5707de399272bce5707d60fa472d4e579cae449233ec0970cf93b061c8907e9d2b170493e4e898a8e4a448b54e279cfe09d413d8f289bf3209474a42cb87ea3c8213fc2cb04fe0464163801084ff0b2413f4c3da1de3f7c3dd90fe98634f6c01a940497df04940404ba5a4ca11bcafc4b27a18e3f4c3c98e3495a30aec1698f60934f2ef41938a8891e70b5408c48efa6fe009471348cb945230f45938c3111ba2fba12fc25f189522a638d88cb2b211f361f795da8f8f49cc22e47bf923a4a323d2c211134d14ae330926483f3111c477401d8a9e1a0433f858d11e600748ad408185223de42958f8324e214ac7c18e890f8e3cbc0fc8f8529f60a447bc81f91f0a3cbc0408f7b076e1e92040cf8105223de42958f8308061e0442c8785105a1df48dd81f91f0a3cbc21d87bb1efa1efc22084610a061f3408c86b51ab213ac0408f4e8f9b016c1488f7908f63dfc1f587cc8f7f0a447bc852b1f06100c22d452b9e5e0a447bc81f91f0a14ac6fc8f810f7e3a24a7d87bb0efa22a47be91bb076e3dec4e2cd3d28d11efe7c08f2f0a5637e401a81f91f0a151c1488f790f7e520c3be8781115246ec42c856126f6147408c86b503e23df41db91dd2d2a3dea3dfcf2f05223de40fc87bf1f0922a63bf91a70f0a1d143be91bb1e5e14ac6fc803503f23e142a382911ef20fdc3b48f7a8f7f09bc5aa8f4e8f4b3df43dd8f808a5715f41488f79080a37fc28e855902321e947bd83e90ce604641488f7903f23e147c086dd0d6a2e94656843b085e3a247be928523ae5aac9b68495115214aa3d2cec105223de46ff8559023219cc2be868903f23e147c086dd0d6a33423b8c67302310a463b88df903f23e1479787a50f463a2402294551e9e09bc9f440eb8ad2017c02182210a8a0e5ca7680eb1da64e04a0987dd0b7209bc8dd91870ef220c41e381552b522b44191829102ae1efca7047c7849e37e23d2c7711bf20fbc1278f828ee33cbc01b81f91f0a15143d28f8307e61e8c7ac826f1f264ecc3ee87e70fbe46ec8c387c70e8e469c3b48f7b1f2a3d0c07589c528da1dc4071920704164acc07d4f95a79e0bdc7b3817b0cf60cba7c9c1f91f0a3d641378f4f0856160c7be4f598f4a3e0c1f981f91f0a53bc9c092cd1d823dea3d2c3f11ece05ec12587a51e853b060fc8f851d823de41db8f7d085e3e02760c1f91f0a10d47c04afdaa522bf20fcc1f91bf2279c4b185a928c61dee08b91d08b533b642d48f8303f237e47978f6712c63a2401d83e104923d0c3bd826d1e9e4c647bc941313821554a42477b87c219ec99d41f983f2258c74441f99e5e02e42d48f8303f2155c8e885d126323df47a7826d1e7a1df48de8f81086207749db84c12a8e0d6a0fcc5a91f063de41f980771f0210dc0fc938085570aacb344769a7365074257945e8b531da42a791d1049e092c4b18f7928c616a23b4c4030ed251e474481dd0ef51da61278df90aae0f8476094791d123e0416e8769086247447be4ec187c20fac7bd856f286219fc340934c8ed30bd47b38df9030e05ec55845a99bf23d0c1f88f2f0a9a37e402c876902f63d9a0fccdf903f23d0c96d8f6683f337e479794ed0fce1e1c9ed82b7069e258c744826d1e9e4d242d4801f004a4b0c7b382dd057615540fc8f5899e3013c9e942cf859e33c47f9827b224133c613b827d2039) (ReplayFast.packedGroup 6 0x4e2468a805b0e5d29261eb8257017a13dc35a843b10e220bc415878710b603a46ac8d5322ce349438a88c2844f35746e08d4910e2089c07448298ce60fd425c43dd8d420f5c05e83dd1b7e58dc407882910e237021eec96107ae0f7427b84f3076e2f3c5248d39197210ec6db80bd090e4f2466f4d39893a126c0fe931694930edc5248d29a6a61bd476b4a4984ae1c541eb8a490179337e5ac8dd0949313dc66f8d291492296c2df8a569a5313dc69c8cbf0d6a34a269cc0c716c616fc5af4cdf842a537437991cc979f13d427b8d39196e337c2e18bce9a730edc6b58d389a5337246948d609ad71274aa1849a9a7313d42798ca52cde33bcb5e84b715dd34962378cbe92c30f5c05e8d5712c23492694d6372cb22052692cd251b5253346d54d259b561ad4b19882f105620b43c3885b10ea465c4aa8d590bc60adc6cd8d771a3b24d46c146a1817a0f5c21984f928ba1fec41596330d4236aa461c4f509ee13ccb2e8cb88d4310cc27c945d0ff620acb1988112c6e37246b084f928ba1ffc3c380e908fa35321eac4f909ee0f52209c09f09f213d4218961f11850f5e12b83d71b5e02f42098dbb1a3a34645ac8dd70aa61a825acc4f709e60fa45ac4d1d84ae0f5c6d784131b7602f427c84f709e60fac02d83c30fde206c25c84bb0ce605cc6eb93c91aa1104e12b83d71b5e0edc2098dc48d43095c1eb8dff1b5d104e04f825707ae36bc05e84f909ea347420987fb102220acb1b8dcd08fa1a846a84d1d84ae10c46e946a19186374a1ebc3dd04ae02f42a4803d09961a846eb8dc5120236ec89683d71a3237341f8923e9203095c05e84f709e60f8c48087e3103612e433b8d9687af13e427a912d0ade111c68c83d707e233b62378c9890e310ecb1943dd87ba0f8412b80bd10e236bc1fb84031b76375c9dd853d0ce646ec4268b1290e30f741f080bd09f213dc438897919da100c2028db91a2e016c1e187ef1022100cb1b8dcb191210ec6e84ced92f20f8427c84f71b4a36b42048d0d00b60f0c3f987870a863326a128d5692f30fdc1fe8dac90e321c41fb80bd07ba19cc1f084f709e612e440b880b2c6e36a46448961887636aa438c0bd0ce60f8427b84f310e212e440b880b2c6e36d4644843b1b6d21c633983e109ee13cc4bc468d84f653ba1eec87112c20f8405e803d04ae0f743468dba87bb00f421c83dd0fba1f8c8dd882b277658cc6db487192c221c401e83e104ae02f448087dd2376322421c8dd71b7610247328d18991313dc2798bcd08ae33b42378cb8979b13e427a84f72ca232ba4b0c3e1017a00f412b83fd120225843f18dd7105610e4b198dd092c302f401e84ca90e30f8405e803d247e095c6e683dd0fba46ec1be8db507fa132c6e5437d87c24eec7328dcb0812344a12bc0bd12c6095c1be83e11a5213dc27981170552173c69286770b4e12e46978817237a59321bec77b06f917862378a4c86fb02f443885e10a92095c1f0896106f921c62ab825707c2258c05e83f7080621c48e88bcc90e3100c1fb855707c213e427a84f709e632246968db9013e19cc25c8817103246f4438964d083235e428a9487196b1ab47934c898aae37fc27c84f719124eec1e1805b1a2d32263f787ed10361fe4b26948b055235fa5e6c4f709e6370c6d98b598ce625e64bc93ba8bc3095c1f084f909ee045c2f0840907fa34346d2805b07861fb43fc948523a62ace6bb89c7ac9a369a2f0c9631a56095c05e84f91b5a19cc4e384570bc21a245e68b59019632d24e3c4f30d122f8c53080c91991095e4e3825712c602f408b8ab30a921a846998729885213ac4988d2089d713d427987dd0fc646f4415964d0e5213aa52cc4f709e619cc1f784b914b255d2559c11709ea13cc6958dab086258943ff87fb0f0e20ac27586ad1aae152ca438f1b1aed271e12b877b12c602f4697837d1b4d132e27b84f3099525deb1284311b55230e27a84f30862588a394cd250d5a521a1bec5d10d5a1ca46e04257817a258c12b877b1186047c2ab84f71bfe585400c89771ac647842e8967106121c4cb1387af030e23e46aa837d05ae2aca4bbc2df0cb21e0c42f877d237a155c4e385d1290a1ab431886712ce2370cb268d7e9187230c7108d1e9187155c27c84f52396353c6a48d3b23c2027c2a594850b3634fc20c826d27d61ffa12bc77b12c6388412b8d491a76347c46184311a99230eb1287ff0f0e3cf498c8d3e84af02f44b1877b0aae37fc27a84f311862c0c12b8d5d12ee3582581c4f509e6344468a89778862595a12bc2df2c761e143b289771b8206d412b497789ea1df43c1885f237a13e404f84190a2a08fa461cd2f1a4233f4b1d877d237a5934a428d248e5313d4279965b086e57da350c42d1c02589206ec549120203748d6468d87ca1a322e5d1af2775132e1f7897712010f9e41684ee844f1e1c41740c187ca4eea05ec2271bb602f44b18d38817b089c6ed80bd1b62155c98c8d6b1b02087c04e84ca817b13e41138ddb1186172c5818dc7017a03046de8d1d07ce214a060c3b72d3e111c00f94a31cf6322205ecd6b044e376c5818dc70b96347410f86a11b024ef46de87291b62155c26580bd0182470c8e98dd88e5310dc6ea46a19606371c2e58d1d1186089c6ed826d0e52153c2ab94591bb21a846de920f27751ca65818dc7044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262c407c4f509ee13cc66e8651833e084c0eb4477817a156412b8dff08ee0fdc201847b0ca234046878d132c5a0f9a328c6510a2e1a36b178db48ca300c427a84f71a8e353c6a58f330a1a06646a14477817a15646ff84f509ee0ee423d8019003619443468d011a9a352c0dc808108ee3504173861511260ac49b8878b193911de27c84f5021a511c23b880f1a8e1fe41db8d490ecf10c4b12468d836a3454b178dc88ca302f42ac84f909ea13dc2798b3f168a2d045a18d2907a60edc4c244ef89de02f412b84811b56214c6d7843b1aae09ec5da44fd817a09dc136876689df02f412b84ef09020ffc4bc8d0d09fa19446ab868d04ee09b46d787679b36473c6bb4651817a12041ff8d0d12f253bc6ab44fd817a12043be91bd12ee369c22384f909e636ac27e8daf0876530465944fd888e02f42aa969f275e194423f84fc89df02f427786a189023692309c4f509e606e435d84f089df02f435084ef0aa2213c3f98787105236bc3b38da7275e1b1c36986cd069e22d43099653130e11244e8484f87aa21c46b6824d1a1920a6350881fa9f6355a277c6a109de1ca63948dae89df1a846d693bb0fde20ac3b384ef1b4d1d9e3f687f912ed13be05e855509ea13cc9d786ad0da636ac6cd81b909dd13fe22d96c3089213fc5a047299b5a4eec3f987870a763322350c48101790f9e9dd88711a2d095e05e83e71a3e095c2408d2a84af0f9c68f80bd09ea1ca469686a11a6234cc12b876705d234846938e6b27291d9e3948d2d1a66095c3508d31074e0f9c68f80bd09f213d427b8d21272a1f748de880b288e119c2348d270a2a003c8f8950d08324dc43c58d2f088e334a394c72923761f743f7881107c60f9c68f80bd09ea13dc23f8d3108ce11a42868005075d1ca61f183d51cca4eec6918cfd049a34d212bc3ef07e234d467e89b704ad1a861f38d1f0b9711fc05e44bf8c160434a1a43e787ce34ac69985cb0fba202cb108d31097e34dc21a94c11185172e1f38d2b008234cca1f8d37097f12fc69785a5ab1602f2275c5a711ee0b82265c3ef113912fe69980bd07ce34ac02083d71a6e155439443e7817a13e427b84f308f615646998d310212588440a880d101e1d9c40c87f907ce34bc70a8d371bfe33f401981732c5e04ac25e83e107ea0adc3388d3511ee49a4a1843e7817a15641db8dff19fa145c6964257817a15448968d2f1a4210a41eb893109d634da113c3e50b9652c2098c5a50d7102f6113813107ce347c12b8d37099602f469989011a5e0edc6968b590a2e34d49c48cfc87cf089c12b81311a6e132c05e885b1a6217fcb1b8d3310161ad44378f27279234d2098c4cb109e04c412b80bd16b20f9c25f8d4d1aa2351c48083b71a9112fe05e8829103e1e1c40b91bd0996095cb1d84bf076e35746b386a11ac112fe05e8829103e1e1cb1d8b591ab50f9e05e884f16b219cc09884bf07ce351a25fc4cb097e095c05e83b710ea345468889011a3121d626583f70ac2146c93884f509e646ac9dc8689043211bc67743e784ae02f427a84f31a1e36dc6dd86b51202356c6d982df183e18c40d583e710e9213e09884cb24e2095c05e8dd71a9e37444808dc3076e36e428b96491a2d145e27b84f302e60fac28b8870897f121c098c4cb0faa49c405e84bf109e25546b19637102a1e1c0988d9492ab132c93887d5097e213c05e9637101a2064414c4f709e620a2427c0bd0bfe095c68b8d190ce658dc405886f2846345225fc4cb097e46ec23e884e90e313e427b9616909f132c3ea927104ae02f427b8d131b9a372c9cd8db5076e36fc4808dc8897f132c3ea927104ae02f427b84f30efa205c42d8d131b9a372c6af867307ea4f6c42784bf056e367c0b6807890b711f426546a1885e58a2265c4cb04ae02f44aa8549006e21c435089611492216cb208dc50852462c4ae87e70f0e04c2524c955099600dc43886a10096095c6e983d72c7e37024aec0bd04ae216c6cb46a192aa132c01b80bd0d4225724b0c257017a358442d8d6692bb095c05e8d4d10b635424aac2271a5602f412b8daf1b561ad427a84f312aa58f42774955817a095c6d78dab1202369c1138d2b099620bc3c3848d12ba074c4b044cb844e095c05e84cb1a5636bc6d58d0d120259246d34901885e587219bc06500c60cda265ca490046095c2658dd31a2a24046a68d6100860f5c6e080ab12ba071c0e681351161240612b8dd300820f5cb248dc08997095c05e89551a32359c02184cb1bae24046cb8dbb05aa44b429184291b89255605e8549086a255442d8a59104e20ac02191bd0fc636641d483e31ac634146ae912d1ab529261138871136f010c6904961ac8a355a42dc54910b5255621a963290e302f42a4822704ae34dc699885b886a3fe4b19482d815602a4559472f806e010468046a189ee13cca73817307e229da1ebcd990fea54b2113c0bd07ae150c113803d087258c48c587e3105621c46e48227017a0f5c01e85430872462c3f1882b10e21f9c3c387dd233235848cb8955056e0b246d08d851f5624d419994651af90f764db8f26844f0f744b083d7017a11f41138d3b1a9a1ad4438882f105620b43c3885b10ea465c4aa8d590bc60adc0408d3f126a3502113c0bd07ae1a844b083dd08fa089c5248d6101d21df48dd83b71b6e13e427b8b591ba2) (ReplayFast.packedGroup 6 0x13cc12b880d234220641ea83c907a635146b685170786343425d93bb008a019c0b68dad081202621e9c257101a468400d80bd0ab249c42b08dff07c20f9a1e4c80d234207e405e848107aa35b41e193bb109e36b21e1c3eb07d234341268dac84af07e427c84f509ee588425f846908ce003428883c90fde1fb440d87f907860fa41e9801b00960fac05e84811b0620b468682e904ad0f4e00d8d4524e2353a1e1c01b09ee13cc25c83c31a8a49c46a7867b1a850f0e05e84811b06078e3c881e323e107e627c84f509ee0f8c1e1846908ce00140fc43c389f213dc406881123421f8c1e083c30a12525212bc933230a269210ac2491ae107e6006850d28160f0a00dd4c109ea13cc00d83d316ca095c52e80c517b1006e27c84f3003632cc279801b198e0f4c5a880bd03f2230c266948926ba47d410a41f989e6006c1e98b51017a106c223958b042a32a427b84f31972268405e88c30c9214e40fe84a2803702f400d958b03f11046a5b8bc4842b085412b8d51036a374a1e9c21509ea13cc1e981f90ca233021e9c21503ba02f427a84f30aaa1b4c2e98fc90b4e4a7c1e942158822530410a80bd09ee13cc23f801b099a133c37d81fd24ca32e2209c811097d104627a84f3298208541e9ccc10037006c12b842d086e370210ac5a503f202f427a84f308fe0854a6083d3088e126c24e86fb03fa134466043d38b4a07e4a6084f909e632ca1dcd4c108bd0856a6084f709e632e20fcc01b04ae10e421b8dd283c702f427c84f509ee13cc23f93710f16337466984571939062e034932a803707e405e818b0ab208541f0848104ae13d4279847b275a006c0c394c10772345c6e88d4f1ac6372c6ca8173036a078c1698f551b460e0455a43b9817a12041fa83e91a02343c1db8b028037062c10a83e103f2095c05e85590c760ee400d847b24461044292841327c64d949b6845b03ee339c1e944138a4a104c4c2841b12ea2932209c4f509ee13cc66e86610e361a2a208c0bd0ab20ee400d8e3117f21c6c73841f9817a062c10a83e103f2457400d84110d0219fc31d8eef1d25104610a83e1031607e48ae801b017a156423d824f09020edcb38837f030e0876a60899283f302f40c5848104ae093c211841103f202f40c5848104ae13d48b2847b2632104c10e8d491b3a35740f18dbe882713d46b08d4d1b42078c6e4421d882610c469f85a9043a352a208c4230316085412b80bd0ab20f842408411049602f46a48dc11b3a35bc01c81b70876184c13e8827105e46ec3a883d5274e36cc6bd856f0ad61662211c18b017a08541f0848104ae13d42798423082235246e08d5d087606d4b2394fa8823104469d84131ac1108e05e8481084207e60fc8dd2884339d4298801d2ce107e66a884131b89062e10a83e104ae02f46d581f91b5a15441258d6d0316369c21887670ff61fdc41591a107aa36942b785991aae1a0433f84231b5e13bc8f6418b9b5602f40c584211d0636ba210c42100461162210c24b1ada15bc6d283d508421fca22cc0bd0aa20f842cc86810cfe3bbc4b9418b817a0f841a78d9b031636bc21d8613105e10863c3881e831715442d384eb275e1a040c586c7116907e610a825708ee36bc1fa8d0d1b560f8405e84f707d236940fc8da70862589420987ff1a8a1e1c23f8da90a16355c27e93d483f3169c223889b03f2116421085771dae1bcc5d244779b5608541f08257017a13d427b84f30b6a10ec27888111056184c2768d9b035606d46a2847f05d636a4234944707ea0fa40808d831a1a3694a8684770c9e16ccb4e44f184ae1e0c40f44ef817a13d427986ad0da613c40dc8d9a88ef095c6d78d57084710446d343d389ea13dc5ad8cb7018e294a10ac3d3042a108c40783cb004611dc12b84ef09fe351405e8dab29ae46a4492849d0c1e104c6d396531b5e10ec461480f88ee095c27783d3084613fc27c84f509e6194466b447784ae13bc1e9842309fe13e427a84572d8617446d7847719b232c42df8cda89ff351427c84ff08ae20a44078b4a905313e4414872913f520a627c80cb018e282a27fc4f309fe2d44407c1b51b5513fe27984ff13fa1ca606488f089ff13cc06594b6842b108c12b84f709e6085427f8b5d1972031c52a44ff89f213dc22b8b57195e031c528421588460f4c277880f03ba13e427b84572d8608542e88caf12b2075a211c4ef04ae13d427b84f30846327464f8c8b1486031c5a08477833e25ea211c4ef07a6351412b80bd09f213d427b84231b5606d459f8b4311f62cf4218843b1b4e36bc20d8555275e1b3434e84fe88470f4c12b84f909e636ac21184771936111c6d38431191d11de1e98dab09de095c27c84f5042a075c0cf8c99088e32342188da688470f4c6d584ef04ae02f427c84f508465b0c10a81d703fe067c64c8c8d136210ec6d7442387a6369427794d704ae02f427c84f509e6329464d89912cca067c21185550aa21ca2211c92519cd0f4e27780bd09f213d427b84f30ab211dc211885b1052329464d8c9f132259940cf8ce70bce075c1e993209053535c05e83f71051216e23b94d709f213d427b821503ae067c42d83f708ae49cc9bc8cd290b702f427a84f7193a11eca499272884711dca6b80bd09ea13dc1db885b042a075c211819f08ae262c64e485b88ee0edca6b80bd1053)) (q (ReplayFast.packedGroup 6 0x1b433894a52caa12f20c5c005001e0fc40b981f2830700140c18173021a05d4685410d821a093c00d806700e205b46b18183800a003c02084f709e60fbc53b84ca821b019c00d810d01560682086c24f0036019c002800f008201c40b681f307de370c1eb89631bad019e0338183021a343c00783ef049e36e20c1c067000a003c6ad81f302ea363a086c067000a003c1f8817303e6356a007c00500ce006c05e800f1b4a15642b08dff07c2343c23d868c801f003c00d810d1a1a008c0388045000a047c1278d571b1a36b44a6877d237a20b44cc9336821b003c002801b017a00cc0868dad0ade355c0c18d8d05a6258c2b580231b5e35dcae5877d031646f422c89c6830701b405e4139842e060a086c00f1aae003c00283f52c5e36a40c581390219062e002817309ee13cc3c2881d097504e609893db1aee0adc16c82c71a3a366a098c26f29dd04361e18dae801f006c08680bc800b019c00d80bd000a003c6a28d47021b1564060c3f70ac1003e00d800f039a035a007c005001e006c0608023021a04c40e384fb027104c600280c100364a94086c01b017a029405580a7236211fc27a84f709e6133ca608cdc8183006c05c80bd09ea079406080ab014e02a408681d30b96133c2408d57105a369c6bb8d9b0ffe09ac3ce8bc32d86283c5ef8bdb131a20f2086c01b015202ac05e847f1766120415b82e905d636a46d38d771b06355c14f8d9a818302f40608481017a11fc0988da9056e0ba46c18d8d001e006c025810d0c1612fc40a87b1053a0be400490851ad904c6801801a8183003c00d81d3069e2722007c0670d4202f2002c0bd000a11fc00d800f0182505c6a88457000a353421a8bcc8183003c0338d470036592c0608d510696035c96085d08183019c6a3964b000a17840338d4709ee13cc22383cb1a9210ac65c400f801e34041f880671a8e001423184f909ee030464b84471a9204c464540c1801e34041f8800509f213d4676800f1a020fc40338d47000a118c27a84471a92030464681318852117a060c46f0009003e007824f1a9d003e1f7801b00ce351c038816d03e634ea002c067003613d427b84f3001e352c6a380c100e205b40988d4f07de078c25d8005214e205a098c0671a8e0ffc2b7912d080234ec6a493c100860f5ca188d508183003c6a5872f1a020fc40f1817b1a8501c61ff80691c5d01b62a8806c801f02f4060855100e204c40bd83f10316019c27b84f3272a1f743f191bd1016206c25c8671001e36d4036c56f2875003e033801b09f213d427b846908ce003c28a84191b1e364403693e0818301c4098817b01823652098c0c100ce08540988db907fe0eea098c2150182062c2048130842b03040c580671a2e343c1fe81318086019c00d80bd00460eec68b8d0f0ade01b49f0929b1a220f5c68c8423285a04c2036c01f00d901c6060821507c20fc411380710776345a038c067003602f41dd8d0f00e2007c05580a927263444683878b2c9a1e443fd84131a1101c60338d0f004602f42a8801b009601b49f09393248e17548dc844f149501b6038806d11590eee00d824d914e24cc99b83372655089e00d804b00ce36d46898069114e008c4e58098842b062c0f9c4f709e629dc9ca41e389ee13cc0f184ba8317030427b84f31ac6357c0c58d05006e0fc40f184bb02f635520f1c4f509ee205c40d880b0fc6119c28683ae8317019c6ad83fd0036012c0c580692a06229c011817f089e4a32060c01b0096019c06081e31ab60ffc034818b114e008c0bf81588317019c6ad83ff0315078e1f781f303c607e615b93d083e70304499801a83c7030400d804b230a0fbc03384f709e602641ff93950fc6206c25c867b1b1d03061f780bd0182344c68293950fba202c25f81e31a1103061f7853f09ee13cc01b83af0fc6206c25d816d02f6355429f8037075e1f7c8d387e310561f9c3c387dd1016006c05c86ef09ea07940f986e309ee13cc37494ef056e03042348467001a0404288940d2832557c2c381ab0d1e21ac27682791b41030600d80791b3e09e41e440678776019c0fc824d07a6030472b83e723761f7410a8d131102372a10ac5cb01820f4c397824d03f20eec72b83e723761f741d7853f1a9e145c68b40c1849a019c05e82150182372c23f8d4e81830f4c06091bb0fba0f8c0338227272a357a113c3d307c603048dd87dd042a02f423f93951a7508561e9824d044e358c1e9822707c609349ca87dd23760f5410a43d383f202f40338da907a607e41268dad07d24eec00d87ed0ff220b48c9442391ee1b1c35c424d817a11dc1be824c8263273c2a89431026214da1bec5512aaa50049ae86b9286109361be81f91b5e0f8c21184f709e610b468c824d1ae60f543f7881b0b96354425d81751b2d10b61be842d084511de211837d08120f0c68c842d8b96145c6a8442386fa019c1e4437d849e15f40fc8067017a0df46d483d39a1a11fc28b8d4486fb0f4c0338545085a10d421183a90fba46ec644837c885b0f4c033842d0e5e0ebc3ee91bb1cca345222fcd4d085b02f423f8dc88847006c05c86ef03ca07cc3718c9114824aac2fa43d383f20f8c1f58d0c8793006c4b18dcc8787258c00d425784f24e3a0fcc1f9017a15642b0801a83f3101405e8067090211ec6a585171a25019e0fc801b09ee) (q (ReplayFast.packedGroup 6 0xadc16e91bb02d211b487b89350a320ed4b1f96e281a71ea410a40659ee2019474380d31ed210dc0988cff1e59034e0ca8f751e5a01947438f7101a61eec7b683b71ed653ec3be91bb025e3dcc0d689c51bed04be0ca8f751e5a01947438f7101a61eec7b683b71ed60e64a7d877d230e46ec2a3821f049645741278f41003237dc0aa85692b5208cc097889484670bdc8cc859f28ca1de419982970bf20ad47ab419580ca3a1c09880d31e5a3dc41548f4d032a3dcc8e98f6d04664f542a5837d023108ce3be91bd08cd06560699615002e3d341198df700ca3a1c7968f7129de1df48dd91bd032a3db4233c4311a7a4f9a0cac2331bee0edca3f96951ed504c60ca8f2c81a73cb40328e8701a637dc2338f6908063dcc2a08131032b09ec0ca446787c23cb40328e871ee210dc3d19381032b13847ba413187c2100c1fb8f73032a3daa069c3e100ca3a1c7968233080a3dd43d18f6880cb019428b80d30812092423340d381a63da403283e11ee2145c7ba84351e5a53b43f387871bee14347b9813129de4f6c2858f4d04f20adc05495831ece09444a484c308164f3c38d88b68a2f034c2e8848d06930f6406b406592c60d247b98f7101a63da47ba84351e5a33fc13c8f6700ca093c6fb43499ee2034c7b48f75086a0fbc24683490ce2145c9c08f2c8a2f3cb40698f691eea09bc9e88f4d056e130e054807b27ee29d4130434981a63dc47b484c30afa488c7ba84350a8a0fbc1d487df234e3cb44a58f41270209e41378f671e9a02a4130871b0692548c76044c39eea034c7b48f71086a0fbc64940d39ee249c40268f731e0e3db4069937b28f23cb408c8f75085e1a2433994550ede2f22069cf071eda49c47b98f71080a0fdc6fb81871ed6145c06981190d1219cc261939b091e258c7ba842f0d6a2b5c38a8cd08987130c29c40d39ee23c1c7b6851708f6539426781f703fa034a28bc5170a73258c7ba4517a4e23dcc1fb8f6b0ac610146fb83e10736013429d859d28aa3d3411184c308da4e6c7b7848f0e4e11ec7ab81190ce64bea261c42f009a51547a692711ee614ec1fb8f6b080a37dc3f691bb0ff221349db84c31ede11ec3b8945e8a1b37dc1d380651ece09e49c042339e5a093c7b9854113ce0aa47b48f4d12c63a1c11987850fca31f47b844e184da0aa47a6446787fe3dac2028f6907c23dd47a08f731e5a119c07541ad9eea3dcc796827b1bfe156408c81ad080a520c3be91bd28e614347b640659ed201947ba854f0552258c8e88f4d1d0e1d847b240659ed2119c67f826f1e9a01947b480370a2e13841548f748a630d0c13f451787e23da2270cf691aea1e8c3f38e870f0e119c285406580ca473c27040659e9a3da4032859708423dd4137851680cb01dc036928f00c913862a88f751ed2153401b824b1e820fc46ba87a30fba1f9c74391bb230e1e1c0548949046a560c15b86b900da13847b5860f25264712098c3f3006e35d495c81308a173cb47b4944b282609bc2858f4c8a2f3cb4ac08f708337084c0cd450d8a1a15f431086890ce614f41db8f6b07d2324c2028df700b63dc435a8b13113221448dd88591062356422081111e99143621d8f708a170b74a4f827e83cb07949344509807a00dc0218dde89ff13fc23b944889ff382ca6d8df08317190c0c544f5880a10b20bbc19104aa05da279c4f30ce213fc27a8a7289ff13cca6084b516a113ce5a9871b09fe29cc27984a9169a1984259868b0b2e2cf227fcb53115213cc5a9871b042e13f459e84a5169a1ebc9e0847f2d4113f604b85970cfa484427cd22320fd13d62798b5309ea085c04b91e3094e2d3227bd4c306d2480c65044f5967a12c4279d4c116a113c60238079291e03644a344ef842e4b92234c53d0d510f8e339803f05be19649ef87830a22217c11f406587c637dc7968f751e9a09bc2344063a78a019403144ed8906186c8ec44eb80d63352270c1e52425134626883f107de39e2268d13b07ea3972266cdef1bbe09e46f244cb89021b5225fd297245612942588cbc897b005c00f80b301310f8e1f183f107d63e2225dca15017a2842186c03f0cb21e143b2877d10160b7c186878909c21fa225ccb0711e1018e031938c8947112c977447785a623ca234c0350a8e45ac3c2874508d23da42e390d688d300d42a3916b0f0a1f949c093a308cf10d47b843e39bf60f8c6fe406f80d601ba22fc9a717191166420875e885b100c128442baae247bc46344238eda2c04209c0a9266d10067d1902287cf0f9c17383792b3d0f9e30a82e706f20abc20081e506260f9c71282508803156430a822b0bce3a7a1f3c5590d9e1b24201864311810f6ea0391f087b31b4c36694ba81234914b558bcb012100160028846871b00141c64307800a0c1a1ebc00523650f560028b3087a7001439e43c9800a47021e1c0052d190eee0029382853f00143b941f5800a07d214ec0050e75089e002875c842b001442541f3800a210a0f2c6cf0d921c0a0f1c065265506860ae87a483171a149914183a1fa3f741649094821b4c4c9dc40bd896a2762033c3db07b1006e2a888bb0a6d003e2b789752cd500160078005008202f41f884f709e605cc25d881b0fc60ebc2a280670036258c6b340bd80ce04346824067830604340338005001e02f427b84f30a9a062c68b8d0b02ea) (ReplayFast.packedGroup 6 0x148c71b41479c6e38fc21a84371c86258c6f140738cc62e62014c26b028e26cc1358029068e4a9c1d5826d20d601ccb7185551cea11fc8e8859b20d2419cb6f87f5047901ce4d98029068e4a9c13583ab04da41ac21b854d007a596c3ee91bd00e6127c0b4859b0a5a169c833809f047a105c83484c10ebe123c1f7867302a105a6b2d87df234e1f8c42f843704da045c6c383ef0ce611a42e6905512961b2c368822b1fee4082039c54f23a2419c04f965b0fc6217c3ee91bd086e01cc834823d0b364782039c54f23a2419c8de82e10b3614b420b841502d2130422086010ebe01cc82a42e18a9e0b8435686cb0da2178c45a954f20a905a62a791d120ce46f42a6821f072e105c20a8779098211042ae81690ce216641fe824b20ca204c81041698a9a124c31682c90d5a4154a16872700e70b940d6816927ae01cc9234151ac7213640a844698bf232d4a1643ab9fba09ac4d98029068e4a9c21b8fb1013a174436996e32cb61f748de811723a2173c7ec859b082a0e962208e9e868f155c09491ca805326cc135802910ae174436983a51fba259c7ec8431068d0e96b71826b136608cc24f89e704da11a470f402980ca26cc13592a700521534136906b18fa1f9c3c383a50cb25b8a1d2c06504da41ac0da935d0aaa39d436985a30b8e415408382c7074900a64d9826b091a4d742aa8e750da647442d185c712ce3f7495380651f86041c1d282b7005212121d2c43712820eac29f83e10842127a014c6d326ba51ac0144347870a13ca014ce750a5a50ac29286d30aaa0e4c1c8915b0cc211e40149325071109ae4d98eb90b663b742e58ee5022e474477087610146168424685d30fba1f8c42f91bd082e0e9449184c1045604547718e990c3e1c9c1358edb05ca06b415981690cda0d1c1c994d0874b3b2c03f8edd1dd615249c38fb7049e0e922e9cedd12623a622e5ce990aaa474477085b30ec23b949ae8edd04d615340218edb0da655748c587dd237a248c771847f00ca3c4c76585c785ce3efca8686b92a4516ce2e88e9904d63b6c3698e990466279c7738de31dd611a609484691c4201922d4d3612a891696212926e84e357ec138826b04ee3b122c3c43b09e515de2028ed88adf151c89e40b3811602ca2b5d2490152071c4d28c408ad30bd463c86890dc112fe25f94e68a73020493382d3057a3f1228cc6ff0c2e115228bd0430a1a4d5c80c450d84f248da285c95b02825a82277c5df01c645f4959828889c305d45b4446982e60fd423444c385aa19d4a9c44bf8fce1d1c49f401b80361e5c22e401b897e49040fd87170046165c2c781370036168ca46401baac6169c00d44bf8e2e008c25f801d11ed12fe2a780230db106160ee924d09e502ce05989ca8237085c2778185023511b6063872888cf13cc95888f0885b05bc80b43b5890201921d2cde31d320a1c76e437d9b12382a187d45123a61d82186c15f25a90c165fb9457165d0a9635588b484cf1c4c4ab423f9c4e39fc79d826d1ea508ce20188da801b0b7c23b800c80cf113c03342198e060d1c46341b7807e09e416c93ca835f02d41339166835b0b94a85419586ce494a094c5d12bca215ca608129139a07ec92041298ba20e0c094840313ce258c21682392802174415495e510ae045ca6085b508ba27340ff81fb243a4a0445c92412d860e4ca9195fd0c321b4c3a48731154228941d293fb0e1a23a20b7c2d51e9104a620189e7085a5004af28857298211744e681ff03f6487445c95232bfa330a093c097242104161528c4b0c5103a63a78765036a10ec09340d9841e1912031c9af133d017602e80e91d3203a412789e7080a01249bd8fe11fba1a2458587d100c602648c980d92c7e035c0528ad31fb2530421784be81d31014074810526f6121a082c0e900ca01747728ee3061a389400640e980ca017423d800d13ce093c23d803f0a960b7c07481290d120412094c2df007e37e2082c2df0a96093c4f380490f02216408290f91dce1ad4a2a906d0cca58fc09641058efe469c3c1885f0ce608fc31885110d5a1ad477294550b0a4d5483d8bc881d3101423d89e71dd243fc2b088250efe469c5738b1321d246ac10c846080bb01940ca847b001a06b416f854b0172092412789e7036e09ec074877d0f0a1e0c3bf91870eca217c8d38105025206d40d795531b2640ecaa08565047e266c318858502de17f42fd86b30bd60f5c10a805d0f820c3c12041298eca260c094843b02da43e4aa08103162643920dbc2df007243fc87d882507c606d43c283e90eca43a4094816d020506b64f38fe1032a06b423d800d0172093c7ee89670d6a13cc3448b0b2d8633420d6c9e71fc210ec7ee41959c4a121a098c54704f63a8a097c673162500360068e45080a236a006cfe3025e01dc87e806502e6061c09882b7032a44042a083f527b64e643c2800d060906560b992711dd6065436f90f3076e43ac1f58a88826301dc0c3806502e604bc87e813105ba435455781b707ea29b4880927103b904c603b818700ca43f40b9812f0262440493885531dd606d42438195150623c413f94d7117e077a0caceeb2dc609ec1549102826301dc0c3806502e604bc1fa939d0022121c49a8a8920e25b8c1378963220504be03283e108060fdc88090eb00b605cc7f1813b273a3aac61880110e7e)))) (q (q (ReplayFast.packedGroup 6 0x1e4401186a3027a0f840b68141298219341c491d50306313c2008ce126e6059a0c1c3892d52060c478835d1609186631e86850b2e085c9208717049e1c948f2921d024e008c31489c30c324f3405b468d85d252aa342c409030d0d4e35383528d031a044f8468390c24632340ca63096a299a33fc34f1c5119b61938a9a8ccf38cc04046638bbe1c342fa41479c16051c9314237a36a08da1d0c3a110d248a232fc4e52301024e09e80928cb3138c8c145538e16138c48940bd817a28521fcc36b17dd02d62a983f9286502b605680b508a918ee38d863a88431c6c45243498692174200ec739158d006e00d864b0ba1006e00d84210036196400e85a48cb323dc369801d869e007200dc5972856006c899465191b226cc11f842d04d63af41af8435086e0fc4aed8ea68c9f077c7d593d7260919260d3808989ce02222d0d2c910c10a7e07e917f053d101eb418e6126fa3e321ebc1910d260f5a1d6c35104f63b221a2d4272656073c327426d8e361a0a058cc61157a12a46314067875a093c8b180b107d2452c881810302da1924792901d22c2019c08c8477129a06d437c4067875a093c8b180b107d2452c203817d00ce09b476c406780d211f4033426d880e0eb41279163016209241f4914b02fa5a6c081817f20a615945739103076e455c1cd816d004601a43248f25203a169c024821f0fe21efc8468f3d0b421df43c187790f8a17e4a228345002102c680e86491e4a00ec1d6824f22c60124203910315ce092482988092b620b3c13682b708ee05bc846811506860acc058860b055a199c3f894cf013119261278407203a169c1268119007e440c57385cd85a605d419843ada03a101c89f83ad0b9a093408c95db220517361f785cc875b093c792913f22c60eb421b9160875b44fc1f7901d0086471c1d687df234e092482980bf2205101e80e8097080e17361279162880f101c89f8043238e440c1f093770aca09248294407a2060f84081840715ce452c8b185a71626213442a91bb0f0e253408c824920a618944b445a78a8e577a283cbed17a90abe9fe82ae885f0adc9a541a7885e2a4c0d38bd30952194227ec3790fb5062eaa4801b0315125627490e6885f53045f081a717a610bc2e684a717ce1c6c10b84fc885f2f840d38bd3094a2eea0d3c6591526069c217813d11e2534c23e81330282120490f878b05622e5c37a850717c2198c0a8442f8cb22a4c0af901087a35b3ca6f41a78ca21964549821111e2197c0d38bdb032619b432c8a930a06284c0af8bc7085e118422e92fd2cbe0f2c37a86fb28065af485e884908c620cc1ac88210e461b6caa586490c965434a429251175d069e47886591526284c0af8023061a2424aa2846f092a07fc0d386f50dfe19a4a448483090a22b411e89cb25c20f4403485a71e22239c5dd466d8cb22a4c10888f10cc713945e3465f8cbe1964549821711e22fa4385815f2022478c08f8141012e2e5c76c836b07121f3c8038bda8cbf1964549821184221bc232cd4c117c212d42598be71776020e330871b01051946a608be08b9b129c2548be711522a4a2e5c36b0c59169e23680c5178d119e233854f0b4d09fe13f85cb05aa1732322cc2d14691426b3b85088c772fe434543fb93da27c44ec89e107f6276a318c87f25e60a22316c70b0e0e4cf2245c2e70915024609e8090885f1174afe8460874710bca9f42bf82de01fc1a882bf074509ae4af826b04de09ec761431da64e4a8a170c2e10639186e45c9577048d1866296920b1ddd185eb55831c8a1b1434ade4131886604c2309c53d1cd9183e32f8e7088e70884409417788e605da133c64304cd182e05682608bfb0f9c7df41c983ee0722058c1ff016117ee02588a28bc70c841af45e194d21c0a139c2730e951756a0882028ba71bfc941459182de29f22c5c5910b1502c60fb80b0845308a498145318a620b722e7c96d062608622e6c2bf05ae3caa2e5c11900220af413f423d9176594a03fc07f02de08f475445c7973a0c8c5e445b39792031452745a7a61628aa2a7c54f08cd168e2368a15019627fa2a7c46d0196280a284c95117910226044933103d2201c41a44cd9eba47a488b449f89c6565223cc70b22610d7e54f8a8b093e2b6c23c8ae115ba278ca7884f30b82177c46787392d9a094c561897106bd13061b6820909ce170474a86e72435127e17984f3093e2b2c23c8ae115ba115c4f18ad50bba03949848a8a893f278c56e847915c21c2424f84f32c222a2c2e080c5259e2a7a24fc71d08f22b8456e936d0f96581c5458adf15862ac42c086930c4e4f6223cc9e315ba127c56f870d15162a7cb6185df01c613cc98388dd08f1127e56e849313c65b0c2798a8b153e237456183791db1124e3218f1888f316d453a8ac288d305cc032442d91b226cc0b8823e882f530420ac12908c10eae35e8a4e869b13341a6827b04ee394a148c2d3059a0a4219bc045082652a419b856a868f14fc752431b8bbe1d4c3ac91eb10d2310c2fa82390f690b8692786670a0109ae78e826d210d08f615f8e9684571bec80f831b05ca27e2007c3f9001d078e28494531c1e00c474e417d82fa078a0c1d0a1221105de8048e9d00723cc20b4d1eb0f9205da0a8c42d0305051e721827911be38d40a88b55028d0546a4f8e2b058e52a40324147828e) (ReplayFast.packedGroup 6 0x33fcac08437223a258c779407380e6409a0dfc111025b0aa413841119de6047c7f7911d0a2e53ec3be87812376216409681c720ee06fc2bb83b70222394488884410902225488f850f111244620e3d4fb0f022164441910b0902447c6ac9118837f3a44885412da9f61e0442c87850e9e1df48de85470076445409687bb013e1674a3893b528ba384c2e4953f040e064c2ee81bf19c646320b2cfef00960cdc728803516aa58fc15492490ad6442c294911d039a071c029892f09f6411448293811fde151c8688073046a05943be90a3230e1eac14d8333273d059628683370152012c4d29249039a071c64040738a1a02a47f782b70cd2012c86882bb05aa428c88f89a50f22059492488ad2d86497c035807327ed19a67f7808105a643422b5c04b0ad5122eac0911886f7051417a82f106f6122a32ec9b3198519467e68ed504f64302322c217192918fe1a1842a8c7326cc54641a38046068c94f93c48c6f507c42e4617866e0942308c5590bf917962748f1c8b4f158c2b2904a8b4b04542e7454b8a4e0914a854539a89608bcb41803b1e010c2e4c0925a858728cc88281a6857314e415c806505b20b0c7e1401186163f3400d801106163f341198fc71f86093c70484bf04963e92185c9631d2e1744185857d1f865b0c279854b002219d444285b28a971b4c7e581b91f890c2e18589631d2d0c2e2a5812906163f1a2a5c85312c63a5c1858fc713ce0fd4704430b886e3f2a0acc30b285e152c18540218046009401081588a97120478c400d801a01920a7c54b0b4d05360a6814f0e59164e0c881f48b1b00f44d6456d99a24a044744551aa624b2a276d43707e20df2089c0150225128601b83ae89373b4c4338de288b3170c8ff441f8b82319a05bc93d016d10765768ceb0c6d106e2ff942286ff547c24d878b093a19a40fe88b886bb08cc0c14063933e018c4d5431985b64e2a187cc4d15750a9633b817b06590a8e04e92f129d107563b6867b0a2d060ea28877b0ec105ae43e8fe082c70b4c15d8f6282c30bd41788375276101d638180db09a501b6036801b04661232036c5930e360e540fb8797003608cc1a787af2daa464434388a5090613b445a865d08b200b620d845c8057075474c401ba98211741518023075601b42a8802d003611fc4a186a106fd006e016807502c2006c0c1802b0b1a24e4a1c830102d6531a015c02b2ae20c3a03ac55105460eac016868d0056058400d818307220e4c1758eb70c9a0e248cd848100f21634135966508922c3c013402d8756060c0168403054900b601582a302c2008c12783ab00da1544125831906ba01d40b189d32a2a0ad4937862905da0e0406b8051137e107c016435d8056058400d802303060eac2a8835d083a0bb431f82b50bce330ca1c830f1271107615183ab0aa255e21aec02b0546058400d8183049e0eac2a883911d6e16341ae83812af10d7606b86508633060c1d582a593260eac2a885990ada0a8c2d2842500560584036935329020a941c982ec820b14b4308831880570a8c00d83ab00da060c2a8823300560e4c1bb837501ae1694326919b2a2a4d1c2248457110e2b5a015c2330546008c12785510756092c3cb846108ba0d741879217005649bc346810503fa06743c680d700a2253a1aec6fd0bca179c18cc61529e50c3e2c182530f2e118422e8183075601b42be956303f608041ca87050dea12845508749237e2892151c023075601b42a882a306f249043cb81f703f6117492192350c2a160c8ba42a3875601b4a60845d054655c40568260854753040c183ab0036058432596c30466093c06b857d061e0a8c4d9430fab7e2edc542830e8547265461789df01c60a8c38880d9063605ec53796be854719143368a7911ba2b1a0b0c6850b1e0a8c0b096c30aa20eac12593d70036008c0c1824f00da035c1ae85fd06320c5ca6086ff03fa080422e84550e32160c2c694c104d626cc75e84d515421d245128ad715e610d433c880286bb0a8c0b096c301ae1a141d5824b27ae006c011818324821e5c0fd845d19865364a48835c8547100c3424161804615441d5824b0c7215441d5824b00461a8c9eb824f00da05843cb894508ba1854a5582a30bce556c20e96070dea185a20ec02301ae107480741618aa20eac12580230d464f5c127806d0bfa19ac18c8161062e4fdc37f838101ae01440ad94c1083b117420e94ac8d471a3433589450d430bac9fb46858aa20eac12580230c7301b40c196710cd617f43cb8ace8c332c044c745d78b7e138cb4445c783ba0d7c0c284f302f606ca2c6d4c10756060c66144d591b205ec4d944018e7227821d5c59711b503662ef80e301b10d762f29562830727cc0c1835d07561bfc9b78acc8757060c1ae83ab2ce21a6c35c43ab86ba060c01186391e223b621aec24f0306092c1ae95910f221634908813d0046154476c82eb113e0e221aec1410b49060e342848106ba092c0c1435d8d0a165c12791e508fe1c9490e81270b1e006c09e80230aa215f4924858309aa221c0a094c108ba13ccab185d70bce18f419d835d2b12171c5c7435d99760eac43c80c519523c720c1c6850b2e093c392879123ca049c2c7801b004615443518619030604f406b83e102825304a28864d0712475449c833b11e253f47a387b70eb60c8c9d041838e4a)) (q (ReplayFast.packedGroup 6 0x5b0c49083832502035c0c281cd027e073c0ca8150839f0d6c24180291f560c9c586835e839b04a423081172aaa3c6422e91d12d8604dc1c1956303fe4a0406b818512420c2420a807f032b140494a418588ce28d41348f1f0cee3b9209fc5a30b6613ca094c4610ba2190c2e886d307b20d24ac583e10aaa521400d864b027e04a40998183039a13cc0ca95be827f04fc2e8864b0da60f642aa834926c6562ca42801b030a120423f852f0266330c22e83cb1285061600d85b5285e04a42978ea1090a073c4788bb705223bfc0c241cf8a5e12142058497198504fe20b85d10c961b4c1ec83492b161554a42801b039e04cea178097027e04cc6298251210a102a0e7c6ad225249047c3827103ee19ec2b641bd837a07a48c0400f801e3f920acc159081501ce1c780e3044d00f601e80431d4d001e2da837704260e14653800703ae40340e48893136608fc15e82d31f5e09d474b4007827a0d14023848106ee47c40e78385194e093c2da8249000e08043058317136609ac75e84350bc601ca003c213075a0ddc1a585b5070a080c00383930a1a4fdc27d927a8a1b553491185e089f716d49fb850904c619ec84544e1972a53145ba4023804618ea210c023084102ce01180b28343008c0d044df804618a2263c023129d123e011899c8917008c37644538046162a21bc023131110a601189be883f008c8c7441b80465232201c02312fd0f7e0118840875b008c84443518046243207fc02301fd0d3e0118d028697008c62d42ab8046317a14dc02313a9097e01185e6847b008c45842378046270a0adc02302b5077613782370cc907368309428838f0adc092807900c906961bb916f0f9505aea8e823482c70e2c2c9410d9fea10ec96f40999d8e058c0b5406989020172029c09908fe15dc02d805307c22b641f78cab02fa0aecb4d81dc80a70adc0238577038e155402990cd218e40d49ca87dd0fbe4d748dd880b234e18944a590c90ce201a489990cf0d9a1904086908f0c2a47c437284c6821b0d3c9c8920d091e432c1ef84530479014e2aa80470aee19ec15d8053008604341a3902a821b011c1a787910c2a47c408a93d7272a1f7c8d392310aba2b8c086853700d2069412f40538aaa15041a79041213a42a43c891f1109a0bdc8c3866f00a6253c2b9825f1da20aaa0e3c577221a411c021834721a5026612481cd008e016c2bb81c705360f8456c83ef195605f403490410cf65a6c04c82a912c61e440b68b670a721f0c84e429b9e1e150433d93f3208242a4ad8884d0002461c33782f705f207763c8909c839b016c2bb8ff11fca3ea47e98347007a0d2474d41c7a7e644320c2c08100b615dc2a0803f030a071c863867b0b99071e02d83ef04924f4415b82b90552193a0c2d10d0f9a434a084c29b00b6071c72381851ca6155c0948e351c1a472c2a080810ad2138423d81091c9906160e68de51c9e10ec14d805b038e391c0c284811caa19cc23e8e4d0bfe3834a11965910ed071e70681cd03ba071c1a641dd839a0a6c02d81dd0f0a1f946f2874d1c9d073606b96c312c6394c0e6829b00b6142433d8e34839b0a6c3448e0d053607341a584df07c211849f192ac839b38d414d83491ca6059cb429249039a393a1a5ce350ce20a6c02d8351010200fc1698e4f2a7207347248e530aaa0d2c0608e4b1c8e10a495d435189024fa4723429b853608cc723429b9c1a006c72a829b1bca38d416a944d0f0a1f94b2d8e4e8537258c729801b1caa383471a8e4f05aa4a1a147c39723fa3b4a0eec54129de4f546f241cd80b60204169803f2b961dfc8d385471f224a1c72a8e470ab2158420183f700b6392433d8b12838f0aa46f041bfa2060b2484c41a986a20eb414741658192154a096c71b229d044600d825081d309e413b8f02816b175415088d680e7107c634407184f218dc35b403385ee4f3a007c5771c1a003c7f88fd302f6155c119812900b6472c2b083f5030e25bca658a70801f15dc70680e91fd600cc1f583f500e63f9c02d8e9b016a0edc338800f1fd23fb4220945d0ff6006c42f841b1fe500ce0198111090215642b080711d3504461198ff31fda1ad401985b50dba543c3448cac81d303a423e808081d316d42bb8e0d023e05cc23d8ff31fda1b7435a80e903ba532c0c38a7e81d349c42b440738aee38341fa927100b500ce20183f71fce016c29d85771c1a00cc240847d2a1e06a47f5403380b614ec2bb8e0d010200cc0cc8fd280e302e47f681dd2996161a02dd0d100e201cc02d910b086a4462039c073223901c602d910b00e213ec040407392c6446402d910b00e202047798e0503ba10dc279405b882e447402d8071010215dc728817100663fbc2b482d30ab2572c2b091190f0a3bcc28680e880b7016c094911c80b715dc72883f72222016c1f0807101024dd47f740719fde01c408881bf2232105c0e3910a80e3258c03881651ca23fbc01a911d0a8e409c8b5878310be4464039910b0902447c63c82d51eed01ce2458fee80e301c406b811101ae3bcc2bb910b1fde1534096829a80e315dc8858047027a5b0c287807122322b642e881cd00e64472287c57722163fbc2a68ef3037e0a6e9ea87850fca0a6a27dc5351fdd01ce7f7938100e6504a14dcfef0a9a3bcc63e9118839b15dc885843708523bccb1f9114838f) (q (ReplayFast.packedGroup 6 0x9686f80690b3a0e6cb3c821f00ca4bac3be91990ef217e404d91930426011400f8025014a02a4831921506660ad49d493d70342548c1c0809f8f2e330a04dc78110b21df48de88f1266e437404d80e480e30124005801903ae45b487090d90b3a01840178fd52cf2437c12493d5026231444be90370efa081c2b29187237a517493b91a500e24ad40aa404980c2006400581d721c200bc7ea967921be592476e803b0092418c2cf837d013e09249ea90370efa1e042b2919904e601c491790c721ae0ccc1c983912a7a0ffc2238e1711a9027eb24818280e30e6401d824927aa40dc3be805f08e646648c3855f048217e4917810105ee51ba024c0190016592476e8061293a431c86e81b90091018600c800b013e592476e909103ae438401790df00e21df43c2878110b201a43a796491dba028c032858320c6018486e40a3ac923b742c190630b3e028c1ce94a68147436c23f90e311124372038c1d700e2438204fc0192122002c0178fd52cf2436404f8edd067a418c051916b007e019411882b7058213c486340a38146006400581d721c200bc7ea96790efa1e048de80cf10b223c486e80e5a8360e8a067c01921be002c0eb90e1005e069c2f585ed00d216741cd8fd52cf2087c6c591990ef248548fb86090c0a0a5486381f30ea60e0407c8a02813f006400581d721c243642ce839b212200bc7ea967921be087c6c5803b22da027c038877d0f0a1e048de874f10b251741e180cf28e246542e480e50d22081c07e85ed0bd649dc3a981f30ac618143bc4071a9f63f52034c565049240da02ed0c721c2437435d8fd521b24ba41cd81b703e225ac8cf806510ba0ccc2fc91f10f0e10bcb4140498032002c0eb90e10d763f54017967927aa1e0c3eb837306e20b6407882c1066601948f89090805f00bc4b18246805f3a3c19e92ae8033002c127840500d20174024868900320edc25e847d0166100c10e40198016093c034824900ba00640178fdf1fc63f747d38fd9044215940f3926c805f002c02e80190faa093c0348249043e00bc7738ead1dd63b84772856503ce11f4771402f8016279c02e80190faa04341278069075a53ec13d877d0efe46f48d3802f21f20654876856f162604c44be818f28b900bea7d878110b21e0c42f827b0f7630f487986b507b9006600589e7005e43c402e80b3003100be00589e71fc201743ea8ee90076101487d843109020d240be824f21fe150402482490d122b9c81e8565003204f40bf808b005e0fa403888ed27aa3a8c4be90990efa1dfc0d889a5237a469c48e858520de49dc9f34071845200a2017c03b148e476a00cc24f13ce43fc124903d0aca0174202848115ce3f843ea8ee90076040c87483e927be476c15b83450ed9002e2868e370016105c721400b9c1616d40a3802f1c82151c2868e370032387c0388de3009a04bc2408559247a0194060847b07c24bac71c8e3d058a1df41cc8563092217b48cc91bb22e60f1c8e283c10c0e180c00580ed04b104be71f850d1c6e01c46f1804d005e39042a385b51c8a4eac339831902124f3427f963f1a3638ea038c02f1c82006470f94fb0f0a1e043a788591c7e167c2868e37087622240da83b51c89018621d81b4805f14341198e36803300640308de3021200bc6f1850d1c6e38fc21d82a2805f151c722802f05b638ec2ce843300e101862868b551c6d006600c806128aa378a030c0611c761eec71f40618a1a38dc017847b035d00be2868e37076e38e4a7d877f234e151c0978e448033151c2868e37005e013c026916b1bc61df48de801900c2071471e43c3886647ca0e2c0651c8a143c2be868907c64ccc1f481c51c720f0c70b450f87c20f8a00cc019112238ac2868e37009e0194163804d1bc6151c31a8e3e836b06d401c8e1c8a1b14340eb8e428a1b0e9c2da81471c1638dcac08e3e87871104223945d1c750a8e24081870b8d07aea2e8e58831f081c93b40a18142063c0f5429d87860a74a30814d0f1d063e0718191031e18c212dc59f013a00c404285210e7e1d0c8cc877904e61a5412d422589ce49d441a886d23ce20cc3e4883f0e160e2cb59936b03220704349919d01761b04300822500e60a7407082a2882311b4a5784108a0b03fc17f42ab8c861c4c36a82ab168d13ee920920703ee4b8a276c0c50e2206f21f2c7570a090c760ae831c81d70f9407544a39bba4892010c0190041125e2a495d6882b1c2c32c422b8de608aa1ecc13d24890eb62da8ae886fb02bc251401180223f3a1a4c0671cf90c26422827e857b04542d842a98a821cca0b4c36102d108ae37e822a8523386c1be4275a9ee23c2138c209040e2842135c3812b6909a626d928884330e4c10c4247855200a2113c70d0bdd075ea6080fe8227091c08988b8839f05bc27641858c56158c7594137881604a69e78250822f120c678848681ff174409484611e3204dc0c296c30706035c07f8467039a28d207fc18508c2045c0948f1923a203fc0e681cf11d237ca0e7c2b7291217dc7d5807e839b3c8c7db40ff830a118408b955502523c6409b8cc523a211741548415027e06540e68183005210441ad95bf094e52245e080ff25ee14620e6c3270cf6196c099835e832b550433d867722bd06162308129022e555478c813723a20c24154845d082a093cab181ff243a) (ReplayFast.packedGroup 6 0x23455b88e518ba0244182408d811a06dc51a408d804e28cc086812703161c6c62e94bb0609009e0498127011a062c01385c324a5024e09388e5011b55b4013c1270126236c08786a5011a043c0f98abb01261a9446d810d024e12d41878a35004e1984932846f174a07bc8bb95610b5d043e093818b146a043425a80ff11ca29d44ee8a99155a233a049c10d021e49d4107871125ae024c5f8410f83e6049c08680ff146e062c51a84b1145212d451689dd02be1b74970921f120e11fc09c409383e6049c0868013146e062c51a84b11452043c05c854f096a024c4ee410f83e604340098a3701fe5b0c06b8f1c80271c4410792752d9a5a240649183106e20cc41a883f25ae1bac37385dd0bb617648c087c910421e7c40081e903da037c0708003087a10fc1cd83f30a7e043c10484c508324c3c3ff87fd03fa1dd414c869500261832104d05b15721062087c21f04460a02009c53f07e60e6c104878703fa4f6c1408223066a004c10e84190ff646f442f87dd092e249c087421d898a1194437849684131ffc43b8419092e13120fec79d0f0e09749ed828083e7043438885c103e6083c0fe927524fe5b34b448551106a4b5c1b185d90a7a1e7c4008bf1019210540b2843f01be000c1f982090dd20a02104c76304b907f635681270d4a009c109819f122e07641ca804b0de658fc0d141f3821a049c26089f703e602444ee41f3821a28ac27185c102da083425a935108b2154451a857d0c4209b20dbc4b50219049e0868359036e06ac0fe84c1024e28dc3529288824f049c5158379024e289c0fe81b7035604347fd84cc824f08241bc81fd036e06ac1ac810d01fe4a242728267146a12d425881f31196049c1af420986f204340fe8711036e0d64104928909b630d446e8bf284130d645138a2f03221a5c85e88330f924af450c41fd836e04345fb8a3301c606ac1618209011230ec62e875306f205a461c41b7836e28cc0868b2f2d8631741ac81fc836f06dc10e89f72d8628da10ec1b7021a1c4410e82292d862fec2ef80e30d1e311a114c1b716660de4592821d08ce4adc58a41b786b2043435681b724fe1a941bb810d06b206dc93f84e318661ce45f841b793ee0ddc0db421d821a083c51989f72d860ddc51b81b7836e286210ac64312ad07f61bb8c390d26083c9508c4483e730fc1869252821b2fd408681f318b22e5462a8a310bbe038c44b87392612218461b8b2d23d652ec0ce92070de64b8a086cb9518aa07cc62c85c10e1228c40fe8c3706ee2cb40868207259e2fd20fecb9518aa07cc62c873917e907ce5fa8a312d862cb41038b95021a315461d92b70ea630dc47f91eb0d3e13ea0f3c69303220e2c0f3830305fa07d4ab341e78d260e2c10a81e70fa60bec9b540a190fe016404e8031014107c6020800a83df11bc29581fd099d079e10383d6838b081c0b141b987da006ca9141b7944e1ce450141b5952a1b5a0d8cee91e4a3a9c7818def05aa0a1a01ec03d2a4e3ff20d0c44d2b2d063e92792a307ce492a0bfc3f121bd03ae2ef89b480d31014246404187c201dc0128041272a1f748c3817f00ca0e9c0eb806901d60adc04c82df0692092481e950d05ee56a40d040eb808201dc3d6802480d30f840eb80eb031e01dc01283a7049e01a20c7c0eb00ee009402083e1272a1f9c3c3817f00ca095c0c7824f27a2016ca4f935e831f03ac02083e100ee009412795f327d103ae1ff83e100ee0094020939501d61f7c8d3854d049240e2075c3e100ee009402080eb0b864fa2075c17f00ca01041f08077004a4f4416393e904de3a449ca87e70f0e095c0eb83ff0492063c0d880eb20ca424ca4f90c88363063caec9035293e40a2020c077004a05fc032804103ae0f847f08545075e1f743ef91bb234e025c124824f1f4e3f7c2b2923107fe3f5c8e284af1fba10d41af41af84fe0adc29894a0831f3ab40758ede82ff01dc012817f0a8a025c0eb83e1011e06c49ca8e9127d24f443ef826f031e0adc8d38249049e01e475693e510f6170c07583ff035d06c603b802502fe15141f083ff08123f5c7ef856328ee0ea431587dd161646ec23f8fdb0c4a09247d341afa0ca0cdc76f417f80ee00940eb83e11fc24e543ee91bb02fe092423f903d21ea18940d0c3ff21d1063e2118b010eda02a4245417f87c2075c7f08077004a4e543ef91a70492093c81e86b121fd05f6263835682b72fd4552832117fd05565b880c514c9046603286770231051e4d982d3047d04c68928e23209904be4f583fb13e213644f44055988621fc02a410d9f8228c2045c2c92125005600a801f01160a6a02bc711217a20e4432917f10661f248f5883f0326136c107838f0bbe218c07180731886481cb5f89bb270a21e402b8565013a030c29d829d04b5040e071820b07a504062df846d142d03f61ad84f3295e136c1d840ed9da61f8442c87e70ea21f748cc84390a863cd42c69465274e1ee407a93008137056c18b403f807e19ec9ee4071813601c48a240e589ca0f42067c3f50049028e0748e9c81370fd41f48e6280e30fac7394069a1be3f7c87f87a31dcd018620588da80bb199c0ba8b00809349ac87d402f856e1d02012c025049e002a012c0191faa002c86f9679005e075c8708061009243640388edd04920094034824d066e025c83181ef00b9))))) (q (q (q (ReplayFast.packedGroup 6 0x2444195813f0a121f14753878302d506762c1824b03ae422c12488d9279e25940d489b30c2621348dd83a528d1004e125824903ae160c84589b311b210b43448187002645c209ac0ab2872035406b9345026a012c0c6c393070200142e7827e826b02ac06a804b024d01e6091818d200604d4091818d0bf6400c109807929761bd4002810b033a22f4245823d125e533c088932c833b08040c6812320065b0c03c96850f2e075c085939f033a2c040cf8167035f05ec00e419f83ae5a1410987970bf622bc1a78e2f033e359456b85771651067e002932d169e11fc8588942833b4e7c03c8005033e2a140ce80410c31067e6b28cc2833b00149968a850902044493495510c31063609e80d682732dac7dd8b6e825f1704584412b80da52e2091c14501ad043e1c888bc821701ec1bb80d68153042c091407b81ae06743e586f306aa01ec37a81a52d0a043c09580a905c6533c153800527ee15ac4e081ae8257035c0ce87cb0de60d5403d852d0a3a14940d29685021e084c45c812b0c2e1a34a85927106f504ae0cd80d6824f0b7417a8004824702841b3928915f6446c577410fa98203fc53a40bb84d6001200ec35f0027004c05d8aff29822bdc00e84e509ae29ec0ed8af0803b004c05d8aff2d86004c05d8aff0142530407f81a7019229ec06b810f1de2004c0d380a101762bfc06483791592064400e9260821f0d9c1b080051592041e32590788177028400994c115ee083c0d380c90aa600760718aa68027004c08380bb021e028400e94c115f229e4230812309262bea091c70909d20db4090c49510d2223c9454107820e043e00985c30175041e38680a1003a004ca608a792d1e2a92061c67b0cee3c8400d8f24803b530400e80132d862bea00ec0c300260074a608107154904362078004820f028439c8897158e21849648970803b030c009801d021e041c0868ae4821f00740098aef021b1c743e3401d8186004c00e8aef0e3a2a8c39c87cb1589007600e870d0186170c05080c900261374348810d021e2d2490286c3111e22342ef875910ca03e42f883f308ae2a72087c3590f2d0436348870d0b862a941c785df0e7248141ea8ac706d2195400282e3157d041e38485c3074100760618013020e0e141bb94c115f60074552410780265a14a608af881970e0400240c3802602eea608a908027028405d80c9118a2324009820f0e222a042ef8ebb152e0e140ed8a8f09ae1cd41f28a868177028405d85c30c8e004c06196c31555030e05085c30c8e2344466820f08f2138cb4581651d2a10542a8883508b249fc00280df0bb6176429e879f06c658240fe8aa90c461dda05dc0a1041e02ec54b898d150102eeb6180138142004c2e188f110c62a02009c0a108da191c54080a101761394a78928906ce004a05dc0a10c8e29aa050d4c113d603fc4ec80a113ae27b41af80d70196170c2728f1c8143028438d96c313b227c44f689db0f961002050c0c313da0bcc4f58711017600144f796c313e2189c1af85bf09c602844f48691137a51d419c89e503c2223c3ec931b247210343a484630796558424e86ff0911028617989eb2d8627c41af84e313da16fc05d800513de189c06183e101fe11d48b0864d0766405489c93e9014213da061c2f308c102ee1c08797269e084c0a2840f073e067c09740a18bbe276a049c1d305dd0016a608004804f009c09088fc80e7488c00d96d4807349d441a886d23ce20cc3e4820f0e221a4c0e096b3031a46749b583651e6e4884061810729d20a5c3cd87990eca217c09584b50c65009e93a883523ce083c1128123031900160138005176e009c0868a030126043c107891b123e1c44039850500720d6458283e516e900e628280271736049c03988f10ce20014541810d1406024c0879275106a479c41987c9041e246c48f80a1172602ec5c5936b031a041c0e08039044902ee01380051506043480381b6814316fc2db85bb24ea20d443691e71066208440295b729661a44a9992990072048405d9221284217fc43791bd10161de438f946708d60efc2224073804e280c08781ab01422dd2002c027021a00140968b9100e623c495f84a5171901ce0138139173600140968b9111522e240ab966306b204345018093021e49d441c8865106647ac41f820f1236247c388862d16ea13842ef89bb240e01cc9c241398a0a00160138005172628d4093816d021a280c049810f24ea20e443288330f9247ac48d891f16ea13842ef89bb240e21fc33195dd0172159402c857f1df611b412d4005946a04340138a030126043c93a883910ca246c48f800511e22dd4aee8056824f04340138a030126043c93a883910ca1c449c28b74800b009cb618b9b0d2204f451a8217021a280c049810f24ea20ec38896a11722194c0028b74821f009c093810f2d8617ca087c10f0272049c01385a90f6d043e09381ab004e043c0864139824e06ac08680270272043e0878b9b09c62e3a0dbc4a9172104e60138bb6824f009c08688f109ca009c5c740a18126177c086820f24ea53144dd8833107221e493e88650a76024c2ef91eb10fe0164903859f04461f240188027021e1c6c086871111e2247c5cd821b216a0284a5d83bb06b20d02087c18b070a23c2039c0730b3e0282049c027034d0236063865e804f04340138a33024e) (ReplayFast.packedGroup 6 0x5b40de838121a62a8419293d717fd06f661281bd2b45009e06f94c10316009c5c1869300060834b428359093e2df2013c02711e106f66b28e6e804f037ca60818b17060d9448c8915004e28020c5cc230006236c04184a91839037e06f8c0b2982039460340df8316037c606418f8cfa236a0c5d4c101fe1c4c10a818b2d862c5a0c5c18b06b253046038a1b03ca2de206fca1b2982301c06f8b1701122de206fd4c103c2286c6048c0701be2de493f84e31805037e1ac836b2d0a2c5a064c0031855029661480a3019203844728b2306b202945c240a381ca028cb618b22814703245548c2901be00140928b85014613b206fd4c101bd00b607f846f005a118478b83cf0836492a016c02d2539039600180e5031e12d4555418f81ca000c25388db25f23082072c18f01ca00120c7c4b5031e0074b6181bd094e2c6a0ded2f909622c620c7c70f0192007410b88e5088619141ac81bd031e2e043e784a7023e5a845bf418f831e129c60e92f911b5063e47283590026140c07f928909b6063c5fe8323096200a46088079285d07966048269180906f634e87170a0603fc4ab863d003606f40f284cb030d079610b91e308c20054392922c837b140c04b846081cb140c06fc0ff25b9000e00180c9944612c425384b5143a287c97c80a08007000c6148b8501ca306446d83e10b82083c27185d71d7642e40648165082a49fc2a885d90bb620d406f83630a7a16243cf81fd10a903960018c29170a5a2c2718c1881c34afc46d40038006038495f8211181d038625a801c8007000c59184b1163212d42538a6b25f22c6a06ec365004d000e001864929e22df2001c089034e1c2c072933d0006038406f80c7267e139c0de85cb041e11e441a88010b7e175cb668551087e10f41f786e70bb2249c3ee87e701ba46f440587470c46106404284af2a56208a0f0d6090009076ea608b8283ab05ec23441d3aad600120e8ca8706ca2a5a025c04b000a238c22f8bbf030655ec57a41cb82120fd402d41c9828200120e0c50b0009003623b800c837f02842548a5682431c242df84e90241039610780e4804f064438484e70ed6009a0dbc1d7035208fc16b89b280d7075c035807900dd034e2ef838f0e121a4c0699310834b081c10280a0833f075c707827b1cb906760d48677136506360eb81d482ff05fc005417183ae3d8c795827b1d0905ae1c1800482cf075c7458f8f04f63cc20a1c1d7215a3b3c13d8fc6826b50dc2c894428267298c2e08a5e820b0dd4002401783ae03a400b827d1ff903ce0bd833081b7004c08840d585de45a400240b5828a0012057c577001f075c0078eed04f64432055d2dd0009029694480a389ca3062048c16f037d0206169808080df0afc4d9404b80260942024cc2b16e6321c46e8a6680470dd48bd4013a982004a00fc51b0a4a15c42ba85790046079200bc0a31dd9004e00b801f002645ec1a1830b279e0e44227844d1ad20c549f64013802e11841fb801307fa0ffc07f804b09aa04cc00e401f802e03fc02593cf04921db41a68725035d005e07f804b0026117423084410496092404880a500de005c1c88393224607241ba8379068622ac83f8005003e0c243928bb304ca14741ef833b02a1007e02580ff08ba1104009824b049202440528461002e0d0c1c883930392448c83f8375000a0de4037801f0dfe16b4ac19257003a2ecc04c8453000a03fc02580130a12134c193833b0091007e22a88b727ee497a00bc013002e007c22a80ad03fe07ec100925f1d7e51f492083950a3a02d438d94aa803f029400b81050492092c12f85590815005e02580130eda092c28b806f014a049c16786750156115437b86fd0b5a560c1ca94f3002e007c10b93d32d7655fa055c1ff03f6080475f80b51222001409f82d105aa3a6a037c0a50096084c48781a50f9601bc37b80ad0915024646c89650052422c49c809128d206740d440a5802655c43058454809b09bc15d82d31e95012e085804d0096029405582e72b3d02ae46d824900f20134a17810b22f6258c06b801d070223e4251800504de0262026c10b273e0132053c2ed05720012026c24901ae1e5c07f80790cce2c040b3817107b20072025c04b014e258c085804d273e017400e404d8096029c2bb81868097035c052937b2872029c02689630216012c449800501324afc5aa80a70492007447c826f0945029e24080a5814a01e409340a5814e13ac228807900d602940c6811d090d029603c80a7014a561c24640a780f201ac1c883930216029c10183110e022352053c1cb01ad01ae178827f0009012e06a80d7014e3122009ce9f0026075c124858300d6035c4d9804b0882024422389648123006c0eb956511b2422c2b194690fe646ec3a3884d125608fc24082eb2a4a078c0028589064e4fe2035c06b0b5615d422485e880d70244057806b089603ca048c04b01224e34180839301561bec18a89a88157012c1c981d1039602ac06a84270e0613240a140918492075c2c1912b09aa0072025c24903ae160c0b38939160202ac06a80d70096199c0b880910039004e09a81d70b06092c8458013136606a449c8393049223640b58005057e04542e7854b0b5617a406d844112ca51a40ced1b70c2505ae2c1824b0492075c0d489b3211619d45958939056e0e041c1819d05ee)) (q (ReplayFast.packedGroup 6 0x1ac1f38a7507060e44000860b012e00140d588f5003a049475782bb1d09000600280130036094402083e12116018c8548565109a461c0108125064208fc120848100020d1c75e404580d61b241f383590c86006c46d8013035600249e2825100ee01141a784130082068c0be8383004200140928327037501ae0d5806b0036004c07f80a304a20176209807900b9028e01088da80d7236c035808782da0082042c64b000901be062820701c630ec0b4875280d7006c009825111b6081c1ff807701fe24e41298643000613bc512876d263a192c61740498e2e1b7436a83830d3200140358501036e0aca010d4c101fe007401896c32476110c47280c90c8a012400280970e4a085c38b8021285e0ab403c806f090205444ab807f04ea03f2037c01d012e085c0c4814b285e01e401888e50192110c322923b0e4a008415694c101fe5b0c02488f104e2001438b83e10006078c037801b026d01be0d385df071e255c09a8291238e12843f38747010e0214071805910fe1e9c0b18bab03e9012600280970e4a50bc03c80db263e01ba018c01d019200c495f92f9298201245b58b71094e2d7a024c03125f201240518cfb094e33a2051c1a7285e047c95f836d01460554ac740a3834e4be404484a714ad012604b8031034e50bc06d8079298203fc52f8cf5018a07341198ca9036100c6a6080030bbe012401880a501462dbc5318cf917ca038c10391c90d1e332a051c0a50216000c2ef809701461704a17811f01b602a40688a6129922c42068c5c101fe2b9c2be8233038652bc0d840a98bbe03fc4fe8b6d15ce15f411385a10339028e05280a311e1029609e819a814728440019341178900c6024833325f253041f080030146029495f88f109ce00c450a84a7141900c62ef80e32d9a26eca6292750b6e00c441991eb18860a2402c922f2a260212052c09725f21c9404b80db257e170407f80a52afa001405484a70c4e28e41919102815313044ff40a5a57e038c10794f102ca13ca051c7110bbe4be405480a301c6083c3478cd1094e32fa051ca5b094e299a024c00325f2530405180a5009202a65eb84a717d5012600192f901524afc06884a7009103465b188dd14b502a664384a718fd029600194c101464be405280a91752129c5d840a9814a4be495f84c11676129c59b40a580061ce405292bf11e1029638884e706ca0644a17811f11f9028e04b8725012e4be407f80a5014628fc5d68c830b8250bc95f807901b62ce457380c5046606c2051c0a50152028c5d18c7518d6034a051c0a329d655f400240a384aa034c95f80a30caa2db2054d57d02a502965318ce518ee32145f280e302ae4c443d392bf038a2dba051d20725fe315a014c1d7002600a40d4806311b212fc75e4003a982000a01cd4b90009009e0b981f08007000c01c802701460de40548b8702820292054c0a3007202a40a0812d0192063c5bf40a98152000c013837706b200e45408a6b154e4aa405040c98b2e22a404b812902b102a6013800306ee028c01c88db010612a460e8b1b143e53c45bf40038072032400188d301be00e406486ad004e000c07080050e365a141ca80d103ee03940838aa701522a02083c005004e000c46d83f908a60af41a940e5964223c458e84d92d1627d2070c039019204ac00140df80720324b3180028193009c01c80a309fa598c052caab11b6020c0ad40a3807203940514039804e2884611803906b20ddc1bc8b1f0242309a01cc0c9004e042c5c18a2101fe029458f80c51dea0d9c1b68005037a041c01c40c99706009c61180ff0b8206f453a8038814b009c08592d88147309405280c880730324613402781be009c05180e11502062ca60812d11522dfc5bb8b83034e2e1c500803911e24afc0c7c4a516f500e63b584e70071062e05180e103b6032607280c881c3530407f8b8305fe062a051c02701c25b0c051923b11ca0504322818f02bb0014009924f02ba0c7417083e7036f00240db418f81c2530401380a30282062c61296c311ca191491d800517fe0c8c06b80288317039405241418026063a051d4c103ae2a9417f80a281c3009c0a080e100390506a608027028202845538aa5155653c45354141a982004c0a088db0cfa032461241418316085ca60867101ca39bcabe814118265a842558c1a8317085c009924f02ba4a8c37a839507120b948084027838e009c0c594c1184d071e0c594c11706009c0c581bd298230940f08027031606f4a608c25038e07941c18005064e010406d41e5838e006c06f818b29825b0c58f8361004e06f461280ff0e2e016caff94c101fe098c33d8b00838f037c0c594c12d862c7c1b08027037a309407f8717038e1b5c63c869b0d32137a0e3c18b29822884b618b1f018a009c0de8c2502da0e0c0028327024a2a840e380651aca4c7c03f41bda982309c3218f1911b5062e0b680a30316236a051c0e5014603220c5c50301fe0aac041802702b712a4610402781be1a4ca60818b004e0d8c0ad8003041a127c46d80831829056e06f802706c653040c5869302da06f446d859701063c64a918c1b0c422ffc35f888b0f7a079458f9609000a056c98641e594420d8c09041bda982288406f802706c6062c0de8b1f0243048460b41e1896e304a0dec6ad2982309406f802706c6062c2e0801301fe) (q (ReplayFast.packedGroup 6 0xb6c005903f1e2a2bd480d816d20060d72054c7e50e8a0424a7383f120923d7c86a40a380a653fc125801b0096011c00382b72d76048c036879703ae1c9405180a5198641cc13b827901861db2052d2412106566a051c00728a6471c11a87850fca0424661800f29ce0b3a029c04b008e001c128801300a61e5c04dc7250133548c046c47f01031e2c6614053800e0944009804b008e014c0038251048a075c2ad8089002623c40d3872500f21e5c34482f700060adcb5d8081140a3d1c0718711011a56fa040c953000e514c8b587830f8a1e143f28081034d014e002805327d2025e07893a5221d022638b89028103001c02d8081065626e465185810cea1e8c89040818212016c44090c68097011c093801b00de01a4025800702224f3c03ac79708161182037c00701b501a6003800500c6002c03282d9218e016c1f9941480970a8415b8047024e006c00380030222004c3cb818100a2192c0254051ab1a141c026c0211511012e47881a7000e07445028f47007e12cc43195e0808f011c125801b00a20134172800503ae045400383930c7e01e402581ad03be25b429684252ad2174c010816d09aa2a1422b865c8097001c026807903ae4f5c392804b00421354a608cc280970134172800503ae18e416a81a91519011e02682e5000e0944023925d08160e4c2d290b10341011e003825100a2013417281d7022a012c8f8879111220c4423f83910e4a0ddc6f6804680970134172800704a2152c0259585072222e2025c04d05ca014c00281d7000e09440098051022a0c44189822b07220e4c39280790c7e011c4d3861f1f56546c362804b2982060cac48075280e0f32029c005000e39ec16a800b07ea05fa028c04d05ca014402981df0036120a029c01b07d9014602686892a461e42026c48d05ce01340858080809b0e4c1c8800700a2123400d818705ce1854a8d81d7022218fc30e952306220c4c2fe8203009a047418f9519008d013610c8429132d011e00980072a3e0dfc72b845f0c7100fe8fc800b02ea37ea012c0fb0e1a0c6a003c03f000a236c03b81f1000e018c03c88db00ee07c401f8005000e018c166824f049215dc15d82d507c2011c029802507b61caa023c57703ae0f8403b8ef706921e8c8874025804a1e8c766400791b6101446d8097007e0134278806f000a236c03b81f10576075c124824f00060084193832100d205bca608089045a050c3288179000e277c6178001166a4ca4b618c7a800f011c04d8bb3068e001c8184089807e001402ec07703e2017454240698e560ddca8b404d91b601dc0f8803f000a11dc00d82d30576075c1f08249012a0084193806902160dbc040809900be3d6c79f804d00864cea040cfab090901a646d807703e200fc0028021064e0e4c124847700360b4c15d81d707c201a40a3863f02e101be46d8097007e236c2cb8689010211fc2788047110a01cc338800500ee07c415d81d70492023c21b871b2982020c1c89523057a2384001803104020c84037822d028619440448377000e235c058825520b902261a3833b205d01be01f800505760b3446d83e1034e01bc5d08ba70bbe48149c0408191b6025c46d85970492025404080832a46381a040c8db0b2e19c401f800500ee07c416982bb03ae0f84034814702e20d0c38d842a80df42ac7678809205901a60bb952522d61dfc8d3806f00d24e02037ce8b1f1a20247a2406b895a1a2a012c03f000a01dc01282cd05764272031c2cd0101017e568935e807f530401f840508c100fe01f824f08c201e403b81f1011e0f8407f952504920adc20f93d107fe1174220805f1d7a03a405680af06ea55c202fc2310e6e018a02ed3d7198500fe46d840511b6025c46d8095003a093c0eb807703e20f8415b824907fe4f4402f85a7007e19ec7c7805d27be09bc0b394551ea101a674680bf1d01018e031867b0261018e02e813080bf05d47c6405d8b4e52d201ec38f01c60a7a004d331107221948bf883323d61c242ef80eb2d7e038c9039385051614ec2b294650f2a469c25a85888003236c062963d007a00240008013040e09442cb801b046603fc00180e318760c6c0d89057195101166008187003900f60d580d70012000446d80c501fe00f40448ccf09ca37ac04480c5199e011401884b52cee036c78c4045806205ec774403d8002031407f8cf71952179466340098002236c1f080c5002603fc0d58077001203e43aa879f008a33dc1b6963d080a0ffc2048ca9198e3ad47538f21007a3c0c785828309d2025c7d98afd050a450c07b404588ba01dc06280f90eb221a4004800111b606ac06b844107c2004c07f840507fe102465485f11d6a3a9ca3d803d1e16017c1e282a91dd1002603b800111b6031400980f9011245fc41c800920ae42f404b80030062107402093d700de31948038c708013236c04b88db000203fc2cb95230ce206ac041800300620114004933700ba55bc087404580ee031407c875323d602241f0840507fe01142548ce8808b01dc062801310c6481c06c8253030a3af2000c00111b6031407f81ab0e2e41e403180690dae049c03c804480d303fc83c80690706001438b8079008e01fc31f931f02ba4f4a031c8db000203fc38b801304a2163c2ca848e808b49e449c400191b6004c00d82510082031402280ff1346) (ReplayFast.packedGroup 6 0x285cb3b81a501c6031c012404787c2236a014c029007e0134025857d0496006c00680d506b2005c15b9413006a572c3c187c50f0a1d3c001807906ea014c13d804700a2018c0d382630bbe166c1448e8923d61a0a025c00704a2004c006804b067e4f3c18584572a461c94adf404b800e09440098029007e102c5da4029807e0134034804b0496006c00680d507c2005c0038003072201e41c9837500de00a402a406f89322282025c03f009501a6001803f000e395c1f0804d002e0034125801b01aa01e41c8839306ea01a47088055801a03541ac805507e20142034c4990771014601a8017056e572c3c187c5000e0944028857d00c50146006907d204a4164028906280c700d400b82b72b961e143a78047071e1e0442c877d230e46642a39465274e46240ee88eb0d2606442ef918d0e1203d443083c923d61f246219369060e159c99a4055806a005c15b95cb0f061f143c287e50a8e462c029c00d1e0a3ac476e8ecf00a319dc0bd944480970f8400680070096094201fc017001a195c0298051000e08cc1288035002e0adcae5804d001a0bac02f86890026069c11c87850e8a0adc0018055007e0e048f5813f10c2198a02fc2eb003101563c187c50f0a1d1477381cd1f7205ec78480330659014e00b800d0cae001c1198251002601340288035002e0bac344805507ee017c9e68053034e16fc00b82b72b961e0c42f85472a72476c50a96770a220e1c317846d1e19017e026805100aa08cc00b82eb0d12001c128801300b75304010816d2b7d0156119801705d61a24003825100262ef45da93cd00a7073421d819480a3001c1198251009a005c00694b90902195c02983e1002608e40068007067e01441c18e6900e21ad450b4053802e08cca5c800704a2004c1d38035056e151c06781a70b02285403e833080a3069c00185df01c60e0c43f87a123d61a0c5f5404f800e006c268404d800e061c0ea801c80970cfc72b40438702035a00fc67b0661006604980d6802f001400680170096001400b805503ae01e400383910032013c00d81112982036c00f4019800a005c02a82330085005e002800d002e029c8b480530902014200bc0070afa094400980050722005c0eb801900f2013ca60801f803e026c30d8112802f004c002800d000e00642408017052100660038019030e0fd40ea804c809745a400d804a80ab003413f801b00bd014e0038109059a002a028c0070afa0944009805105820aec5934051806a001c2be8251002653bc3be91bb0f0a1d142a0877f234e1da43c187c5001a0144166867b02f6427c9e782f7065d0146009800d0f264242027c00d000e01fc04881cf0f4604d200cc019001a001c00582d31be9012e02d82cd0582425a021c481001a05bc9974017802653bc3bf91a70f0a1d143be91bb006a1504006816f0ed2005c04590ea80330aec1638064802f0fdc19f400d802e00344b18043000a01e4085939f0096018c0938b010ab20062025c043001a042c7d58079002e08cc003839107265304128861d030e004ca918080803308cc031801900ca075416c805b02760304864400d801a010c00b8481000a08cc003804b00c6046c037801900ca075416c81cb0099012e00686150086005c11980070c220e441c9951b04a2548c27c400d8086005c1198007001a1e5c093825108fa004c34480a3022e330c109917708e248ca006c043000a005c119800707220e4c128861d001a1c941218311009e04540a489a506a2501c07788ee8087010c00b804b00a201ec09194bb04260bd437a81d90cfe18540ff94cf24a9014606b804b8086569c00b82330086001cab58251002623c402582e9036606bc926404b802e010c093847d046652e4003956b04a2004c02593cf0f2e250c661404b802e08cc00382510026010c093847d297255ac3c5809e808f038c07380cc8087075c00b8233000e094400982e705ca0adc0a782310f061f143448043003201940b98391004253045754043800e061c119868904a2004c0d38359056e0e441ba8381070623c400181a50bbe010c17b8161008e00841928a1517622fac071870903cd011e119800704a2004c1bf8a8c80870ca41958175023100fe2ef8054802f00fc00b8047000e52ecb4282132d861bcc021813d00f2012c08891f10f224fdc18893431165012e3cb80ff000a025c0548cf3131d010e093806f024e006c034403f802e051415b80170356011c0038127003601bc20387830fae1e5cb42818700a20dcc0038187034e03fc00e95bf007e16fc26893e8802f012c08a804700a61e4403a824b002e001415882ad03ae010c04b85270a5a147c210859900f60f8416796d70ed9005e03a804b00a61e440238007056e048c0eb9453238e08d43c287e5002e0224051c16d00423b62044c79700da15f4001828d011241e405182530159005e00382cf069a539c007c017001d02b63cb806d0afa069c25d85df240e47ac430918d17a1028e49c8513034e23c425d8c4f0bbe21e45d18be315222f640c9810281131e5c036857d00060a3415785270a5a147c212808904c6008449c81a711e212ec5e880eb17462f8c7c5810280eb014c0038251279e011c03a40538096011c029801b0496028c00281d7008601e4054c2cf05aa1db2021c005012e010c0eb91c7000e45ac3c280a9059a)))) (q (q (ReplayFast.packedGroup 6 0xc40b6801100b6047c03c8cc3002a15f4119801b049653fc8df8a8504a6008a00ac00f0d5a000c018816d001200440d3870904a208e49fd85bf2b7d00460b6800504920172007c00f00120e44356800515d6256c0af82372d4202cc02988bd123a02da007c98f00131ab446d8009001705b4018400991b6165c1c9890b0d5a01cca91860f07220014018800704a2018c02d4007800a01041908ba309522e7a002d4c101fe000c002857d0466006c127824b000e002c1d580110012415c46d802102da003c0978680801303fc0088007001204ca008c019006d003e00080ff00b612d403c84d504a646fc05d8b708013000400780210011003e00080ff000e016c03c84d504a6003c8e491bf01762daa007c0ff000e33d45b68cf90196170400c876c80170014127800b001e074c050400f942205b425a800f1429002e07f80050036092c0038003034e093c119857d01c6004438880d906365afc05c800b004200544c7821715d50056002824f03a6003a005c4b302f6002a008c24f04662f94008802115222ee410b801523ca4e4c0274011834e1c2400185df003615f407f816d001e2f8c66194ff0bea54845d18865006e009c357838c801f006c2cb9338800f05ac38b80a520f20192002c0ff0156000c0028007003e003c25a84a7096202840108a43042e0724b50400f803e236c010816d041a005c2ef80250b823aec46d83e1002603fc128804102ea00ac02180450022159403c862b09ea003a012c0390d01005e01c8a648023011400b804d0021007e07f80ab002603fc099803914c2007c5228021077a4f5c51d8325006d007e52f80ff0b02010a003c005000603fc01c88db015600040108007003e004c128808f012a0d2c086401f896a082c0098b7116e61fac994400781fe02ac010820b0002004c1288077000e009400f80790319009667a932919f1002676c816b000f032c0828138800b0014010816d000e284401c80bc800f000c002802102da00e40038cc3096a24dc49d80ff001202ac5f54009834e00841f0800911e2015406580b50dea016cb55890680130374004400780720014010816d17c603fc003808517ca007c00b808d2a4200d200fc01f0019001601c8005042e070200cc02b004a00f425f8018806b00ec02386bb006d008e0f191c707c207c401b804b004e514401f8035093600a41cb82230e4203b404e87e700b20a4a00fc1750cf6007a002c023000901960da800480c70adc0894061856e18fa003c0071615017e15b8bb280b7001c47c4055ac0e0012029c2b72a09014615b89de809f001ca88404d85ca0012025c0071fa9011e0038fdc808b001c79d4043800e406201fc0071d3100f60038ffc8077001c7e94037800e3f8201ac0071f6100ce0038fc28057001c7d64029800e3e9a013c0071fc500960038e18803f001c79c4019800e407200bc2eb00090046003901900ce00443d98fac801b009c032400b800e002c7f08fe300563f5492c8037086a065c35a85151259001e003800d002e01e40534017800e010c00b4007800e007c11994530032002c006801b004a38b46f38e5f033e19dc476402591b60f84028401f83ae001c12880130032005c15b800d003e00a429c877d0f0a46f43f2802507c20c2c0038441088e37a4a768e5d03d6379a014c01f07ee009600f800700a6094200fc00700c2007c24088db07c2003406a8689000e094400b80252982004c1c183810972016a012c0070032002c6f58e771ce6398c01d84c2803f001c12880130032002c00b82b7001a087c053818722ca08bc3be87852332069c00e801f008a380c2518873013a51941c1838111e206940c88101125228240a6803c804752e44c7401f800e094401180168033075c00c801b007e006400b8025009e0adc9e8803f006a013400c8025005211fc0194019809a005c0068019008e00d400b82b7007e471c11a87850fca00a400f804b07fa116c22394e70a65012e01f8025008e00d400b82b7238e08d43c187c5001a092c0254047804a00fc01a8017056e471c11a87850fca011c57380f2805300a400d8029004a001c01f8e67006a005c15b91c7046a1e143a287e5008e092c0bd8e5a808f4384a73910280530094003803f1cce00d400b82b72a4a00a411a87850e8a011c9e88199224d014e006833e8067005c15b9525046a1df43d5800704a2003485691350066584a028c1f9002d00fe012804d000e08cc240825115ce1a2401f805107ee004c5de4051804a0134240823315ce00d400b82b7029e03cc014403f809a12041198689004a2b9c01f80170596051409f403f809a005c006805f0cad007e01f801f0496006c012800d002e0adc01a91c7046a1e0c3e2852300974384856904f227e0be4152401f804a00d400b82b7000e5494268941321c244ec0bd801e807f0134240803e808f3ee48a34029806a005c15b800704a2004c117877f234e1e143a2877d2376009487f8541005100fe003823304a2004c0128ae70d122f22014d0ff0ed243a2012c029007e00d400b82b72b961e0c3e2804d001a001c02380250026036c13d825101aa236c9e6805306ba0ff4ae7817b1df9009600380250222006c01f804d11b6102c2bd801705d6554405187970131009600680d50052069c2df8017000e236c78c800300420e041c1816d11e2) (ReplayFast.packedGroup 4 0xa400582510b7216f4110823b04661db44d9803f1d1e0e4c030828f0c0200ca007c8db0042001c00080090026003c00a96c316da2cd49eb8b60802b004c67c8c7b27ae33aa007c8db004200241d580832a46221463784a918ed0026a60800880170104088802680131ab446d800f0016007425a8ca90011003e35688db0016003c001401196e22dac04184a916bd003e071800f003a082c00388db03ae001400a81650b8a33d401b83ab0642004200ac0070026005412883ab1999005600e80070026001412780410642004451293d715810046041952318da12a4639400f8006001c46d85c10d5a00c410581d7006e05ec994400983ae00141938036800f53040038a110012285425a80210962281a004c0071422236c010808309522832003c00911b6000c010816d07c2001c0d38cc3001e12d449b893b17d65b0c4788057005a2f72007c8db00420024008805b00f2001c0028be317ca0c9cb618411007d002646d8021000e165c041888517ca12a45eb40078012001c00786ad000600c400886ad0062082c07181a70e1203fc18d917d02f600d2007c0070012028c4c74007801201b438d800f12165a1447896630d5a001401883f9005e01cca9189a9000e0942007c00900da598c38d806a8013003c00481a70e121ab407f80050006)) (q (ReplayFast.packedGroup 3 0x28ea002c8db00120012003d4c1000e236c000800f0082000c010800d002201e406d8f19001628f2007c8db010e000400280a10642003c002800101420c8446d84a9002201440418a388023001c000801327ae06e41de400f800229840dc8a3a80130c9c0104001a982002400388db000200540078011096a0082008ccf72d862daa007c00f002a001c000800911b6001401083210082004406d96c31e3233ea00ac0150e1a001c00488db03ae0014001802101c6177c0b6820b096a0c9c3478041001a036c66596c320f2017c1308048802b236c00280030042003c190800d00f2002e020800707c2075c0098005006e) (q (ReplayFast.packedGroup 1 0x236c001800514ca00840b694c127e9001600188db0002530438d83ab1216021c0df8a5e8007530446d8007000a00840068079096a000c00080110016) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33133 : (runProg 6 (evenMask 217) (s33133,get4 s33133 0) p33133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h82 h84 h86 h88 h92 h96 h102 h104 h106 h108 h110
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R (R Z7261 u82 82) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4784 u72 72) u86 86) u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,(R Z5441 u87 87),Z1854,Z1854⟩,⟨(R u49 Z2921 49),(R Z6744 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z163,Z3866,Z7465,Z163⟩,⟨(R Z1099 u24 24),(R (R Z4937 u86 86) u87 87),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u106 Z2182 106),Z5700,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,Z6885,Z3108,Z3108⟩⟩,⟨⟨Z406,Z4168,(R Z7686 u92 92),Z406⟩,⟨Z1350,Z5056,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5959,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6998,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4492,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u96 Z1538 96),(R (R Z5322 u86 86) u87 87),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2664,Z6347,Z2664,Z2664⟩,⟨Z3491,(R Z7124 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7295 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4809 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5498 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,Z6782,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z3911 u86 86),(R Z7584 u110 110),(R u1 Z211 1)⟩,⟨Z1262,(R Z4960 u87 87),Z1262,Z1262⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z6909 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,(R Z4262 u86 86),Z7732,Z460⟩,⟨Z1397,(R (R Z5099 u87 87) u120 120),Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z6035 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R Z4606 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5347 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6519 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7172,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,Z7343,(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R Z4859 u72 72) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R Z5554 u102 102),Z1977,Z1977⟩,⟨Z3002,(R Z6826 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z257,(R Z4046 u72 72),Z7630,Z257⟩,⟨Z1293,(R Z4988 u120 120),Z1293,Z1293⟩,⟨Z2295,(R Z5807 u102 102),Z2295,Z2295⟩,⟨Z3200,Z6938,Z3200,Z3200⟩⟩,⟨⟨(R u106 Z501 106),(R Z4314 u87 87),Z7773,(R u106 Z501 106)⟩,⟨Z1471,Z5151,Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6119,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7056 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z695,(R Z4710 u120 120),Z695,Z695⟩,⟨Z1786,(R (R Z5384 u86 86) u102 102),Z1786,Z1786⟩,⟨Z2768,(R Z6615 u110 110),Z2768,Z2768⟩,⟨Z3579,(R Z7201 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z113,Z3826,(R Z7423 u92 92),Z113⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4899 u72 72),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z5592,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3050 127),Z6848,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4100,(R Z7650 u92 92),(R u15 Z305 15)⟩,⟨Z1310,(R Z5028 u102 102),Z1310,Z1310⟩,⟨Z2358,(R Z5857 u120 120),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z6974 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4406,(R Z7851 u110 110),(R u79 Z550 79)⟩,⟨Z1508,Z5181,Z1508,Z1508⟩,⟨(R u49 Z2596 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,Z7104,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z726 15),(R Z4739 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1818,(R (R Z5412 u86 86) u120 120),Z1818,Z1818⟩,⟨(R u63 Z2824 63),Z6716,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,(R (R Z7236 u82 82) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R (R Z7268 u82 82) u110 110),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1863 104),(R (R Z5451 u87 87) u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2930 49),(R Z6751 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3875,(R Z7485 u110 110),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),(R Z4942 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5753 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6890,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R Z7693 u110 110),(R u1 Z415 1)⟩,⟨Z1361,(R Z5082 u86 86),Z1361,Z1361⟩,⟨(R u49 Z2509 49),Z5979,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7006,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4506,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1551 u86 86),(R Z5327 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2671 u20 20),Z6447,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3498,Z7128,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R Z7320 u92 92),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,(R (R Z5506 u87 87) u120 120),Z1929,Z1929⟩,⟨Z2980,Z6792,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3990 u72 72) u87 87),(R Z7593 u110 110),(R u65 Z226 65)⟩,⟨Z1274,(R Z4964 u87 87),Z1274,Z1274⟩,⟨(R u44 Z2249 44),Z5784,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3166 127),(R Z6916 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4279 u86 86) u102 102),Z7740,(R Z482 u42 42)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5106 u102 102),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u113 Z2532 113),(R Z6055 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R Z7038 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z660 79),(R Z4638 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u42 42),(R Z5357 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2733 113),Z6547,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,(R Z7177 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z7352,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4870 u72 72) u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2006 104),Z5573,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3008 106),Z6830,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z263,(R Z4059 u86 86),(R Z7634 u92 92),Z263⟩,⟨Z1297,(R Z4999 u120 120),Z1297,Z1297⟩,⟨Z2338,(R Z5812 u102 102),Z2338,Z2338⟩,⟨Z3210,Z6945,Z3210,Z3210⟩⟩,⟨⟨Z506,(R Z4346 u87 87),Z7795,Z506⟩,⟨Z1481,Z5156,Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z6139,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩,⟨⟨Z703,Z4718,Z703,Z703⟩,⟨Z1791,(R (R Z5388 u86 86) u102 102),Z1791,Z1791⟩,⟨Z2778,(R Z6659 u110 110),Z2778,Z2778⟩,⟨Z3589,(R Z7218 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R Z7428 u92 92),(R u65 Z118 65)⟩,⟨(R Z1075 u87 87),(R Z4905 u86 86),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2105 u42 42),(R Z5624 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),Z6855,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4114,(R Z7658 u92 92),(R u15 Z317 15)⟩,⟨Z1324,(R Z5044 u120 120),Z1324,Z1324⟩,⟨Z2368,(R Z5861 u120 120),Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R Z6980 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4420,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,Z5186,Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R Z6228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z7108 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z732 15),(R Z4746 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1826 44),(R (R Z5416 u86 86) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6723,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3642,(R Z7240 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R Z7281 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z785 79),(R (R Z4795 u72 72) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1892,(R Z5468 u87 87),Z1892,Z1892⟩,⟨(R u113 Z2943 113),(R Z6755 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,(R Z7568 u92 92),(R u84 Z181 84)⟩,⟨Z1239,(R Z4948 u86 86),Z1239,Z1239⟩,⟨(R u44 Z2191 44),(R (R Z5758 u102 102) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,Z7702,(R u65 Z434 65)⟩,⟨Z1381,(R Z5086 u86 86),Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z5999,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7012 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4574,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5334 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2687,(R Z6463 u92 92),Z2687,Z2687⟩,⟨Z3506,Z7136,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7330,(R u1 Z36 1)⟩,⟨(R Z886 u20 20),(R Z4822 u72 72),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1933,Z5522,Z1933,Z1933⟩,⟨(R Z2988 u42 42),(R Z6814 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4010 u72 72),(R Z7601 u110 110),(R u65 Z237 65)⟩,⟨Z1285,(R Z4970 u102 102),Z1285,Z1285⟩,⟨(R u44 Z2259 44),(R Z5791 u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3185,Z6922,Z3185,Z3185⟩⟩,⟨⟨Z486,(R Z4298 u86 86),Z7746,Z486⟩,⟨(R (R Z1420 u20 20) u32 32),Z5113,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2536 113),Z6079,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z7043 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4682 u120 120),Z686,Z686⟩,⟨(R Z1737 u42 42),(R Z5361 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),Z6567,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R (R Z7190 u82 82) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3795,Z7368,(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4877 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2013 104),Z5579,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3023 63),Z6836,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4063 u87 87),(R Z7640 u92 92),(R (R Z294 u72 72) u86 86)⟩,⟨Z1301,Z5019,Z1301,Z1301⟩,⟨(R Z2344 u110 110),(R Z5816 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3218,Z6963,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z518 15),(R Z4356 u87 87),(R Z7812 u110 110),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R Z5161 u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2569 113),Z6163,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z7072,Z3380,Z3380⟩⟩,⟨⟨Z711,(R Z4726 u120 120),Z711,Z711⟩,⟨Z1800,(R Z5404 u86 86),Z1800,Z1800⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z6691 u110 110),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3595,(R Z7226 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R Z7433 u92 92),(R u65 Z129 65)⟩,⟨Z1084,Z4911,Z1084,Z1084⟩,⟨(R u106 Z2112 106),Z5646,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4126 u86 86),(R Z7665 u92 92),(R u79 Z344 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5048 u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2372,Z5865,Z2372,Z2372⟩,⟨(R u63 Z3247 63),(R Z6988 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,Z4448,Z579,Z579⟩,⟨(R Z1524 u32 32),(R Z5190 u120 120),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u113 Z2624 113),Z6283,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7114 u92 92) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z738 15),(R Z4750 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u44 Z1833 44),(R (R Z5422 u87 87) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6731 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3649,(R Z7246 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7290 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z791 79),(R (R Z4799 u72 72) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1897,(R (R Z5479 u87 87) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z6762 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,(R Z7576 u92 92),(R Z189 u72 72)⟩,⟨Z1254,(R Z4952 u87 87),Z1254,Z1254⟩,⟨Z2235,Z5763,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4255 u86 86) u87 87),(R Z7727 u110 110),(R u65 Z446 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5092 u87 87),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2524 49),Z6023,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7025,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4588,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5338 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u120 120),(R Z6491 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3522,(R Z7167 u110 110),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7334 u92 92),(R u1 Z40 1)⟩,⟨Z917,(R Z4832 u72 72),Z917,Z917⟩,⟨Z1943,(R Z5529 u120 120),Z1943,Z1943⟩,⟨Z2992,(R Z6820 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z247,(R Z4034 u72 72),(R Z7619 u110 110),Z247⟩,⟨Z1289,Z4977,Z1289,Z1289⟩,⟨(R u44 (R Z2263 u42 42) 44),(R Z5803 u102 102),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3196,(R Z6934 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z496,(R Z4306 u86 86),(R Z7764 u110 110),Z496⟩,⟨Z1465,Z5134,Z1465,Z1465⟩,⟨Z2541,Z6099,Z2541,Z2541⟩,⟨Z3341,(R Z7050 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z691,Z4696,Z691,Z691⟩,⟨(R Z1761 u102 102),(R Z5378 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,Z6591,Z2757,Z2757⟩,⟨Z3572,(R Z7194 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7413,(R u1 Z91 1)⟩,⟨Z1046,(R Z4892 u72 72),Z1046,Z1046⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5583,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3035 63),Z6840,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4076,(R Z7644 u92 92),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,(R Z5024 u102 102),Z1305,Z1305⟩,⟨Z2351,(R Z5829 u120 120),Z2351,Z2351⟩,⟨(R Z3226 u110 110),Z6970,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z539 79),Z4370,(R Z7837 u110 110),(R u79 Z539 79)⟩,⟨Z1500,Z5170,Z1500,Z1500⟩,⟨(R u113 Z2575 113),(R Z6196 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7096,Z3397,Z3397⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4735 u72 72) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1813,(R Z5408 u86 86),Z1813,Z1813⟩,⟨(R u63 Z2808 63),Z6707,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,(R (R Z7230 u82 82) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,Z3854,Z7442,Z152⟩,⟨Z1094,Z4917,Z1094,Z1094⟩,⟨Z2135,(R Z5650 u120 120),Z2135,Z2135⟩,⟨(R u44 Z3090 44),Z6881,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4142,(R (R Z7682 u92 92) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,Z5052,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5871,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z6992,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z584 44),Z4466,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u96 Z1530 96),(R (R Z5315 u86 86) u87 87),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2635 113),Z6315,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7118,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4758 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1847,(R Z5429 u87 87),Z1847,Z1847⟩,⟨Z2912,Z6737,Z2912,Z2912⟩,⟨Z3665,(R (R Z7253 u82 82) u110 110),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7262 u82 82),(R u1 Z4 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4785 u72 72) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z1856 104),(R (R Z5445 u87 87) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2926 49),Z6746,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3868,Z7466,(R Z164 u20 20)⟩,⟨(R Z1100 u24 24),(R Z4938 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5703,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),Z6886,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4170,(R Z7687 u92 92),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z5073 u86 86) u87 87),Z1351,Z1351⟩,⟨Z2454,(R Z5961 u82 82),Z2454,Z2454⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6999,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4498,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 Z1539 96),(R (R Z5323 u86 86) u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2668,Z6411,Z2668,Z2668⟩,⟨Z3493,Z7125,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,Z7296,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4811 u72 72) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5503 u87 87) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2966,Z6785,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z213 1),(R Z3974 u72 72),Z7585,(R u1 Z213 1)⟩,⟨Z1264,(R Z4961 u87 87),Z1264,Z1264⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z470,(R Z4266 u86 86),Z7733,Z470⟩,⟨Z1398,(R Z5100 u87 87),Z1398,Z1398⟩,⟨(R u113 Z2529 113),Z6039,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z7035,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R Z4608 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6523,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,(R Z7173 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,Z7344,(R u1 Z45 1)⟩,⟨(R u84 Z951 84),(R Z4862 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),(R Z5555 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3003 106),(R Z6827 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z258,Z4050,Z7631,Z258⟩,⟨Z1294,(R Z4993 u102 102),Z1294,Z1294⟩,⟨Z2300,(R Z5809 u102 102),Z2300,Z2300⟩,⟨Z3201,(R Z6942 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z503 106),(R Z4318 u87 87),Z7774,(R u106 Z503 106)⟩,⟨Z1478,Z5152,Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z6123 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z7057,Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4712 u120 120),Z696,Z696⟩,⟨Z1787,(R (R Z5385 u86 86) u102 102),Z1787,Z1787⟩,⟨Z2769,Z6619,Z2769,Z2769⟩,⟨Z3582,(R (R Z7215 u82 82) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R Z7424 u92 92),(R u65 Z115 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z4900 u72 72),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2083,Z5594,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6852 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4104,(R Z7651 u92 92),(R u15 Z308 15)⟩,⟨Z1311,Z5031,Z1311,Z1311⟩,⟨Z2362,Z5858,Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R Z6976 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4408,Z7852,(R u79 Z551 79)⟩,⟨Z1509,Z5182,Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z6223 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4742 u72 72) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1820 44),(R Z5413 u86 86),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u63 Z2826 63),(R Z6719 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R (R Z7237 u82 82) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R Z7269 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z4791 u72 72) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1868 u108 108),(R Z5452 u87 87),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2932 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3876,Z7486,(R u84 Z175 84)⟩,⟨(R Z1154 u24 24),(R (R Z4943 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5755 u102 102),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6891,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4178 u120 120),Z7694,(R u1 Z424 1)⟩,⟨Z1362,(R Z5083 u86 86),Z1362,Z1362⟩,⟨(R u49 Z2510 49),(R Z5983 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7007,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4510,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,(R Z6453 u92 92),Z2681,Z2681⟩,⟨Z3500,(R Z7133 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,Z7321,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4817 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,(R Z5508 u87 87),Z1930,Z1930⟩,⟨Z2983,(R Z6806 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z227 65),(R Z3994 u72 72),Z7594,(R u65 Z227 65)⟩,⟨Z1280,(R Z4965 u87 87),Z1280,Z1280⟩,⟨(R u44 Z2250 44),Z5785,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3175,Z6917,Z3175,Z3175⟩⟩,⟨⟨(R Z483 u42 42),(R Z4290 u86 86),Z7742,(R Z483 u42 42)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5110,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 Z2533 113),Z6063,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R Z7040 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R Z1734 u42 42),(R Z5358 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),(R Z6555 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z7178 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7353,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4871 u72 72) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2007 104),Z5575,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3010 106),Z6831,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z267,(R Z4060 u86 86),(R Z7635 u92 92),Z267⟩,⟨Z1298,(R Z5012 u102 102),Z1298,Z1298⟩,⟨Z2339,(R Z5813 u102 102),Z2339,Z2339⟩,⟨Z3212,(R Z6959 u92 92),Z3212,Z3212⟩⟩,⟨⟨Z512,(R Z4348 u87 87),Z7796,Z512⟩,⟨Z1482,(R Z5157 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z6147,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩,⟨⟨Z705,Z4720,Z705,Z705⟩,⟨Z1796,(R (R Z5389 u86 86) u102 102),Z1796,Z1796⟩,⟨(R (R Z2800 u102 102) u120 120),Z6663,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3591,(R (R Z7223 u82 82) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R (R Z7430 u92 92) u110 110),(R u65 Z126 65)⟩,⟨Z1081,(R Z4906 u87 87),Z1081,Z1081⟩,⟨(R Z2107 u42 42),Z5639,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6859 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4116,(R Z7659 u92 92),(R u15 Z318 15)⟩,⟨Z1333,Z5045,Z1333,Z1333⟩,⟨(R Z2369 u42 42),Z5862,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3241 63),(R Z6981 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z562,Z4422,Z562,Z562⟩,⟨Z1519,(R Z5187 u120 120),Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z6231 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7109 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z734 15),(R Z4747 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z1827 44),(R Z5417 u86 86),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2860,(R Z6727 u110 110),Z2860,Z2860⟩,⟨Z3644,(R Z7242 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R (R Z7287 u82 82) u110 110),(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1893,(R Z5469 u87 87),Z1893,Z1893⟩,⟨(R u113 Z2946 113),(R Z6756 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z182,Z3880,(R Z7569 u92 92),Z182⟩,⟨Z1241,(R (R Z4949 u86 86) u120 120),Z1241,Z1241⟩,⟨(R u44 Z2192 44),(R Z5759 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3128 63),(R Z6901 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R Z7708 u110 110),(R u65 Z437 65)⟩,⟨Z1382,(R Z5087 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2517 49),Z6007,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3291 127),Z7013,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4576,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5335 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u84 Z2688 84),(R (R Z6477 u92 92) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,Z7144,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7331,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R (R Z4823 u72 72) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1934,(R Z5523 u102 102),Z1934,Z1934⟩,⟨(R Z2989 u42 42),Z6817,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4014 u72 72) u102 102),Z7604,(R u65 Z238 65)⟩,⟨Z1286,Z4973,Z1286,Z1286⟩,⟨(R u44 Z2260 44),(R Z5792 u102 102),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3188,Z6923,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z489 106),(R Z4300 u86 86),Z7747,(R u106 Z489 106)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6087 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z7044 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z688,Z4686,Z688,Z688⟩,⟨(R u106 Z1752 106),(R Z5362 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),Z6571,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3563,(R Z7191 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7397,Z88⟩,⟨Z1023,(R Z4889 u72 72),Z1023,Z1023⟩,⟨Z2015,Z5580,Z2015,Z2015⟩,⟨(R u63 Z3024 63),Z6837,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4064 u87 87),(R Z7641 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,Z5020,Z1302,Z1302⟩,⟨(R Z2345 u110 110),Z5823,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3221,(R Z6967 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4358 u87 87) u120 120),(R Z7813 u110 110),(R u15 Z524 15)⟩,⟨(R Z1496 u95 95),(R Z5163 u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2570 113),(R Z6175 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,Z7080,Z3392,Z3392⟩⟩,⟨⟨Z714,(R Z4728 u120 120),Z714,Z714⟩,⟨Z1808,(R (R Z5405 u86 86) u120 120),Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6695 u110 110),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3596,(R (R Z7227 u82 82) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,Z7434,(R u65 Z130 65)⟩,⟨Z1085,(R Z4912 u102 102),Z1085,Z1085⟩,⟨(R u106 Z2113 106),(R Z5647 u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u44 Z3085 44),(R Z6878 u110 110),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4130 u87 87),(R Z7666 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1339 u82 82),Z5049,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5868,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z6989,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4456,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1526 u32 32),Z5192,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2632 113),Z6287,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7115 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4752 u72 72) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,(R Z5426 u87 87),Z1834,Z1834⟩,⟨(R (R Z2883 u24 24) u40 40),Z6733,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3651,(R Z7247 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7291 u82 82),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4801 u72 72) u87 87),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1911,(R Z5495 u87 87),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z6763 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,Z3884,(R Z7577 u92 92),Z194⟩,⟨Z1257,(R Z4953 u87 87),Z1257,Z1257⟩,⟨(R Z2236 u108 108),Z5764,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6906 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4257 u86 86),(R Z7728 u110 110),(R u65 Z449 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5096 u87 87),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2525 113),Z6025,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7031 u110 110),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4598 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5339 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩,⟨Z3524,(R Z7169 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z7339 u92 92) u110 110),(R u1 Z41 1)⟩,⟨Z935,(R Z4834 u72 72),Z935,Z935⟩,⟨Z1944,Z5530,Z1944,Z1944⟩,⟨(R u106 Z2994 106),(R Z6821 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z249,(R (R Z4038 u72 72) u120 120),Z7622,Z249⟩,⟨Z1290,Z4978,Z1290,Z1290⟩,⟨(R u44 (R Z2264 u42 42) 44),(R (R Z5804 u102 102) u120 120),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3197,Z6935,Z3197,Z3197⟩⟩,⟨⟨Z497,(R Z4307 u86 86),Z7766,Z497⟩,⟨Z1468,Z5136,Z1468,Z1468⟩,⟨(R u49 Z2542 49),(R Z6103 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3342,(R Z7051 u82 82),Z3342,Z3342⟩⟩,⟨⟨Z692,(R Z4698 u120 120),Z692,Z692⟩,⟨Z1765,(R (R Z5379 u86 86) u120 120),Z1765,Z1765⟩,⟨Z2764,Z6595,Z2764,Z2764⟩,⟨Z3574,(R (R Z7198 u82 82) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R Z7419 u110 110),(R u1 Z92 1)⟩,⟨Z1048,(R Z4893 u72 72),Z1048,Z1048⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5584 u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3037 63),Z6845,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4086 u102 102),(R Z7646 u92 92),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1306,(R Z5025 u102 102),Z1306,Z1306⟩,⟨Z2352,Z5831,Z2352,Z2352⟩,⟨(R Z3227 u110 110),(R Z6971 u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z543 79),Z4374,Z7842,(R u79 Z543 79)⟩,⟨Z1505,Z5178,Z1505,Z1505⟩,⟨(R Z2593 u82 82),(R Z6199 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3399,Z7097,Z3399,Z3399⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4736 u72 72) u87 87),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1814,(R (R Z5409 u86 86) u120 120),Z1814,Z1814⟩,⟨(R u63 Z2811 63),Z6711,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R (R Z7232 u82 82) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z154,Z3858,Z7451,Z154⟩,⟨Z1095,(R Z4918 u120 120),Z1095,Z1095⟩,⟨(R u106 Z2170 106),Z5652,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u44 Z3091 44),Z6882,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4150,(R (R Z7683 u92 92) u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,Z5053,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5872 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6993,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4468,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1532,(R (R Z5317 u86 86) u87 87),Z1532,Z1532⟩,⟨(R u113 Z2636 113),Z6319,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7119,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),(R Z4760 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R Z5430 u87 87),Z1848,Z1848⟩,⟨(R u49 Z2914 49),Z6738,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3666,(R Z7254 u82 82),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7263 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4787 u72 72) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1857 104),(R Z5449 u87 87),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2927 49),Z6747,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3873,(R Z7483 u110 110),(R Z165 u20 20)⟩,⟨Z1141,(R Z4939 u86 86),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5704,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3119 u92 92),Z6888,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),Z4172,Z7688,(R u1 Z411 1)⟩,⟨Z1355,(R Z5074 u86 86),Z1355,Z1355⟩,⟨(R Z2478 u40 40),(R Z5963 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z7000,Z3264,Z3264⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4500,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u96 Z1542 96),(R (R Z5325 u86 86) u87 87),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2669 u20 20),(R Z6435 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,Z7126,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7297,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5504 u87 87),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2972,(R Z6789 u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z221 65),(R Z3978 u72 72),Z7587,(R u65 Z221 65)⟩,⟨Z1268,(R Z4962 u87 87),Z1268,Z1268⟩,⟨(R u44 Z2247 44),Z5779,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3164 127),(R Z6914 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,(R Z4274 u86 86),Z7738,Z471⟩,⟨Z1404,Z5103,Z1404,Z1404⟩,⟨(R u113 Z2530 113),Z6043,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z7036,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4610 u102 102) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),Z6535,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,(R Z7175 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7350,(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z4864 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2002 u40 40),(R (R Z5556 u102 102) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3005 106),(R Z6828 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z261,(R Z4057 u86 86),Z7632,Z261⟩,⟨Z1295,Z4997,Z1295,Z1295⟩,⟨Z2318,(R Z5810 u102 102),Z2318,Z2318⟩,⟨Z3203,Z6943,Z3203,Z3203⟩⟩,⟨⟨(R u106 Z504 106),(R Z4322 u87 87),(R Z7791 u110 110),(R u106 Z504 106)⟩,⟨Z1479,Z5153,Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨Z1788,(R (R Z5386 u86 86) u102 102),Z1788,Z1788⟩,⟨Z2773,Z6623,Z2773,Z2773⟩,⟨Z3585,(R Z7216 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z7425 u92 92),(R u65 Z116 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z4901 u72 72) u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2102,Z5597,Z2102,Z2102⟩,⟨(R u127 Z3056 127),Z6853,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4106,(R (R Z7656 u92 92) u110 110),(R u15 Z309 15)⟩,⟨Z1320,Z5032,Z1320,Z1320⟩,⟨Z2363,Z5859,Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R (R Z6978 u92 92) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4410 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z6224 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),(R Z4743 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,(R Z5414 u86 86),Z1821,Z1821⟩,⟨(R u127 Z2846 127),Z6720,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R Z7238 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,(R Z7270 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R Z4793 u72 72) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R Z5453 u87 87),Z1871,Z1871⟩,⟨Z2935,(R Z6753 u82 82),Z2935,Z2935⟩⟩,⟨⟨Z176,Z3877,Z7488,Z176⟩,⟨Z1235,(R Z4946 u86 86),Z1235,Z1235⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5756 u102 102),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6898,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4182,Z7695,(R u1 Z426 1)⟩,⟨Z1363,(R Z5084 u86 86),Z1363,Z1363⟩,⟨(R u49 Z2511 49),Z5991,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),Z7008,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5330 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),(R Z6455 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3501,Z7134,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3747,Z7322,(R u65 Z34 65)⟩,⟨Z881,(R Z4820 u72 72),Z881,Z881⟩,⟨Z1931,Z5517,Z1931,Z1931⟩,⟨(R Z2986 u42 42),Z6808,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),Z7595,(R u65 Z232 65)⟩,⟨Z1282,Z4967,Z1282,Z1282⟩,⟨(R u44 Z2251 44),Z5788,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3177,(R Z6920 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u42 42),(R Z4292 u86 86),(R Z7744 u110 110),(R Z484 u42 42)⟩,⟨(R Z1418 u20 20),Z5111,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7041 u82 82) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z676,Z4678,Z676,Z676⟩,⟨Z1735,(R Z5359 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R Z7186 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z7359,(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R (R Z4872 u72 72) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2009 104),Z5576,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3013,Z6833,Z3013,Z3013⟩⟩,⟨⟨Z270,(R Z4061 u87 87),(R Z7637 u92 92),Z270⟩,⟨Z1299,Z5015,Z1299,Z1299⟩,⟨(R Z2342 u110 110),(R (R Z5814 u102 102) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3214,Z6960,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z513 15),(R Z4350 u87 87),Z7805,(R u15 Z513 15)⟩,⟨Z1490,(R Z5159 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6155 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,(R Z7070 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z708,(R Z4722 u120 120),Z708,Z708⟩,⟨Z1798,(R Z5395 u86 86),Z1798,Z1798⟩,⟨(R (R Z2801 u86 86) u120 120),Z6667,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3593,(R Z7224 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R Z7431 u92 92),(R u65 Z127 65)⟩,⟨Z1082,Z4907,Z1082,Z1082⟩,⟨(R Z2108 u42 42),(R Z5640 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z6860,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4118,(R (R Z7663 u92 92) u110 110),(R u15 Z320 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5046,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2370 u42 42),(R Z5863 u120 120),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3242 63),Z6982,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z565,Z4430,Z565,Z565⟩,⟨Z1520,Z5188,Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R Z7110 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4748 u72 72) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z5418 u87 87),Z1828,Z1828⟩,⟨Z2870,Z6728,Z2870,Z2870⟩,⟨Z3645,(R (R Z7244 u82 82) u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R (R Z7288 u82 82) u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R (R Z4797 u72 72) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R (R Z5475 u87 87) u102 102),Z1894,Z1894⟩,⟨(R u113 Z2947 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,(R (R Z7574 u92 92) u110 110),(R u84 Z183 84)⟩,⟨Z1242,(R Z4950 u86 86),Z1242,Z1242⟩,⟨(R u44 Z2197 44),(R Z5760 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3137 63),(R Z6902 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4253 u86 86) u87 87),Z7709,(R u65 Z440 65)⟩,⟨Z1387,(R Z5088 u87 87),Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R Z6015 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7014,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4578 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5336 u86 86),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u84 Z2689 84),(R Z6483 u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3519,Z7149,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7332 u92 92),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4824 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1941,Z5527,Z1941,Z1941⟩,⟨(R Z2990 u42 42),(R Z6818 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4026 u72 72),(R Z7608 u110 110),(R u65 Z239 65)⟩,⟨Z1287,Z4975,Z1287,Z1287⟩,⟨(R u44 Z2261 44),(R Z5794 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3194,Z6930,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4302 u86 86) u120 120),Z7757,(R u106 Z492 106)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨(R u113 Z2538 113),Z6091,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,(R Z7045 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨(R u106 Z1753 106),(R (R Z5373 u86 86) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2753,Z6579,Z2753,Z2753⟩,⟨Z3564,(R Z7192 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R Z7411 u92 92),(R u1 Z89 1)⟩,⟨Z1025,(R Z4890 u72 72),Z1025,Z1025⟩,⟨Z2029,(R Z5581 u120 120),Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z6838,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4070,(R Z7642 u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1303,(R Z5021 u102 102),Z1303,Z1303⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨(R Z3224 u110 110),Z6968,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4362 u87 87),Z7816,(R u15 Z530 15)⟩,⟨(R Z1497 u95 95),(R Z5164 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2572 113),(R (R Z6187 u82 82) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,Z7081,Z3393,Z3393⟩⟩,⟨⟨Z718,Z4730,Z718,Z718⟩,⟨Z1809,(R Z5406 u86 86),Z1809,Z1809⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6699 u110 110),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3598,(R (R Z7228 u82 82) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3848,(R Z7440 u110 110),Z139⟩,⟨Z1086,Z4915,Z1086,Z1086⟩,⟨(R u106 Z2115 106),Z5648,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z6879 u110 110),Z3086,Z3086⟩⟩,⟨⟨Z364,Z4134,(R Z7676 u92 92),Z364⟩,⟨(R (R Z1340 u82 82) u92 92),Z5050,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),Z6990,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4458 u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u96 Z1527 96),(R (R Z5313 u86 86) u87 87),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2633 113),Z6291,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7116 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4753 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1838 44),(R Z5427 u87 87),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6735,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,(R Z7248 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,(R Z7292 u82 82),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4803 u72 72) u87 87),Z811,Z811⟩,⟨Z1912,(R (R Z5496 u87 87) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2956 113),Z6778,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,Z7578,(R u1 Z200 1)⟩,⟨Z1259,(R Z4956 u87 87),Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z5774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6907 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4258 u86 86),Z7730,(R u65 Z452 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5097 u87 87),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2526 113),Z6027,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7032 u110 110),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4602 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5343 u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6503,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z7170,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7341 u92 92),(R u1 Z42 1)⟩,⟨Z936,(R Z4836 u72 72),Z936,Z936⟩,⟨(R Z1948 u40 40),(R Z5548 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u106 Z2997 106),(R Z6823 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z251,(R Z4042 u72 72),(R Z7627 u110 110),Z251⟩,⟨Z1291,Z4979,Z1291,Z1291⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z5805 u102 102),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3198,Z6936,Z3198,Z3198⟩⟩,⟨⟨(R u106 Z498 106),(R Z4308 u86 86),Z7767,(R u106 Z498 106)⟩,⟨Z1469,(R Z5148 u102 102),Z1469,Z1469⟩,⟨(R u49 Z2543 49),(R Z6104 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,(R Z7052 u82 82),Z3345,Z3345⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨Z1773,(R Z5380 u86 86),Z1773,Z1773⟩,⟨Z2766,Z6599,Z2766,Z2766⟩,⟨Z3575,(R Z7199 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,Z7421,(R u1 Z100 1)⟩,⟨Z1049,(R Z4894 u72 72),Z1049,Z1049⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5585 u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3045 127),Z6846,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4088 u102 102),(R (R Z7648 u92 92) u110 110),Z300⟩,⟨Z1307,(R (R Z5026 u102 102) u120 120),Z1307,Z1307⟩,⟨Z2356,Z5853,Z2356,Z2356⟩,⟨(R Z3228 u110 110),(R Z6972 u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z544 79),Z4400,(R Z7849 u110 110),(R u79 Z544 79)⟩,⟨Z1506,Z5179,Z1506,Z1506⟩,⟨Z2594,(R Z6203 u82 82),Z2594,Z2594⟩,⟨Z3410,Z7098,Z3410,Z3410⟩⟩,⟨⟨(R Z722 u110 110),(R Z4737 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1815,(R Z5410 u86 86),Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z6713,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3859,Z7452,Z159⟩,⟨Z1096,Z4919,Z1096,Z1096⟩,⟨(R u106 Z2171 106),(R Z5663 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,Z6883,Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4152,(R (R Z7684 u92 92) u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1345,(R Z5054 u120 120),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5955,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z6995,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z593,Z4474,Z593,Z593⟩,⟨Z1533,(R (R (R Z5318 u86 86) u87 87) u102 102),Z1533,Z1533⟩,⟨Z2647,(R Z6335 u110 110),Z2647,Z2647⟩,⟨Z3488,Z7120,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1850 104),(R Z5438 u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2917 49),Z6739,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3668,(R Z7255 u82 82),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7264 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z4789 u72 72) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1860,(R Z5450 u87 87),Z1860,Z1860⟩,⟨(R u49 Z2929 49),(R Z6749 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3874,(R Z7484 u110 110),(R Z166 u20 20)⟩,⟨Z1142,(R Z4940 u86 86),Z1142,Z1142⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5707,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6889 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4174,Z7689,(R u1 Z414 1)⟩,⟨Z1356,(R Z5078 u86 86),Z1356,Z1356⟩,⟨(R (R Z2503 u108 108) u110 110),Z5971,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3265 63),Z7001,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4502 u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1545,(R (R Z5326 u86 86) u87 87),Z1545,Z1545⟩,⟨(R Z2670 u20 20),Z6445,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3496,Z7127,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,Z7305,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5505 u87 87),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2978,Z6791,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3986 u72 72) u86 86),Z7589,(R u65 Z225 65)⟩,⟨Z1273,(R (R Z4963 u87 87) u120 120),Z1273,Z1273⟩,⟨(R u44 Z2248 44),Z5782,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3165 127),(R Z6915 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4278 u86 86) u102 102),Z7739,(R Z481 u42 42)⟩,⟨Z1410,Z5105,Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6051,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z7037 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),(R Z4614 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z5351 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6539,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R (R Z7176 u82 82) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,Z7351,(R u65 Z63 65)⟩,⟨(R Z969 u87 87),(R Z4866 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2004 104),(R Z5558 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3007 106),Z6829,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z262,(R Z4058 u86 86),(R Z7633 u92 92),Z262⟩,⟨Z1296,Z4998,Z1296,Z1296⟩,⟨Z2319,(R (R Z5811 u102 102) u120 120),Z2319,Z2319⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩,⟨⟨(R u106 Z505 106),(R Z4330 u87 87),Z7794,(R u106 Z505 106)⟩,⟨Z1480,Z5155,Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z6135,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z7066,Z3359,Z3359⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨Z1789,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1789,Z1789⟩,⟨Z2776,Z6627,Z2776,Z2776⟩,⟨Z3587,(R Z7217 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7426 u92 92),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),(R Z4903 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),(R (R Z5622 u102 102) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6854,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4108,(R Z7657 u92 92),(R u15 Z314 15)⟩,⟨Z1321,Z5043,Z1321,Z1321⟩,⟨Z2364,(R Z5860 u120 120),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6979 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4418,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,Z5185,Z1517,Z1517⟩,⟨(R u49 Z2609 49),(R Z6227 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7107 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R Z4745 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R (R Z5415 u86 86) u120 120),Z1822,Z1822⟩,⟨(R u127 Z2849 127),Z6721,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7239 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7280 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z4794 u72 72) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z5467 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2940 113),(R Z6754 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R Z7567 u92 92),(R u84 Z177 84)⟩,⟨Z1236,(R Z4947 u86 86),Z1236,Z1236⟩,⟨Z2189,(R Z5757 u102 102),Z2189,Z2189⟩,⟨Z3124,Z6899,Z3124,Z3124⟩⟩,⟨⟨Z429,Z4184,Z7696,Z429⟩,⟨Z1364,(R (R Z5085 u86 86) u120 120),Z1364,Z1364⟩,⟨(R u49 Z2514 49),Z5995,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7010,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4568,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5331 u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2683 84),(R Z6459 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3505,Z7135,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3749,(R Z7328 u110 110),Z35⟩,⟨(R Z885 u20 20),(R Z4821 u72 72),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1932,(R Z5518 u120 120),Z1932,Z1932⟩,⟨Z2987,Z6810,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),(R Z4002 u72 72),Z7596,(R u65 Z233 65)⟩,⟨Z1283,Z4969,Z1283,Z1283⟩,⟨(R u44 Z2252 44),(R Z5790 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3182,Z6921,Z3182,Z3182⟩⟩,⟨⟨(R Z485 u42 42),(R Z4294 u86 86),Z7745,(R Z485 u42 42)⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5112 u120 120),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u113 Z2535 113),Z6071,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R Z7042 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z682,Z4680,Z682,Z682⟩,⟨(R Z1736 u42 42),(R (R Z5360 u86 86) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R Z7189 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,Z7360,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4874 u72 72) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),Z5577,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R Z6835 u110 110),Z3018,Z3018⟩⟩,⟨⟨Z272,(R Z4062 u87 87),(R (R Z7639 u92 92) u110 110),Z272⟩,⟨Z1300,Z5017,Z1300,Z1300⟩,⟨(R Z2343 u110 110),(R (R Z5815 u102 102) u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3216,Z6961,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z517 15),(R Z4354 u87 87),Z7806,(R u15 Z517 15)⟩,⟨(R Z1494 u95 95),(R Z5160 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2568 113),Z6159,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,Z7071,Z3378,Z3378⟩⟩,⟨⟨Z709,(R Z4724 u120 120),Z709,Z709⟩,⟨Z1799,(R Z5403 u86 86),Z1799,Z1799⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6671,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3594,(R Z7225 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R Z7432 u92 92),(R u65 Z128 65)⟩,⟨Z1083,Z4908,Z1083,Z1083⟩,⟨(R u106 Z2110 106),Z5642,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3068,Z6861,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4120,(R Z7664 u92 92),(R u79 Z341 79)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5047,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2371 u42 42),Z5864,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3244 63),Z6984,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4434 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1523 u32 32),Z5189,(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2623 113),Z6263,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R Z7112 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),(R Z4749 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u44 Z1832 44),(R Z5421 u87 87),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2881 u24 24),Z6729,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3647,(R Z7245 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R (R Z7289 u82 82) u110 110),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4798 u72 72) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1896,(R (R Z5477 u87 87) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2952 113),(R Z6761 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3882,(R Z7575 u92 92),(R u84 Z187 84)⟩,⟨Z1248,(R Z4951 u86 86),Z1248,Z1248⟩,⟨Z2229,Z5762,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6904 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4254 u86 86) u87 87),Z7710,(R u65 Z441 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5090 u87 87),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2522 49),Z6019,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7015,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4584,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5337 u86 86) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),(R Z6487 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3521,Z7151,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7333 u92 92),(R u1 Z39 1)⟩,⟨Z889,(R Z4825 u72 72),Z889,Z889⟩,⟨Z1942,Z5528,Z1942,Z1942⟩,⟨(R Z2991 u42 42),(R Z6819 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z244,(R Z4030 u72 72),Z7611,Z244⟩,⟨Z1288,(R Z4976 u120 120),Z1288,Z1288⟩,⟨(R u44 Z2262 44),(R Z5802 u102 102),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3195,Z6933,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z495 106),(R Z4305 u86 86),(R Z7763 u110 110),(R u106 Z495 106)⟩,⟨Z1464,Z5132,Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3339,(R (R Z7049 u82 82) u110 110),Z3339,Z3339⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R u106 Z1758 106),(R Z5376 u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R Z6587 u110 110),Z2755,Z2755⟩,⟨Z3566,(R Z7193 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,Z7412,(R u1 Z90 1)⟩,⟨Z1038,(R (R Z4891 u72 72) u120 120),Z1038,Z1038⟩,⟨(R u104 Z2061 104),Z5582,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3031 63),Z6839,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4074,(R Z7643 u92 92),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R Z5023 u102 102),Z1304,Z1304⟩,⟨Z2350,Z5828,Z2350,Z2350⟩,⟨Z3225,Z6969,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z531 15),(R Z4366 u87 87),Z7817,(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),Z5166,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2573 113),(R Z6195 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7095 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R Z719 u110 110),(R Z4733 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1812,(R Z5407 u86 86),Z1812,Z1812⟩,⟨Z2806,Z6703,Z2806,Z2806⟩,⟨Z3602,(R (R Z7229 u82 82) u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z7441,Z141⟩,⟨Z1093,Z4916,Z1093,Z1093⟩,⟨(R u106 Z2116 106),Z5649,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u44 Z3087 44),(R Z6880 u110 110),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4138,(R Z7677 u92 92),(R Z374 u24 24)⟩,⟨Z1341,(R Z5051 u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5870 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z6991,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4462,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u96 Z1529 96),(R (R Z5314 u86 86) u87 87),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7117 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z742 79),(R Z4754 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1845 104),(R (R Z5428 u87 87) u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6736 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3663,(R Z7249 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7294,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4807 u72 72) u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,(R Z5497 u87 87),Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R Z6781 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,Z7579,(R u1 Z201 1)⟩,⟨Z1260,(R (R Z4957 u87 87) u102 102),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z5775,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6908 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R Z4259 u86 86),Z7731,Z459⟩,⟨(R Z1393 u95 95),(R Z5098 u87 87),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7033 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4604 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5346 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6511,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3528,Z7171,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7342 u92 92),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4845 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1950 u40 40),(R Z5553 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u106 Z3001 106),(R (R Z6825 u92 92) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z256,(R Z4044 u72 72),(R Z7629 u110 110),Z256⟩,⟨Z1292,Z4987,Z1292,Z1292⟩,⟨(R u44 Z2267 44),(R Z5806 u102 102),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3199,Z6937,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z500 106),(R Z4310 u86 86),Z7768,(R u106 Z500 106)⟩,⟨Z1470,Z5149,Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6111,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨Z1785,(R Z5381 u86 86),Z1785,Z1785⟩,⟨Z2767,Z6607,Z2767,Z2767⟩,⟨Z3577,(R Z7200 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7422,(R u1 Z104 1)⟩,⟨Z1069,(R (R Z4898 u72 72) u120 120),Z1069,Z1069⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5586,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3049 127),Z6847,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4098,(R Z7649 u92 92),(R u15 Z302 15)⟩,⟨Z1308,(R Z5027 u102 102),Z1308,Z1308⟩,⟨Z2357,(R Z5854 u120 120),Z2357,Z2357⟩,⟨(R Z3229 u110 110),(R Z6973 u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z545 79),Z4404,(R Z7850 u110 110),(R u79 Z545 79)⟩,⟨Z1507,(R Z5180 u120 120),Z1507,Z1507⟩,⟨(R u49 Z2595 49),(R Z6211 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z7103 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R Z723 u110 110),(R Z4738 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1817,(R Z5411 u86 86),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6714 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R (R Z7235 u82 82) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,Z7459,(R Z162 u20 20)⟩,⟨(R Z1098 u24 24),Z4920,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2172 106),Z5697,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3099,(R Z6884 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4154 u102 102),(R Z7685 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,(R Z5055 u120 120),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5957,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6997 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,(R Z4478 u102 102),Z602,Z602⟩,⟨Z1536,(R (R Z5321 u86 86) u87 87),Z1536,Z1536⟩,⟨Z2658,Z6339,Z2658,Z2658⟩,⟨Z3489,Z7122,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R Z4766 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1851 104),(R Z5439 u87 87),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2920 49),Z6740,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3670,(R Z7256 u82 82),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33133 ok33133)
