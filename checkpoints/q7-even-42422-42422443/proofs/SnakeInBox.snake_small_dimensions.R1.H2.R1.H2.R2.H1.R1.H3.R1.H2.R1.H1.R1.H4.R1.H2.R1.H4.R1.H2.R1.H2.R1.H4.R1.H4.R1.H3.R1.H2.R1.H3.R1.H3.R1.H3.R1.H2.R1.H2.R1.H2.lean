import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s19143 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 98966515712016) (lf 548875) (lf 548875)) (node (lf 125907840311429) (lf 1564714) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846332147) (lf 118760812511306) (lf 16846332147) (lf 16846332147)) (lf 3506553)) (node (node (lf 1224996691971784712) (lf 927853678659469336) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1071978770998051014) (lf 344072) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846315739) (lf 113260637044760)) (node (node (lf 1279039888305586188) (lf 1135017065582231598) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136354006221000) (lf 118754235842572) (lf 136354006221000) (lf 136354006221000)) (lf 3326221) (lf 109963243708488)) (node (node (lf 11289920815357025861650) (lf 1117004865827602496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929278100447367282850) (lf 884774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661) (lf 136352529055808))) (node (node (node (lf 872488965) (lf 138550545711120) (lf 872488965) (lf 872488965)) (node (lf 40136939708425) (lf 13556768842) (lf 40136939708425) (lf 40136939708425)) (node (lf 13724936103172250681444) (lf 1802344) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539327)) (node (node (lf 1946329107) (lf 900818891990171676) (lf 1946329107) (lf 1946329107)) (node (lf 7852417093) (lf 14093533192) (lf 7852417093) (lf 7852417093)) (lf 1007735) (lf 98966516031516)) (node (node (lf 1319063) (lf 112162266251328) (lf 1319063) (lf 1319063)) (node (lf 139103053766861) (lf 801722104780570644) (lf 139103053766861) (lf 139103053766861)) (lf 3522845) (lf 136351522422851)) (node (node (lf 65424633159703) (lf 1564767) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986798631) (lf 118754504278058) (lf 7986798631) (lf 7986798631)) (lf 3539279) (lf 1117004870861127756))) (node (node (node (lf 4765048839) (lf 12079972376) (lf 4765048839) (lf 4765048839)) (node (lf 50033081278475) (lf 1564780) (lf 50033081278475) (lf 50033081278475)) (lf 7986667575) (lf 107212852920336)) (node (node (lf 14429642899) (lf 7896125283639350624284) (lf 14429642899) (lf 14429642899)) (node (lf 119311441649815) (lf 801722100888010764) (lf 119311441649815) (lf 119311441649815)) (lf 8658067569) (lf 1008895937198424092)) (node (node (lf 6509830161) (lf 1008918478797406284) (lf 6509830161) (lf 6509830161)) (node (lf 778319) (lf 972858890620960788) (lf 778319) (lf 778319)) (lf 3162411) (lf 1135014320695902262)) (node (node (lf 2072763) (lf 14965587980) (lf 2072763) (lf 2072763)) (node (lf 16846250187) (lf 134152364916786) (lf 16846250187) (lf 16846250187)) (lf 3408225) (lf 1135024766928781398))) (node (node (node (lf 15944059559947) (lf 117659824472088) (lf 15944059559947) (lf 15944059559947)) (node (lf 1495254455082893380) (lf 118753161478152) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16712130805) (lf 136350381572112)) (node (node (lf 3959660571) (lf 927843783054671918) (lf 3959660571) (lf 3959660571)) (node (lf 6510288969) (lf 97863783038988) (lf 6510288969) (lf 6510288969)) (lf 3227907) (lf 113262784528430)) (node (node (lf 56628540137479) (lf 1135043457619820664) (lf 56628540137479) (lf 56628540137479)) (node (lf 1153045214564941984) (lf 884772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506487) (lf 112155286831139)) (node (node (lf 1441222253865320480) (lf 9932890132) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943823) (lf 120959433244740) (lf 16040943823) (lf 16040943823)) (lf 3244397) (lf 1135043456478969976)))) (node (node (node (node (lf 1204357) (lf 102258474074128) (lf 1204357) (lf 1204357)) (node (lf 1026932878448541828) (lf 120959098306610) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577880243) (lf 972888577434910794) (lf 16577880243) (lf 16577880243)) (lf 3375485)) (node (node (lf 5570207763) (lf 1008923970718318616) (lf 5570207763) (lf 5570207763)) (node (lf 1728595) (lf 97863783038984) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 119857706909720)) (node (node (lf 14832378013) (lf 1117015860944044078) (lf 14832378013) (lf 14832378013)) (node (lf 12765696389844702937114) (lf 7248609292) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457297) (lf 112162266964044)) (node (node (lf 8929061901273685835922) (lf 9150593976835685220424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258181) (lf 1098997064119549990) (lf 7047258181) (lf 7047258181)) (lf 3293511) (lf 963880284506996808))) (node (node (node (lf 1409392645) (lf 136347495432208) (lf 1409392645) (lf 1409392645)) (node (lf 57730333745221) (lf 1098989372571549770) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117027414004498612) (lf 16375513192) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 112161125400643)) (node (node (lf 85771907383428) (lf 981883685282988060) (lf 85771907383428) (lf 85771907383428)) (node (lf 5973254165) (lf 884744) (lf 5973254165) (lf 5973254165)) (lf 2105595) (lf 89620667170844)) (node (node (lf 1269903) (lf 123157382692928) (lf 1269903) (lf 1269903)) (node (lf 123709890863261) (lf 108861583835156) (lf 123709890863261) (lf 123709890863261)) (lf 3490079) (lf 900827140072210486)) (node (node (lf 1499317) (lf 12818087944) (lf 1499317) (lf 1499317)) (node (lf 66528037642343) (lf 882803390479368242) (lf 66528037642343) (lf 66528037642343)) (lf 3408215) (lf 981897981551394894))) (node (node (node (lf 13745036271621) (lf 109955994992664) (lf 13745036271621) (lf 13745036271621)) (node (lf 99740291233316286277107722) (lf 16376127604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16577781975) (lf 100066497314832)) (node (node (lf 48929945346057) (lf 12080119854) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076798002144061472918) (lf 120956211331084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034785) (lf 1116999920441557020)) (node (node (lf 1335331) (lf 963883582035247182) (lf 1335331) (lf 1335331)) (node (lf 1827023) (lf 344100) (lf 1827023) (lf 1827023)) (lf 3326251) (lf 918841538850160698)) (node (node (lf 2072733) (lf 1564684) (lf 2072733) (lf 2072733)) (node (lf 68727060930637) (lf 108864805060676) (lf 68727060930637) (lf 68727060930637)) (lf 3514795) (lf 1117012565295038554))) (node (node (node (lf 9887580933094851559428) (lf 136351522422808) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 120960038027460) (lf 81366276538376) (lf 120960038027460) (lf 120960038027460)) (lf 17249018073) (lf 107212852920344)) (node (node (lf 3959644171) (lf 102262098051118) (lf 3959644171) (lf 3959644171)) (node (lf 5973286937) (lf 13288128524) (lf 5973286937) (lf 5973286937)) (lf 3350935) (lf 13087146030)) (node (node (lf 58827831894059) (lf 900822184887844922) (lf 58827831894059) (lf 58827831894059)) (node (lf 106994141370981130044981282) (lf 134148204101668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875) (lf 113260637044800)) (node (node (lf 581699) (lf 12818137124) (lf 581699) (lf 581699)) (node (lf 70926084186217) (lf 115462009143366) (lf 70926084186217) (lf 70926084186217)) (lf 3375473) (lf 12079792144)))) (node (node (node (node (lf 1597575) (lf 12080119824) (lf 1597575) (lf 1597575)) (node (lf 98531217821735768226848834) (lf 13154902084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007157) (lf 14765670482) (lf 2007157) (lf 2007157)) (lf 3506557)) (node (node (lf 10403094675) (lf 98966515859484) (lf 10403094675) (lf 10403094675)) (node (lf 63227757748243) (lf 120959432949768) (lf 63227757748243) (lf 63227757748243)) (lf 1711438235534573684) (lf 136347495456792)) (node (node (lf 270359) (lf 1135043453861691438) (lf 270359) (lf 270359)) (node (lf 9224371956933029675210) (lf 9932406804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461) (lf 117659825102934)) (node (node (lf 12148170901) (lf 1117004865827897420) (lf 12148170901) (lf 12148170901)) (node (lf 7315693605) (lf 107759119401002) (lf 7315693605) (lf 7315693605)) (lf 3244363) (lf 1135017065582231619))) (node (node (node (lf 4630683653) (lf 98966515712024) (lf 4630683653) (lf 4630683653)) (node (lf 118760746303684) (lf 14496292952) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147507) (lf 1098999269451268178) (lf 8121147507) (lf 8121147507)) (lf 119857706909763)) (node (node (lf 98966516703364) (lf 1135006072613863452) (lf 98966516703364) (lf 98966516703364)) (node (lf 1531287650886631444) (lf 120960775290888) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 2056439) (lf 918823944650850332)) (node (node (lf 2214830105) (lf 918844287226576968) (lf 2214830105) (lf 2214830105)) (node (lf 1008927827197264028) (lf 118757188632596) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3227941) (lf 927848737836482614)) (node (node (lf 1531963) (lf 1826824) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 891810590002561074) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539287) (lf 113262784806990))) (node (node (node (lf 9740205143286557491204) (lf 123151745138712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8634004080183119200394) (lf 12818677864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 70926621122665) (lf 13086752784)) (node (node (lf 84628054144109948558278664) (lf 136351522422830) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 5973401673) (lf 311308) (lf 5973401673) (lf 5973401673)) (lf 8657838145) (lf 13087703086)) (node (node (lf 417827) (lf 1135024765922148438) (lf 417827) (lf 417827)) (node (lf 12987084341976450662432) (lf 13153894436) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3457327) (lf 1008908582051905594)) (node (node (lf 516155) (lf 12818645004) (lf 516155) (lf 516155)) (node (lf 13429788191944845590604) (lf 990902981849858116) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3228003) (lf 123156241973344))) (node (node (node (lf 1140973579) (lf 123151745286168) (lf 1140973579) (lf 1140973579)) (node (lf 14765629636) (lf 81370839941128) (lf 14765629636) (lf 14765629636)) (lf 8389615707) (lf 107214597963800)) (node (node (lf 10537361547) (lf 112155286831150) (lf 10537361547) (lf 10537361547)) (node (lf 66526963769369) (lf 13556596748) (lf 66526963769369) (lf 66526963769369)) (lf 3211529) (lf 138549404860462)) (node (node (lf 61026049810471) (lf 918844280247222336) (lf 61026049810471) (lf 61026049810471)) (node (lf 1876163) (lf 107759119400998) (lf 1876163) (lf 1876163)) (lf 3440961) (lf 119857706909760)) (node (node (lf 1630403) (lf 1564708) (lf 1630403) (lf 1630403)) (node (lf 7986913395) (lf 13288439878) (lf 7986913395) (lf 7986913395)) (lf 3506545) (lf 113254932348944)))) (node (node (node (node (lf 1335443) (lf 119858847760400) (lf 1335443) (lf 1335443)) (node (lf 8486430125394151096454) (lf 13289119814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867109) (lf 14765719640) (lf 68727597867109) (lf 68727597867109)) (lf 3408255)) (node (node (lf 14161436819) (lf 1008892084880785436) (lf 14161436819) (lf 14161436819)) (node (lf 1089990970752647314) (lf 108858899480584) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980549853) (lf 89620667023388)) (node (node (lf 516123) (lf 900822192135667770) (lf 516123) (lf 516123)) (node (lf 9224371956382669815962) (lf 81371108524052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522841) (lf 123157382692931)) (node (node (lf 16443154581) (lf 9150593984532266614870) (lf 16443154581) (lf 16443154581)) (node (lf 7986815079) (lf 1802282) (lf 7986815079) (lf 7986815079)) (lf 3359055) (lf 981896882039767116))) (node (node (node (lf 1543577607) (lf 918820090991050776) (lf 1543577607) (lf 1543577607)) (node (lf 14497161414) (lf 1827036) (lf 14497161414) (lf 14497161414)) (node (lf 7986896983) (lf 1098997064119681112) (lf 7986896983) (lf 7986896983)) (lf 10938941456)) (node (node (lf 3691192343) (lf 1134992876326354972) (lf 3691192343) (lf 3691192343)) (node (lf 103367511432038939215151126) (lf 14764802056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023615) (lf 927848736091652124)) (node (node (lf 2214797329) (lf 109963243290696) (lf 2214797329) (lf 2214797329)) (node (lf 1135030266232406172) (lf 134150351650836) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3162407) (lf 100066497790006)) (node (node (lf 11585104751532957843482) (lf 12818677768) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315742763) (lf 115460666966066) (lf 7315742763) (lf 7315742763)) (lf 3490139) (lf 981902379597906006))) (node (node (node (lf 5033287691) (lf 12080119832) (lf 5033287691) (lf 5033287691)) (node (lf 59928551710789) (lf 97859890413576) (lf 59928551710789) (lf 59928551710789)) (lf 13872496543863466164312) (lf 119859854393360)) (node (node (lf 10330573015638421438472) (lf 1135007169977434158) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 66526963769431) (lf 118753161723916) (lf 66526963769431) (lf 66526963769431)) (lf 3162371) (lf 4496818222)) (node (node (lf 1315106069256880132) (lf 1117015864970772576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709890961569) (lf 14093533220) (lf 123709890961569) (lf 123709890961569)) (lf 3326259) (lf 1135009371618508858)) (node (node (lf 1564855) (lf 105013292908564) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 13154189380) (lf 7584211023) (lf 7584211023)) (lf 3211625) (lf 1135030264486920288))) (node (node (node (lf 5301985295) (lf 1008916274136809496) (lf 5301985295) (lf 5301985295)) (node (lf 12322920488879339913230) (lf 108856349081608) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255266875) (lf 13086752792)) (node (node (lf 10477894764999764770828) (lf 123151745286190) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136903762043081) (lf 1802252) (lf 136903762043081) (lf 136903762043081)) (lf 3178765) (lf 12080119843)) (node (node (lf 63225878470707) (lf 963882476215304256) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990891) (lf 14093533222) (lf 1990891) (lf 1990891)) (lf 3547567) (lf 10939662400)) (node (node (lf 5167980613) (lf 12818645028) (lf 5167980613) (lf 5167980613)) (node (lf 7986896947) (lf 9002983994349209714758) (lf 7986896947) (lf 7986896947)) (lf 3375481) (lf 7516389392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85766202163216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026932878649893058) (lf 1826858) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443662547) (lf 13556842570) (lf 16443662547) (lf 16443662547)) (lf 3539321)) (node (node (lf 1543675923) (lf 1117004865827602456) (lf 1543675923) (lf 1543675923)) (node (lf 999912930287337614) (lf 14764294152) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846250203) (lf 113262784528408)) (node (node (lf 10537361557) (lf 1117004865827602478) (lf 10537361557) (lf 10537361557)) (node (lf 136354476007624) (lf 118754504278028) (lf 136354476007624) (lf 136354476007624)) (lf 3375377) (lf 109963242963011)) (node (node (lf 6863008549520194945170) (lf 1135019264605519936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1876069) (lf 16375513126) (lf 1876069) (lf 1876069)) (lf 3162439) (lf 138549404860480))) (node (node (node (lf 1409359877) (lf 112155286831120) (lf 1409359877) (lf 1409359877)) (node (lf 57730333745223) (lf 14966931530) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104933028021) (lf 1802348) (lf 139104933028021) (lf 139104933028021)) (lf 10939293712)) (node (node (lf 1946361877) (lf 918833290499686428) (lf 1946361877) (lf 1946361877)) (node (lf 5570600981) (lf 14496235528) (lf 5570600981) (lf 5570600981)) (lf 1007727) (lf 819744752848519196)) (node (node (lf 1319055) (lf 113261777895488) (lf 1319055) (lf 1319055)) (node (lf 121510733389981) (lf 107762072190996) (lf 121510733389981) (lf 121510733389981)) (lf 3359007) (lf 138550546030716)) (node (node (lf 11437512784544503578646) (lf 115461539487826) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6912794663) (lf 1098997064119549994) (lf 6912794663) (lf 6912794663)) (lf 3391829) (lf 1135019267223158860))) (node (node (node (lf 13355835527) (lf 100059182383128) (lf 13355835527) (lf 13355835527)) (node (lf 99740291233317385855918146) (lf 884831) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16712130791) (lf 13086605328)) (node (node (lf 14429642887) (lf 8265060165114212745244) (lf 14429642887) (lf 14429642887)) (node (lf 9076798002144061571270) (lf 909808493555515404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067553) (lf 1008913529384468508)) (node (node (lf 6510092321) (lf 112162266546252) (lf 6510092321) (lf 6510092321)) (node (lf 1843423) (lf 81371109064724) (lf 1843423) (lf 1843423)) (lf 3195179) (lf 102265520652346)) (node (node (lf 16980074653) (lf 12818137100) (lf 16980074653) (lf 16980074653)) (node (lf 68727060930667) (lf 990910677223407666) (lf 68727060930667) (lf 68727060930667)) (lf 3440993) (lf 1008926176385433690))) (node (node (node (lf 42332338626571) (lf 119858847760408) (lf 42332338626571) (lf 42332338626571)) (node (lf 1495237412451287052) (lf 6979420168) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 141303956283609) (lf 136352529055760)) (node (node (lf 6107144219) (lf 963872580610506798) (lf 6107144219) (lf 6107144219)) (node (lf 8120967257) (lf 13153894412) (lf 8120967257) (lf 8120967257)) (lf 3293443) (lf 117660831105070)) (node (node (lf 10847144907794593103878) (lf 900819985864589366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153045214564909216) (lf 16375513124) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359035) (lf 112161125400640)) (node (node (lf 1441222253865320480) (lf 945860935041040404) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911055) (lf 120959433277508) (lf 16040911055) (lf 16040911055)) (lf 3260781) (lf 1135043458626453624)))) (node (node (node (node (lf 1335429) (lf 4295344144) (lf 1335429) (lf 1335429)) (node (lf 1630279) (lf 105015306682418) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 9002983996548232970314) (lf 16846315731) (lf 16846315731)) (lf 3391869)) (node (node (lf 3422773267) (lf 1117010363385823256) (lf 3422773267) (lf 3422773267)) (node (lf 6107619411) (lf 891820483057057800) (lf 6107619411) (lf 6107619411)) (lf 68727732084845) (lf 119852807774232)) (node (node (lf 14832345237) (lf 1135030259721961518) (lf 14832345237) (lf 14832345237)) (node (lf 121510733439179) (lf 134148204068876) (lf 121510733439179) (lf 121510733439179)) (lf 3490065) (lf 112162266251331)) (node (node (lf 1482931) (lf 1135017065582559304) (lf 1482931) (lf 1482931)) (node (lf 7047258149) (lf 134148204068902) (lf 7047258149) (lf 7047258149)) (lf 3342663) (lf 1008916280780783688))) (node (node (node (lf 2483134469) (lf 1135017065582231568) (lf 2483134469) (lf 2483134469)) (node (lf 57729259970569) (lf 14094426194) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135041812513980596) (lf 16375513196) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 113260637044803)) (node (node (lf 98966516703378) (lf 1008905283047260188) (lf 98966516703378) (lf 98966516703378)) (node (lf 7852466197) (lf 16375513096) (lf 7852466197) (lf 7852466197)) (lf 2105591) (lf 107212853215260)) (node (node (lf 1237135) (lf 12080513088) (lf 1237135) (lf 1237135)) (node (lf 139103322218653) (lf 990900779605344276) (lf 139103322218653) (lf 139103322218653)) (lf 3522847) (lf 918834390481076278)) (node (node (lf 2039991) (lf 12818137096) (lf 2039991) (lf 2039991)) (node (lf 62129454243913) (lf 7453376416366379712562) (lf 62129454243913) (lf 62129454243913)) (lf 3424599) (lf 1008919577168183374))) (node (node (node (lf 40133852274697) (lf 113254932529176) (lf 40133852274697) (lf 40133852274697)) (node (lf 120410416455883) (lf 16375513183) (lf 120410416455883) (lf 120410416455883)) (lf 16577650871) (lf 107214597963792)) (node (node (lf 18143619751945) (lf 109963242962990) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076798001593970114710) (lf 81371108376588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034753) (lf 1134996726765027356)) (node (node (lf 303139) (lf 113261778174030) (lf 303139) (lf 303139)) (node (lf 1843297) (lf 909824986230177828) (lf 1843297) (lf 1843297)) (lf 3359023) (lf 927843788759089210)) (node (node (lf 138550948823196) (lf 778252) (lf 138550948823196) (lf 138550948823196)) (node (lf 13429788193594314408036) (lf 7969885260326791331908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297) (lf 1117012567442522202))) (node (node (node (lf 81000833945388945089052676) (lf 138550545711128) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 13758972100) (lf 882786895388639240) (lf 13758972100) (lf 13758972100)) (lf 1153058410315284696) (lf 10939121688)) (node (node (lf 6107127819) (lf 1116994970222805038) (lf 6107127819) (lf 6107127819)) (node (lf 8120901657) (lf 972886377069330444) (lf 8120901657) (lf 8120901657)) (lf 3482023) (lf 136347495284771)) (node (node (lf 10994736874783047434250) (lf 918836583665762362) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1892581) (lf 11945787430) (lf 1892581) (lf 1892581)) (lf 3350935) (lf 113262784528448)) (node (node (lf 614467) (lf 105015306240036) (lf 614467) (lf 614467)) (node (lf 1657395039200723052) (lf 118760544075846) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408241) (lf 102258473893904)))) (node (node (node (node (lf 1204363) (lf 109963242962960) (lf 1204363) (lf 1204363)) (node (lf 98531217785703672605851654) (lf 13154115652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727597867123) (lf 14093713490) (lf 68727597867123) (lf 68727597867123)) (lf 3539325)) (node (node (lf 12013707411) (lf 819740897712652316) (lf 12013707411) (lf 12013707411)) (node (lf 1089990970954113218) (lf 13288128520) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1711438235534573676) (lf 136352529055768)) (node (node (lf 270351) (lf 100067638247478) (lf 270351) (lf 270351)) (node (lf 8191345281055680184474) (lf 801722100888158228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385) (lf 119858848358490)) (node (node (lf 1482901) (lf 1135019264605814860) (lf 1482901) (lf 1482901)) (node (lf 7852564517) (lf 13288128554) (lf 7852564517) (lf 7852564517)) (lf 3293515) (lf 1135017070347386952))) (node (node (node (lf 4630814725) (lf 819740897712504856) (lf 4630814725) (lf 4630814725)) (node (lf 118760746303684) (lf 14967046232) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147495) (lf 120960775454808) (lf 8121147495) (lf 8121147495)) (lf 123156241842243)) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 1531287650886516756) (lf 118754235842568) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 2056431) (lf 918820090991370268)) (node (node (lf 2214830097) (lf 927851486481334344) (lf 2214830097) (lf 2214830097)) (node (lf 1135030266232520860) (lf 14765162516) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260709) (lf 981884785264377910)) (node (node (lf 32439015923739) (lf 115461539381256) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282160193960349040712) (lf 111062620389426) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359067) (lf 1117005970372755534))) (node (node (node (lf 1006739467) (lf 7516569624) (lf 1006739467) (lf 1006739467)) (node (lf 8634058123378647646346) (lf 134153237332072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528306077785) (lf 112163272884240)) (node (node (lf 10330573015638421454868) (lf 138550545711150) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8120901719) (lf 118753161691148) (lf 8120901719) (lf 8120901719)) (lf 17249050873) (lf 107214597963822)) (node (node (lf 1466531) (lf 119858847940698) (lf 1466531) (lf 1466531)) (node (lf 1585337444088922144) (lf 972885277557686308) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3506479) (lf 1008913531397734458)) (node (node (lf 516151) (lf 12818677772) (lf 516151) (lf 516151)) (node (lf 13429788193594314358860) (lf 115461874925636) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3309923) (lf 123158389456992))) (node (node (node (lf 3154255887) (lf 7516717080) (lf 3154255887) (lf 3154255887)) (node (lf 1695823) (lf 81371108376584) (lf 1695823) (lf 1695823)) (lf 8389615675) (lf 102265520603160)) (node (node (lf 14698127515) (lf 113254932676654) (lf 14698127515) (lf 14698127515)) (node (lf 66526426767385) (lf 120959835652108) (lf 66526426767385) (lf 66526426767385)) (lf 3227913) (lf 138551552344110)) (node (node (lf 11142328850567594852366) (lf 109958679560256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1876131) (lf 13288128550) (lf 1876131) (lf 1876131)) (lf 3473729) (lf 119859854393408)) (node (node (lf 1663171) (lf 778276) (lf 1663171) (lf 1663171)) (node (lf 8255348851) (lf 134153707094086) (lf 8255348851) (lf 8255348851)) (lf 3539313) (lf 117653515730960)))) (node (node (node (node (lf 1597587) (lf 123157382692880) (lf 1597587) (lf 1597587)) (node (lf 8486466154191170060422) (lf 13288333382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389599349) (lf 14496366680) (lf 8389599349) (lf 8389599349)) (lf 3441023)) (node (node (lf 1220629) (lf 1116978477548290076) (lf 1220629) (lf 1220629)) (node (lf 5973368901) (lf 1098987168514752520) (lf 5973368901) (lf 5973368901)) (lf 1153060609606975708) (lf 107212853067804)) (node (node (lf 188431) (lf 102266661896250) (lf 188431) (lf 188431)) (node (lf 123709890977997) (lf 81370840121364) (lf 123709890977997) (lf 123709890977997)) (lf 3391773) (lf 123158390014048)) (node (node (lf 1499191) (lf 1135043453861691504) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 852010) (lf 7047274567) (lf 7047274567)) (lf 3408207) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 927827290380009496) (lf 2617319431) (lf 2617319431)) (node (lf 1663051) (lf 1564776) (lf 1663051) (lf 1663051)) (node (lf 7986896951) (lf 1098997064119713880) (lf 7986896951) (lf 7986896951)) (lf 4496490512)) (node (node (lf 5838675991) (lf 7527172387765978988572) (lf 5838675991) (lf 5838675991)) (node (lf 103367511432038939215052822) (lf 134148204068872) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1958079) (lf 963877533110681628)) (node (node (lf 4362346521) (lf 1135017069340753992) (lf 4362346521) (lf 4362346521)) (node (lf 794719) (lf 990907376675209236) (lf 794719) (lf 794719)) (lf 3211559) (lf 107214598438966)) (node (node (lf 1126004372998078618) (lf 134153237331976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255266859) (lf 118759201898546) (lf 8255266859) (lf 8255266859)) (lf 3539291) (lf 1008923977362178134))) (node (node (node (lf 2885902347) (lf 109963242962968) (lf 2885902347) (lf 2885902347)) (node (lf 42336231399437) (lf 107756703023112) (lf 42336231399437) (lf 42336231399437)) (lf 13872528070710259417176) (lf 123158389325840)) (node (node (lf 1269787) (lf 102258876825646) (lf 1269787) (lf 1269787)) (node (lf 53332287348761) (lf 7248101388) (lf 53332287348761) (lf 53332287348761)) (lf 3187075) (lf 13086752814)) (node (node (lf 1315106069256880132) (lf 1135030263480287328) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1153045214564942040) (lf 14496235556) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359031) (lf 1135014320964337722)) (node (node (lf 175926223028256) (lf 860285395295158292) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584210991) (lf 13154222148) (lf 7584210991) (lf 7584210991)) (lf 3309929) (lf 136352529055856))) (node (node (node (lf 9346855575561) (lf 109958679560216) (lf 9346855575561) (lf 9346855575561)) (node (lf 131405532717255) (lf 311304) (lf 131405532717255) (lf 131405532717255)) (lf 8255135803) (lf 109964249595928)) (node (node (lf 1279039888305635348) (lf 7516717102) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136904298930377) (lf 851980) (lf 136904298930377) (lf 136904298930377)) (lf 3195149) (lf 12080930880)) (node (node (lf 63225610002451) (lf 981896874993221696) (lf 63225610002451) (lf 63225610002451)) (node (lf 1925315) (lf 14496235558) (lf 1925315) (lf 1925315)) (lf 3178821) (lf 7516741696)) (node (node (lf 97926681079912863791333380) (lf 12818677796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255332403) (lf 120959567462470) (lf 8255332403) (lf 8255332403)) (lf 3424633) (lf 136347495104528))))) (node (node (node (node (node (lf 1106053) (lf 918820090991050768) (lf 1106053) (lf 1106053)) (node (lf 918844288368394372) (lf 134153237332010) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443662515) (lf 13556875338) (lf 16443662515) (lf 16443662515)) (lf 3187075)) (node (node (lf 1812111379) (lf 1135019264605519896) (lf 1812111379) (lf 1812111379)) (node (lf 1071978770998050958) (lf 7248101384) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846119099) (lf 117658683621400)) (node (node (lf 14832345243) (lf 1117005965339246638) (lf 14832345243) (lf 14832345243)) (node (lf 1794139) (lf 1098997064119549964) (lf 1794139) (lf 1794139)) (lf 3408145) (lf 109964250480712)) (node (node (lf 8929043885775664726162) (lf 8265105225299742343240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7315726437) (lf 118754235842598) (lf 7315726437) (lf 7315726437)) (lf 3211591) (lf 138551552344128))) (node (node (node (lf 2483101701) (lf 123151745286160) (lf 2483101701) (lf 2483101701)) (node (lf 48933166964745) (lf 111063493050442) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135043461982863588) (lf 16376365172) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086752803)) (node (node (lf 10182728842672787832836) (lf 927840489754443804) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7852417045) (lf 1802248) (lf 7852417045) (lf 7852417045)) (lf 974959) (lf 878301993364799516)) (node (node (lf 1564833) (lf 117659824472128) (lf 1564833) (lf 1564833)) (node (lf 139103053766813) (lf 990899680093700116) (lf 139103053766813) (lf 139103053766813)) (lf 3440927) (lf 100066497396790)) (node (node (lf 11437512784544503480342) (lf 12817891336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16040911047) (lf 134148204068906) (lf 16040911047) (lf 16040911047)) (lf 3424597) (lf 1135019269370642508))) (node (node (node (lf 13355901063) (lf 102258474074136) (lf 13355901063) (lf 13355901063)) (node (lf 99739700883462732043010058) (lf 1826924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130775) (lf 12080930832)) (node (node (lf 14429905047) (lf 918820093407363100) (lf 14429905047) (lf 14429905047)) (node (lf 8191327264458147414166) (lf 9932275724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067521) (lf 89620667564060)) (node (node (lf 15100813469) (lf 1117004869854494796) (lf 15100813469) (lf 15100813469)) (node (lf 1827035) (lf 97859890626596) (lf 1827035) (lf 1827035)) (lf 3244331) (lf 107214866481210)) (node (node (lf 1482909) (lf 108864469516300) (lf 1482909) (lf 1482909)) (node (lf 62129722712141) (lf 972875383295377458) (lf 62129722712141) (lf 62129722712141)) (lf 3473761) (lf 119857707090010))) (node (node (node (lf 15944059559941) (lf 123157382692888) (lf 15944059559941) (lf 15944059559941)) (node (lf 121509793849541) (lf 7247855624) (lf 121509793849541) (lf 121509793849541)) (lf 17249018101) (lf 138549404860432)) (node (node (lf 3959644179) (lf 981886979388424238) (lf 3959644179) (lf 3959644179)) (node (lf 6510288921) (lf 120959432949772) (lf 6510288921) (lf 6510288921)) (lf 3318163) (lf 119859854393390)) (node (node (lf 10847144912192639614982) (lf 918834384642506806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 876645) (lf 7248609316) (lf 876645) (lf 876645)) (lf 3391803) (lf 112155286855744)) (node (node (lf 1597507) (lf 105013293416468) (lf 1597507) (lf 1597507)) (node (lf 131407344877774) (lf 1098986069003403332) (lf 131407344877774) (lf 131407344877774)) (lf 3342701) (lf 85763786211344)))) (node (node (node (node (lf 1597573) (lf 7516569616) (lf 1597573) (lf 1597573)) (node (lf 47834058006599) (lf 105015306715186) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846315699) (lf 120959835930698) (lf 16846315699) (lf 16846315699)) (lf 3416479)) (node (node (lf 5570453523) (lf 123152819290136) (lf 5570453523) (lf 5570453523)) (node (lf 5839151123) (lf 13153894408) (lf 5839151123) (lf 5839151123)) (lf 70926889558125) (lf 123156241842200)) (node (node (lf 990879889489084564) (lf 136347495825454) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138003542139083) (lf 134148204101644) (lf 138003542139083) (lf 138003542139083)) (lf 3522833) (lf 112163273736268)) (node (node (lf 12148170901) (lf 9298276015816687157320) (lf 12148170901) (lf 12148170901)) (node (lf 7852630117) (lf 134148204101670) (lf 7852630117) (lf 7852630117)) (lf 3162443) (lf 109964249923656))) (node (node (node (lf 4630618117) (lf 1117004865827602448) (lf 4630618117) (lf 4630618117)) (node (lf 57730333745161) (lf 14093639762) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135043461982748852) (lf 972892975212986450) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 117660831105059)) (node (node (lf 98966046916740) (lf 98966516400156) (lf 98966046916740) (lf 98966046916740)) (node (lf 7852302357) (lf 972892974139195400) (lf 7852302357) (lf 7852302357)) (lf 2105583) (lf 900827138327379996)) (node (node (lf 1564815) (lf 136351522422848) (lf 1564815) (lf 1564815)) (node (lf 139103053652125) (lf 111060607123476) (lf 139103053652125) (lf 139103053652125)) (lf 3178789) (lf 918841538581725238)) (node (node (lf 2039989) (lf 1564680) (lf 2039989) (lf 2039989)) (node (lf 66528037642341) (lf 108863597101106) (lf 66528037642341) (lf 66528037642341)) (lf 3473751) (lf 1008919579315667022))) (node (node (node (lf 9739988966106397196292) (lf 117653515911192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8634058124478226456770) (lf 118754504278079) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2039929) (lf 102265520603152)) (node (node (lf 48929945329673) (lf 113261777895470) (lf 48929945329673) (lf 48929945329673)) (node (lf 1777753) (lf 107756703219724) (lf 1777753) (lf 1777753)) (lf 8657969249) (lf 1135014318951071772)) (node (node (lf 319523) (lf 1135020367875637326) (lf 319523) (lf 319523)) (node (lf 1585337444088922200) (lf 11945787428) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3408175) (lf 927848738104918074)) (node (node (lf 1564735) (lf 115461539381260) (lf 1564735) (lf 1564735)) (node (lf 13429734148749317144652) (lf 111063828348996) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162467) (lf 1135026963804553306))) (node (node (node (lf 9887797105876965343236) (lf 918836583665713176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 14765629642) (lf 9932275720) (lf 14765629642) (lf 14765629642)) (lf 2056315) (lf 13087703064)) (node (node (lf 6107389979) (lf 1135009369000722478) (lf 6107389979) (lf 6107389979)) (node (lf 66526963769417) (lf 108858631045132) (lf 66526963769417) (lf 66526963769417)) (lf 3383707) (lf 136347495456814)) (node (node (lf 10994736881380117200906) (lf 102262098100282) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1925349) (lf 97863783039014) (lf 1925349) (lf 1925349)) (lf 3375425) (lf 117658683621440)) (node (node (lf 680003) (lf 107764957872164) (lf 680003) (lf 680003)) (node (lf 1657395039200723048) (lf 14765572166) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393) (lf 4295163920)))) (node (node (node (node (lf 1335435) (lf 112162266251280) (lf 1335435) (lf 1335435)) (node (lf 98531217821732469624815622) (lf 14966882372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121131123) (lf 14093746258) (lf 8121131123) (lf 8121131123)) (lf 3359103)) (node (node (lf 14161191059) (lf 837755296490569756) (lf 14161191059) (lf 14161191059)) (node (lf 981902380672499858) (lf 972886377069330440) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599005) (lf 138549404860440)) (node (node (lf 221207) (lf 1008906384169500726) (lf 221207) (lf 221207)) (node (lf 9224371956933029675162) (lf 9932423188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537) (lf 119858847760451)) (node (node (lf 2007221) (lf 8265123242996786741326) (lf 2007221) (lf 2007221)) (node (lf 6778560549) (lf 13556596778) (lf 6778560549) (lf 6778560549)) (lf 3342667) (lf 963882481382768716))) (node (node (node (lf 13221666949) (lf 85766202163224) (lf 13221666949) (lf 13221666949)) (node (lf 13490503876) (lf 1802431) (lf 13490503876) (lf 13490503876)) (node (lf 8121147479) (lf 1098999269853921368) (lf 8121147479) (lf 8121147479)) (lf 138549404860483)) (node (node (lf 1677910035) (lf 900805692213428252) (lf 1677910035) (lf 1677910035)) (node (lf 1761367) (lf 118754504278024) (lf 1761367) (lf 1761367)) (lf 2056383) (lf 918841536836894748)) (node (node (lf 4362346525) (lf 981894682009878600) (lf 4362346525) (lf 4362346525)) (node (lf 9298167940976811278492) (lf 9932963860) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3309861) (lf 981891933365026870)) (node (node (lf 67623924949035) (lf 14765514760) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282196222757368004680) (lf 7969903264829696196658) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391835) (lf 1135020366734786638))) (node (node (node (lf 2885787659) (lf 136347495284760) (lf 2885787659) (lf 2885787659)) (node (lf 8634058124478159274122) (lf 81365202731016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 113643749955258445950943320) (lf 113260637044752)) (node (node (lf 10330573011789929414664) (lf 100059853537326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5973401625) (lf 7248068620) (lf 5973401625) (lf 5973401625)) (lf 17249050849) (lf 102265520603182)) (node (node (lf 160531180961796) (lf 1135026964945403994) (lf 160531180961796) (lf 160531180961796)) (node (lf 12987084341976450662432) (lf 13288128548) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3162419) (lf 102265521045562)) (node (node (lf 516143) (lf 134153237331980) (lf 516143) (lf 516143)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999)) (lf 3342691) (lf 1117015865977405536))) (node (node (node (lf 5301739535) (lf 136347495432216) (lf 5301739535) (lf 5301739535)) (node (lf 61028197556295) (lf 107756703219720) (lf 61028197556295) (lf 61028197556295)) (lf 8255332443) (lf 10939269144)) (node (node (lf 14698373275) (lf 117653516058670) (lf 14698373275) (lf 14698373275)) (node (lf 123709622509769) (lf 14093533196) (lf 123709622509769) (lf 123709622509769)) (lf 3293449) (lf 100067639058486)) (node (node (lf 11142328850567594819598) (lf 1135017065582231616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1990887) (lf 108858899480614) (lf 1990887) (lf 1990887)) (lf 3506497) (lf 123156241842240)) (node (node (lf 1728707) (lf 1826852) (lf 1728707) (lf 1728707)) (node (lf 7852679251) (lf 7969939304621831503942) (lf 7852679251) (lf 7852679251)) (lf 3277173) (lf 119852807421968)))) (node (node (node (node (lf 7158066364012550996100) (lf 12080513040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1646665) (lf 1098987173548294214) (lf 1646665) (lf 1646665)) (node (lf 8121131109) (lf 14496399448) (lf 8121131109) (lf 8121131109)) (lf 3473791)) (node (node (lf 15944596496403) (lf 1134992876326207516) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852466259) (lf 13556596744) (lf 7852466259) (lf 7852466259)) (lf 1056891) (lf 98966515769372)) (node (node (lf 86441664369572614215221262) (lf 1116994974249844794) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139103322218715) (lf 97866467393556) (lf 139103322218715) (lf 139103322218715)) (lf 3473693) (lf 12080930928)) (node (node (lf 30239992635415) (lf 12818571306) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274535) (lf 16375513130) (lf 7047274535) (lf 7047274535)) (lf 3457359) (lf 112161125695564))) (node (node (node (lf 4764803079) (lf 963856087935844376) (lf 4764803079) (lf 4764803079)) (node (lf 50033081294923) (lf 852063) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798679) (lf 134148204101736) (lf 7986798679) (lf 7986798679)) (lf 13086425104)) (node (node (lf 3691175943) (lf 900805694897848348) (lf 3691175943) (lf 3691175943)) (node (lf 119311441748167) (lf 81366276538380) (lf 119311441748167) (lf 119311441748167)) (lf 9445859000902036996286) (lf 981874339434151964)) (node (node (lf 6509830169) (lf 927853685504589900) (lf 6509830169) (lf 6509830169)) (node (lf 778331) (lf 945837292588253204) (lf 778331) (lf 778331)) (lf 3309863) (lf 1116999922186387510)) (node (node (lf 1532085) (lf 12818087948) (lf 1532085) (lf 1532085)) (node (lf 7181262891) (lf 14765408306) (lf 7181262891) (lf 7181262891)) (lf 3318163) (lf 117660831318102))) (node (node (node (lf 5033385995) (lf 112162266251288) (lf 5033385995) (lf 5033385995)) (node (lf 59928551710733) (lf 108856348868616) (lf 59928551710733) (lf 59928551710733)) (lf 13872528070710125199448) (lf 10939662352)) (node (node (lf 1946378259) (lf 900822184887795758) (lf 1946378259) (lf 1946378259)) (node (lf 48934106505241) (lf 11945787404) (lf 48934106505241) (lf 48934106505241)) (lf 3195139) (lf 109964249595950)) (node (node (lf 1315106069256880132) (lf 136351522422896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1013431976714764448) (lf 1802276) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424567) (lf 109955995164736)) (node (node (lf 175930450911294) (lf 909832138022010900) (lf 175930450911294) (lf 175930450911294)) (node (lf 7449960495) (lf 134153572876356) (lf 7449960495) (lf 7449960495)) (lf 3178861) (lf 138549404860528))) (node (node (node (lf 18143082815497) (lf 1117002666804314136) (lf 18143082815497) (lf 18143082815497)) (node (lf 113813078204559) (lf 14764261384) (lf 113813078204559) (lf 113813078204559)) (lf 16980599003) (lf 112161125400600)) (node (node (lf 1279039888305635340) (lf 136347495432238) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 123159866687688) (lf 884748) (lf 123159866687688) (lf 123159866687688)) (lf 3244301) (lf 12080144448)) (node (node (lf 63225878437907) (lf 1008918473160097856) (lf 63225878437907) (lf 63225878437907)) (node (lf 1990851) (lf 1802278) (lf 1990851) (lf 1990851)) (lf 3195205) (lf 13087146048)) (node (node (lf 125907840344261) (lf 134153237332004) (lf 125907840344261) (lf 125907840344261)) (node (lf 7718199347) (lf 1098987168515031110) (lf 7718199347) (lf 7718199347)) (lf 3449251) (lf 138546786795536))))) (node (node (node (node (node (lf 1138821) (lf 12079972368) (lf 1138821) (lf 1138821)) (node (lf 1026930679425286276) (lf 12819251250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577880275) (lf 134153975529546) (lf 16577880275) (lf 16577880275)) (lf 3219847)) (node (node (lf 3422724115) (lf 113257214492696) (lf 3422724115) (lf 3422724115)) (node (lf 8781650092016033906830) (lf 11945787400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298289549712696230074) (lf 117660831105048)) (node (node (lf 10805813397) (lf 1117012562409111598) (lf 10805813397) (lf 10805813397)) (node (lf 12765696389844703002650) (lf 14764834828) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3440913) (lf 112162266251299)) (node (node (lf 8929061900174174208146) (lf 8265123239698251857992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852597349) (lf 118754504278054) (lf 7852597349) (lf 7852597349)) (lf 3227975) (lf 918844288233209928))) (node (node (node (lf 4630585349) (lf 7516717072) (lf 4630585349) (lf 4630585349)) (node (lf 57729259986953) (lf 111063493083210) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135043461982863540) (lf 884840) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 10939293760)) (node (node (lf 810733704834072708) (lf 963869286773473308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7852466245) (lf 851976) (lf 7852466245) (lf 7852466245)) (lf 115457138689183988937637950) (lf 837759151358033948)) (node (node (lf 1269911) (lf 119858847760448) (lf 1269911) (lf 1269911)) (node (lf 139103322218701) (lf 882786897804951572) (lf 139103322218701) (lf 139103322218701)) (lf 3473695) (lf 107214598045750)) (node (node (lf 1107989974220161174) (lf 105013292728328) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577781959) (lf 107764085456946) (lf 16577781959) (lf 16577781959)) (lf 3359063) (lf 963883583041880142))) (node (node (node (lf 13745036271623) (lf 4295344152) (lf 13745036271623) (lf 13745036271623)) (node (lf 99740291179273090748661770) (lf 16375513151) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880279) (lf 13087703056)) (node (node (lf 13745439023113) (lf 9150503880653881835548) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076798002144061571222) (lf 972858889278226444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658034801) (lf 107212853608476)) (node (node (lf 15033704604) (lf 1135019268364009548) (lf 15033704604) (lf 15033704604)) (node (lf 1827031) (lf 311332) (lf 1827031) (lf 1827031)) (lf 3309867) (lf 918836589504331834)) (node (node (lf 2072757) (lf 516108) (lf 2072757) (lf 2072757)) (node (lf 68727060930661) (lf 7453376426261984362564) (lf 68727060930661) (lf 68727060930661)) (lf 3490145) (lf 119859854573658))) (node (node (node (lf 42333143965709) (lf 12080513048) (lf 42333143965709) (lf 42333143965709)) (node (lf 120960038027460) (lf 134148203315208) (lf 120960038027460) (lf 120960038027460)) (lf 16712114393) (lf 138551552344080)) (node (node (lf 6107127827) (lf 1008908577555300398) (lf 6107127827) (lf 6107127827)) (node (lf 8120901705) (lf 107759119400972) (lf 8120901705) (lf 8120901705)) (lf 3326211) (lf 123158389325870)) (node (node (lf 32438747488267) (lf 9298059833138968330294) (lf 32438747488267) (lf 32438747488267)) (node (lf 942115) (lf 134148204068900) (lf 942115) (lf 942115)) (lf 3506491) (lf 112163272884288)) (node (node (lf 565315) (lf 105013293449236) (lf 565315) (lf 565315)) (node (lf 62129856946281) (lf 111063962566726) (lf 62129856946281) (lf 62129856946281)) (lf 3285391) (lf 3087204368)))) (node (node (node (node (lf 1335431) (lf 136347495284752) (lf 1335431) (lf 1335431)) (node (lf 56630687948871) (lf 13153894463) (lf 56630687948871) (lf 56630687948871)) (node (lf 16309182643) (lf 118761349382226) (lf 16309182643) (lf 16309182643)) (lf 3441021)) (node (node (lf 10134659219) (lf 1117015860944044056) (lf 10134659219) (lf 10134659219)) (node (lf 7718264915) (lf 972885277557686280) (lf 7718264915) (lf 7718264915)) (lf 14020102025499227619436) (lf 123158389325848)) (node (node (lf 270363) (lf 138546787516462) (lf 270363) (lf 270363)) (node (lf 121510733373595) (lf 882786895388770324) (lf 121510733373595) (lf 121510733373595)) (lf 3277077) (lf 113261778591822)) (node (node (lf 16443154611) (lf 8265123241897275113548) (lf 16443154611) (lf 16443154611)) (node (lf 7315693637) (lf 13153894442) (lf 7315693637) (lf 7315693637)) (lf 3195211) (lf 1117002671837872200))) (node (node (node (lf 2483200005) (lf 85764994203672) (lf 2483200005) (lf 2483200005)) (node (lf 119310502125765) (lf 14497079384) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 9002984000946279481426) (lf 2023543) (lf 2023543)) (lf 119859854393379)) (node (node (lf 810733704834072708) (lf 1116991674104348700) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531272257321074708) (lf 120960372588552) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 2105535) (lf 918820090991108124)) (node (node (lf 8191210140627507527822) (lf 138550545711168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135030266232520908) (lf 115458653700116) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195173) (lf 927841589735833654)) (node (node (lf 16644489396) (lf 778248) (lf 16644489396) (lf 16644489396)) (node (lf 66528037642313) (lf 990900781618610226) (lf 66528037642313) (lf 66528037642313)) (lf 3490135) (lf 113260637323342))) (node (node (node (lf 9740205138888510980100) (lf 119852807602200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8043708269824413548682) (lf 14765514856) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528440393833) (lf 10939269136)) (node (node (lf 10330320810210796666888) (lf 123157382692910) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6510288983) (lf 294924) (lf 6510288983) (lf 6510288983)) (lf 8657969217) (lf 12080930862)) (node (node (lf 352291) (lf 1008923976355545174) (lf 352291) (lf 352291)) (node (lf 1585320401457315872) (lf 120958224842788) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440943) (lf 981886984287633466)) (node (node (lf 532543) (lf 118753161895948) (lf 532543) (lf 532543)) (node (lf 13429788193594314408012) (lf 7748542345840383574084) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195235) (lf 1135026965952036954))) (node (node (node (lf 9887797112474035109892) (lf 112155286831128) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 120960038027460) (lf 120956211331080) (lf 120960038027460) (lf 120960038027460)) (lf 8389615731) (lf 100066497314840)) (node (node (lf 10537361555) (lf 109955995140142) (lf 10537361555) (lf 10537361555)) (node (lf 53332287234073) (lf 108858899480588) (lf 53332287234073) (lf 53332287234073)) (lf 3178761) (lf 136352529055790)) (node (node (lf 25841409253391) (lf 900822187572265018) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990885) (lf 13153894438) (lf 1990885) (lf 1990885)) (lf 3408193) (lf 117660831105088)) (node (node (lf 1614019) (lf 111063492804644) (lf 1614019) (lf 1614019)) (node (lf 1990771) (lf 13288407110) (lf 1990771) (lf 1990771)) (lf 3482023) (lf 112155286503440)))) (node (node (node (node (lf 1597579) (lf 117659824472080) (lf 1597579) (lf 1597579)) (node (lf 118211393167559) (lf 107764958167108) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389566579) (lf 134154512400466) (lf 8389566579) (lf 8389566579)) (lf 3383707)) (node (node (lf 14161240211) (lf 85766202310684) (lf 14161240211) (lf 14161240211)) (node (lf 1089988771729391762) (lf 120959567183880) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249050845) (lf 138551552344088)) (node (node (lf 221199) (lf 102266661503034) (lf 221199) (lf 221199)) (node (lf 9224371956933029609626) (lf 81370840088596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073) (lf 123157382692899)) (node (node (lf 16443154581) (lf 8265123247394833252438) (lf 16443154581) (lf 16443154581)) (node (lf 16443547845) (lf 14496235562) (lf 16443547845) (lf 16443547845)) (lf 3375437) (lf 963882483530252364))) (node (node (node (lf 1006706695) (lf 900805692213133336) (lf 1006706695) (lf 1006706695)) (node (lf 118760746303684) (lf 1802335) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147447) (lf 118754504409176) (lf 8121147447) (lf 8121147447)) (lf 2349006864)) (node (node (lf 1677910023) (lf 918820090991345692) (lf 1677910023) (lf 1677910023)) (node (lf 65426781003847) (lf 1098997064119549960) (lf 65426781003847) (lf 65426781003847)) (lf 2023663) (lf 927831143905607708)) (node (node (lf 6509830173) (lf 1008916279774150728) (lf 6509830173) (lf 6509830173)) (node (lf 1135028616763637916) (lf 9932996628) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326245) (lf 1008913531129298998)) (node (node (lf 11585104751532957909018) (lf 12818645000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315742795) (lf 909824988243640370) (lf 7315742795) (lf 7315742795)) (lf 3473755) (lf 1135020368882270286))) (node (node (node (lf 5033271307) (lf 138546786975768) (lf 5033271307) (lf 5033271307)) (node (lf 1679437) (lf 2416017416) (lf 1679437) (lf 1679437)) (lf 13872528070710259515480) (lf 117660831105040)) (node (node (lf 10330573015638421454856) (lf 100063074762798) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 53332287348809) (lf 134148203528204) (lf 53332287348809) (lf 53332287348809)) (lf 17249018081) (lf 10939269166)) (node (node (lf 160535408844834) (lf 123157382824032) (lf 160535408844834) (lf 160535408844834)) (node (lf 141302345474265) (lf 13556596772) (lf 141302345474265) (lf 141302345474265)) (lf 3227955) (lf 107214866874426)) (node (node (lf 1564859) (lf 105013292859412) (lf 1564859) (lf 1564859)) (node (lf 7584211047) (lf 14765555780) (lf 7584211047) (lf 7584211047)) (lf 3178857) (lf 1135030262339436640))) (node (node (node (lf 3154239499) (lf 963880277192015896) (lf 3154239499) (lf 3154239499)) (node (lf 12322920488879339945998) (lf 294920) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255332411) (lf 4496818200)) (node (node (lf 1286173) (lf 119852807749678) (lf 1286173) (lf 1286173)) (node (lf 136904298930391) (lf 14496235532) (lf 136904298930391) (lf 136904298930391)) (lf 3326217) (lf 102266662314042)) (node (node (lf 32439284424723) (lf 927853678659469376) (lf 32439284424723) (lf 32439284424723)) (node (lf 1892547) (lf 13556596774) (lf 1892547) (lf 1892547)) (lf 3522881) (lf 123158389325888)) (node (node (lf 1613893) (lf 115461539381284) (lf 1613893) (lf 1613893)) (node (lf 7852679219) (lf 972886378143219782) (lf 7852679219) (lf 7852679219)) (lf 3252619) (lf 123151744958480)))) (node (node (node (node (lf 1089541) (lf 136351522422800) (lf 1089541) (lf 1089541)) (node (lf 57729259987013) (lf 13557555274) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389566565) (lf 134154915053656) (lf 8389566565) (lf 8389566565)) (lf 3506559)) (node (node (lf 1677893651) (lf 98966516006940) (lf 1677893651) (lf 1677893651)) (node (lf 5973368853) (lf 972888576092618760) (lf 5973368853) (lf 5973368853)) (lf 1056887) (lf 98966986522652)) (node (node (lf 1319067) (lf 109963242963008) (lf 1319067) (lf 1319067)) (node (lf 123709890977949) (lf 7969795161945964691476) (lf 123709890977949) (lf 123709890977949)) (lf 3490077) (lf 136351522422819)) (node (node (lf 65424633258023) (lf 105015306608690) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986798663) (lf 118754235842602) (lf 7986798663) (lf 7986798663)) (lf 3490127) (lf 112163273179212))) (node (node (node (lf 2617434119) (lf 981870486713761816) (lf 2617434119) (lf 2617434119)) (node (lf 58829979639883) (lf 1826920) (lf 58829979639883) (lf 58829979639883)) (lf 7986798647) (lf 89620666875920)) (node (node (lf 5838921751) (lf 7600977378459460927516) (lf 5838921751) (lf 5838921751)) (node (lf 135804250415303) (lf 81366410756108) (lf 135804250415303) (lf 135804250415303)) (lf 8658067577) (lf 981891931620196380)) (node (node (lf 4362346513) (lf 963882482523619404) (lf 4362346513) (lf 4362346513)) (node (lf 778327) (lf 990910675210141716) (lf 778327) (lf 778327)) (lf 3326247) (lf 1135007172595253302)) (node (node (lf 1532061) (lf 14965571596) (lf 1532061) (lf 1532061)) (node (lf 16040943819) (lf 11946229810) (lf 16040943819) (lf 16040943819)) (lf 3375457) (lf 1117010368419266646))) (node (node (node (lf 5033517067) (lf 113261777895448) (lf 5033517067) (lf 5033517067)) (node (lf 59928551661581) (lf 98312) (lf 59928551661581) (lf 59928551661581)) (lf 136905775554777) (lf 13087146000)) (node (node (lf 1946378251) (lf 918836583665713198) (lf 1946378251) (lf 1946378251)) (node (lf 66526426882073) (lf 972875381952888844) (lf 66526426882073) (lf 66526426882073)) (lf 3219847) (lf 112163272884270)) (node (node (lf 56628540203047) (lf 138550545711216) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445746397716005191840) (lf 852004) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473719) (lf 109964249595968)) (node (node (lf 1441222253865320480) (lf 12819005460) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449731119) (lf 972885278631592004) (lf 7449731119) (lf 7449731119)) (lf 3195245) (lf 138551552344176))) (node (node (node (lf 1224996691971784716) (lf 1135017065582231576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 131405532717199) (lf 7248068616) (lf 131405532717199) (lf 131405532717199)) (lf 16980598971) (lf 112163272884248)) (node (node (lf 1279038238836817932) (lf 138546787123246) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136354476007638) (lf 16375513100) (lf 136354476007638) (lf 136354476007638)) (lf 3293453) (lf 109963242962979)) (node (node (lf 11289920813158002606098) (lf 112157702848576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990819) (lf 852006) (lf 1990819) (lf 1990819)) (lf 3293509) (lf 136350381572160)) (node (node (lf 125907571875973) (lf 1564710) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577896691) (lf 115462277578826) (lf 16577896691) (lf 16577896691)) (lf 3473785) (lf 85764994203664))))))
set_option maxRecDepth 524288 in
private def p19143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a42e541878132103c0c3460d89220e34249460b829e327a302c43519590e860a683a08bfb009463445f78992324a2f7c33d1951096e12e825a8bb3017c627420983e60822274c1d509d1077e0e781de8b93079c64345bd867a31e22dcc1e90bb115e60178c5682b7052c0ad4155829605520b9c1d502e505b60a7816c82d7053c0b544ed827e13b21a9c33b06a508460f48210842b07a410a41a583a606920b2c14d02c9058e0a6816282eb07540ba424783d6091a0c0c151030107760e781dc83b7073c0ed41fb83ce07ea109c1e904250c2619e830884ef0d0413b45258af214922bbc5790aed15a62bc85688a3315e428c450d8af2143208ec5c90239147e2e4851e8b3f17242cf456b8b9216e2285c5c90a15145e2e48516800715ac00145378ad614da280c56b0a0113de2b584f68ab315ac2ac44e38b7a138a27fc5bd09fd17b62f785ec8b3b17bc2ce45518bde15422d2c5fd0b4916ae2fe85aa8beb183430545b58c1a16d22d1c60d0b45159630685648ba3185c2e844e78c2e139a2d9c6170b65169e30b85a68b33185c2cc45638c2e158a2adc6170ab5179e2f385f48b2317dc2c844fd8bee13f22e6c6050b99136630284d8894f187425346198c42129a30ac619094d175630f84a68ba7186c25345d18c2a129a1b4c5d106d1173e2e783688b9b17341b4452b8baa0da2294c5d306d10476294811c8a4f149c08e45258a560472291c5250239139e291811c8007139c00144e389c6000a270c4e10005137626e800289b31364001415d82960e340ae4cbd806a160a0dbc1d1036d06e60e881b8860f0cf418342b9867e0ae215dc33f057509e61a08278848b07ac122424983d60922121c1eb04850d3619d834c869f0cec1a7429b85520a6a1a8c14306a102c61a280b0993b07d464e4c8f8282323a0f1c4d103c5325e1de8c9699770e4462f4c7183a231c2635c1e918d5310e1928c42850f0d241434311868a0c42101c1ef040509560f98254849f07cc127424d83e60932141c34905050a061a48280834f07640d3429383ea0a4a0ddc1d70375060e0a98182830b054c0c2429583ea0a5210dc1f104350b2e1a382ca85930d1c16442c7868e0b1a0c4c1530311061e0a98186843307c410c425183e60942129c1f304a50a660fa829885870d1c16142c5868e0b121afc34306bd0c661a28318862b0d1418a4313868a0c4a18bc345062d0d761a1835c86b70d0c1ad436186860d8265cc035188d32de08580aa996b034c659c5c30a2b17f428a45af8b9216ba2aec5fd0ab90d4619d84d106a10a5e0fa8296996304d4657c0e101f532b6264833f19520a2c2d985b50c2e18342df85a91926044415c4cab8b9603ec290c5790a4132860a18ca0995303b423d828b060d0d5619d8354994f0bac17182d3111132962e185fb8bfa17ea651c4ab0962126a14bc40f01320a5a650c33b09a20d4463981e0993f0ee402a836902d617542a4c56b0a9108261328208993b025414c4c9b868e0d0c17f417f82a205fa629c1f5052d176e2ed84f58b7a13d22a5cc530a9513a6039817487430e841fc819f06d2059427485d497ef0e241da4b07829e01540b64af395e62f7c1138bca95e708ac1108bf695cb2bcc5728259160d32662608490989f07ac1de8c4f192d096e12d8be2992f053c02f816c8aff16f42bf45118b7a144264ac499084d324e171835099230f6c0ea807302e517ae26084710792124c1f5860b0c1a17aa0efc4c503bd323e19d84cd06a532361c883b9029e015462f816b1917150429645558c0a15520d1c1d303453226278857c83c7073c0f14c87804e07ea642cbd504be2bda641c6170a9532062e0851b8c1a146a63fc3ed18a6166263ecc7d17b631dc5e64c7d98fa096c12c8afc98fb301412f8af098f7045c03f4c7981c60c2263bc25d04b22b8a63acaf91846097c5eb4c738aea171e2e485c683c7050c0f14c7188f603b40db4c6f868a075c24284bc98db0ffc1c08443085131861b48c6107a1056e1c5815a98d70e8c020821498d30564633c04f0c0f14bc278c60709e131960a5852d02b5318e2f0853098c3177430285cc82af052c0ab4c5f829600ac0ae43cd876e0f3262ec3b9079917862fb85e098b70f141d944e58afe139462cc53502b1315e1c9815c8a7f04741a885230c2e16fa287c53307a7179c28743cf8a2e172430040b188fa0c52055c0b1001202aa1b1c34306c50d961e98365079d023e048808f025d08160f78204850b0d2414244e989d214fa62ac53d0b1316f42c44c538c2e17a22c6c6050b19160e0f7820889b7136c2c14c4783de311a2a0c6050a8131461dc8c508bb30e6c10944df89be17622c2c4df0b09081e0f7820698a317741e84c4f848e164c2a34c4d87a2312e2c686050bb9312626083ec8a77181c29d4c47872e0822057c093015d164e27285928a73181429c45578aae15162fb8544988b0e741da45098b8a030e2f7850881830304061801c988711f4079831489db01cc04044eb8ac6185c30441e1839e0782216c3db099a0cf4039814106a616fc2e284ed09d616cc28485ed061201fc12e83ea884f10b41b7842691170b9417182cf11152a5610f822b04522a520acc14b02b131063cc8b3b85161e5a14dc29b16752af661f8c410042009455e4c41987e29a40158a54987f008c014802f14ad) (ReplayFast.packedGroup 6 0xc1407b8489066e2cca0b1c39d0076058a123c057076e091a6e2c39b044e00f41094dc3873a352a645c39b044e0ed2123c25d048d2c1e1dc815919162c1a606c44b1819313602b83b704ba31341234a5b8056009452d4c9d861632726e0c1df09ce15b264ac19508ce32526bdc1951af536fe09a8d229b7b0e5401981589b7703340284db98aee180a295c1810ab214aa6dbc4cb1b6b115c6d9cd250c0518761e4861c9b6300ec0284d8f8a6e056a2f2cd8f0bc936561cd83b28a8f151c27f8d80992f00bc6ca89a6942f100c62949f7810e02244f58d8313ed15261de8549192d27b650b838b071227b250bca17072a27e26d7c22b17ed16b62ce85ac9b5b023426c4dab879e034a2a5cd730a9613a26d4c03d00a1369e20a8da5878a17326d1c05500d936866c7852a997f13940fd45b9804e089c29a857f0b92097c12c839b044e00f429685350a5e136c27a84df0b72014402783b3027201d41f38cbe9b3f0094296815a9b3b00940ad4d379a6e0ed26cdcd0d076536661dc85cc9b2f0ef41234d95804a008c4eb4d938012160a687c38b1a1e056a6c8c34100f20472529c39314a5363e29b81589b1b348407d4d8b80ae14d427f806e84230e6c1084d8980be0ef41244d8780ae01ba6c2c5331ad7179c21043d387a614cc6b54d8383ae076404c840f03110f2e2f083ca9b0301540374d7f87722c1a6bec4fd0a6135ee23381ae9af311340d74d77844e0e6c01e82149aeb02540564d7387b60faa6adc2df1ab535c60e884730ba135be2678cd9827e3362206c5770c31102620684089adb11cc2494d6b805e0552689c0791a2535160a080751a8a0d526b4c0511acf181c0ac4d6581ea121418a4d3f898634fa6b1c4d71abd35860708473036d357e0a2835e9abb05041aa4d5b817610d415c4d598a6e14aa28ec5ed0a39355e05c8437034921f617182e110f9303606282ca915f04f44574bd188e2327a572c43508ad096e572825b17a2097c6064d55899204f417888ae820f0c7c1b0408f820e023a6a9c0350159353e0dc8d4f03c135460dc8d4f8aca15ba697cd2f03f5353609f8c91099e320c2b681e09a3704cc26080671a3531ee099850b0a3e31ea284c50900fd149e293807e8a7f0cec16d80bb0a7d352e01d81649a93012c06b4d47826e25726a2c2771a8716742e24d41818a0b2269fc3551927324c2484c9f8986327a69ec1f503e60c4a68cc3d90a06142c2cc85f11a3104a612584a9095a0c5c09482849a7700ec1ce86209a73038c1834d3789be173a2c9c27904ee0e6c2c982489a6b03940db45018a021602699c16d007634c627185469a5f0ed42bec4df0af934b628a857103c134ae1b68379085134a62d585c2997f32fc13b40f9814603e2693c5b50b8134962bb81e09a47078407e8d218a3e15d268fc07500fd3476061857303c1346e1e48ce6928b169c2df835481e303844a240ef81de03c400e4d1984f2088c1f645278186149a2cdc5b50b35345e1cb8428885b03b423d842c888f111c25e4d15847a344e1ef82768813102425e4d1187be05ca687c3b51a1b137c2974d0b87ee1732684c5750b8e0d522c9c5930a5133ce016806e98cb13646324ce780e60f6c30e4cdd81c203f265fccbf00fd2586039807e92bb130c1a9494588e606e2496c397040d2476262881f83c2124c29dc5f50add13ee40f853b039213ec4a2895d12c213041e4892d027e339a27dc91d0a7613ec468c4d519e513ee40f84fb027e24b2434c04b010113ee4ae89610982095c29d80f7125a336c2ba856d0ae6142c64185ed10d223441ed8cfd09da324427483eb07da01240258055078e0e7403783b509be13ea664c14309a1256666483ea923b256440f814119b922be1aa8cb301ad14ee4ae881f115e04cc4968cdf0aea142c28f853b128a019c63d453b8a7622bc49684cf19be15d428585730bda21a412b856d190612240e0891d11a20f6c67d84ed192213a41f6804b02d20e741c283d1076a137c2ef4cf9847609da283c5150a0d1c8608b8cd88e3f14241aa454588f608f4184454380f209e229dc961115e24b40e5881f11a225740d883db00e6337c2b68c8302ea05cc2b985ed0aea142c09a84c5039e1c8438f8cf919fa0fb427683c3078e2c1c1ce803b0a8615042a2853b0a5a0da40b2815708de10ec4f985d09a0f04d42684d05890a0c62681c0a301a5340622080bf057533561ec8cd499ff01d413c822707d933f60398cd983c2336403f4cfb87b633e666f8ccb07d533de290861299eb03b41844c9f993e0d4a63dcc7b01f933ce0a2832b06c133c60a2832906c133be079831699db0f6413b4ceb854a2f4a674c0e308e20c22673c1e10ade15cc2fa85ed07d6128c2494ce5872232ec631cc6307a1338e05180fa99c304dc1a94cdf826a336a66ec4d11259336e26781e099b3142c2ba44d189a2078466bcc7306a5335603a827699a7030c0404cd18bda0fb2667c0fd19020d4a666c3d9041a09e2665c5770be533266608354998f145c2ba4cc581c611c4145830699870d4c660c5c70be1186e30d8080997f16642814cad87be05d2654c471060d327e2498c938bea1702643cc8f18f3142404045498a9214aa634c27104d6092c1994c578176034a627c5d10b7d188627185288c3f04742ea461d80fe0fac30dc50d0be5185e03a80808ad3)) (q (ReplayFast.packedGroup 6 0x8845f040438086086271ec37f0531262617282e91311380e0a987711c061d0a718ce310a2513ae2758d6c9c770bac71542b185160ac271cc0b3034d38de0c98cb69c6b12fc09882eb0146106c6d54e338262340a2b0cde90ac2171c2fb4e3181c6139a717c37506f20f92716c3410a8a11ec7134e09826238240f04e2b814604ec0ef8e098ae215d428a851f1c1136ae05c84371b55381e09082c68a47381c2914d67827a359a704ce0901a50ac61758d5b0562168c2d44e29867e33142388e278b6a18521f1c02518ce3672094c3e3025132ce25f841b08ad0d3e051834f19660342712c1f503e20b0a711c2e50176251457282a50691127e23d80ed060d1176201842888b3117424f84589c3b387447f4e2188e6387e20d849099570b8409b8caa8b3715142cd8d14996b04f405c8cb49c3b106c47e4cef8512303207fc0a301fd0c961928cee89c313840374dab9b56115a70dc4c906a932ae655834e996b32d41a740c5818a069a05fc0bf0571386605188ac9c2f297c57d822b15c522be26688ae9c2b0a2c15c4e1385ea3502457c0b9115d13c605c8de889bb13c426e4e11886a0aea707c4cd06a92bce05c80d2834b15740d242c195e60b02706ca7716a208ac5af4e0b842e0f92245c48b0ba12c260128d9d044e00f463343cf81ae0f3c22b4aef961229941138aee997f0bbc6ae4517806632fa1e5c3cb0a6104460908362820316d42b740ff81fe043c08040d988ba180428b80d581b2044406a4e09822a03ea703c55d1bd1374e2648dd29c0b0c8424d4e0381ea06ea700c2fb035d2a564958ca112ad0b065598a95151d011602282c1043521f6172887c9bff10dc05c861e9bfb132409e82f106a9162629e858918d537ee12e82769bf3008c53a4df7841a0aea6fac4750491374e1768dd306a93226013804f0b9332242e44df387ee021c0c04df1882617326f2c0871489371e2fc845699ff009467f454983d6152229fc13d0a7d359e25f8dc68b730e3c2dc454b87b6152a67dc4cf19f533f609f8cfc8c0b0b643024ca79bca359a1f0cca707c114260a08508928b0b644a24d9183aa364268ac0791a291516076854492c304fc4b044d1828213422fbc33b0bed296e0198a5a820f05140834c43826a077a2bcc14b0af10d161a28c429bc30e246f0416b80aa0ee40b54def8616094a6a0c44b1a81063e202818f085137b60a58deb89b214b40aa4dc785c6371a6f4c4370345379e1a98d4304f10efe079831486bb05141ae4255877e0952545ca8b1bce37941138bd89bcf359c5464a8b9bce359c5454de797923796115822117dd359e553821f152533fe6b3804c8d0f04ec06946858d0a1a1c1c04b3f826a04fc09d87e493330b9459f488b913e028c42c43e19116223c44582d513310c5e1ec80750aea15cc285859f0bda33fc040412987c20e02091c31b049604a41b0811f02460c5c25982848a1301cc2848c8e9bc701d41ec82789bbf12b4259849a9bbb134c2354dd787b2372a6cdc2cf0bde349c1a74d99826e03ea6c9c13519b92fde14a836f1b2529161fb817e928b132409e89451ab528e657285a70bf1288e2c48534942b366c0ac49c1873a09344e04a03804a00ec6b4457d829e0e146cc424d849a27d2272c57d17ed09361268a44866b00ec2fe424d9406288c2728a3f066a097c51c824d14290cd61dc802b07160d0c1a28ddd0a6a14c427f85e11b020f4407b8489066a28e2272ca23147e28e412b802b0716099450a84e51bad37760158de2944728e45228a3f070a37745118057076e09746ef8de513e9377e1a183450a6a14c427f8dde9bcb28fc5228ddd1bc70e140ac4de1845617226efc5e100de0f44127c0f7049d377601589f49bb710dc2e84dd9873a0eca6ebc1fb045626c26eac1e118e60d42280c50103f50bf61a1834705f91c7e03a81410e3e0202109c0410746084a6e9cca508b50d2665a8354849b0994126424f89120cca126c3450692093c126800706da160a6e8c1a7035d344603c8d1089fb04dc660835289e713f42794dcf899e0f646e6c13f19a207826e5c4cd191e330666083ec89c313f42704cd199a215ca29dc53b0921348e26a832b1abd1c86033813309821c84691481f898a11c440f4dc78676106c2fb8ca508ad155e0c085571afd316627f8c58861f00d40ffc1ff14d9080623e831083ff0a945554147806a007c0038005072e08040ff8147054a2aac0028007003e051c18782a515fd11a60d68302861f0014003801f028e0a945b18005000e007c0a382a518560014003801f028e0a7c1528dc7029602241c1836b03da0564296852f09b6137c18784690736089c01e8c8b042a136422682b500ae0c046054469803e0564296858d000a301c1238bf304e60862187c01f0706056429684db06da001c12882731b8a0db4003825104a60a9414f800506d60d146128a49183e2fcc187830d043609f413d82c1057e04bc25e835908d20c0a6e3cc3d16ce2c2c55d8cbb0a5a052c044801f03da2e2c01d84d900aa2e920a3cb3514da0e0c5628dc716720db41c1836b1622051c5964dc981e60c620a3c25304a2056429684db04e6371414e8b29068a086c13e89df16662cc418782c1025e0d640a381090671051e1ac8325028d371e59b8b1104ba0edc02b81590a5a14d4298858d09fe1784124806f07a2) (q (ReplayFast.packedGroup 6 0x7d41004a9187b22562356ca910d5914862dd85211c7f338c33c4e1b888a389270cc1f103ea10dc21a8727181a1dba666c31f19991536176854c9b3f111417b8e249a870c8c6664aaf8e8a11c46828772952319a40f7864100962abc54882a314dd34f671f8d3c955f07d45574ccd81e634f2205c40b0525327e20d8c9d85d636aa644c5650219316e1e48cc297872f5460f82ad16612ede09b8c9e976b100c2154baf9c32219a5d5c4d7191103be0778afa969f015c03645ad89aa0c9c1ad4147840a051c101454788ea34e216bc07505ae33346a18d5c8897050470d4277886a0b7c05d83d900ea09dc2d682b8818b112c06244e5845613946f04529861602621e0c5471afd0a4601e81ed09b613641488d76851b00f41cd81ed00420e140a780550772173c294858509c60a346bb425184be09445d3430d87820c341294b4b880e0a62128c25116962c7412b856496972d2c0f4825104ba095c10e8bbd163a2ecc65e8cb907060dbc5e08bbf193a2d341cd8bb902960fd45438d9d1b3e14bc2e684df18b52d2e12b825d04a22d2c5de8b1d17662eb465e8cb9045e0dbc5e08bbb053a32745dc4b4b8aca2c72128c25d04ae094400480130b060db45a582891d412d2e5a78bbb053e2ee2128c251150e09747518b4b17762d3e543825700522d3c1018bbf045e2d345dc8bad029636740f68089007a2c24296806309b12d3e1cb8bc1054a2ee25a5cc53169e0af45a58bbd1cc22eda5a7cbb51cc22f0a5a5cc53056a2d2c7308baf169d2d2e5d58b4a9d47094412e829f17722ef47308bb297573a8c5d54baf975e3a8e73b8d7684a32a1c12b825d06f20dbc2c18203000e094414f8ea1977a2ecc6f78bb884a3097412b8bbf169a2ecc5dd8d9d04a208bc2968273175a136c6e24e9f88063986185829899f30db41bc842a8bcb1794749461d843a080a0b0c555029a0fdc04385cd09b2058452245b78aea167c1ec807519f209b2223c347088d1516260861c822708f423d80ed0a8a0c242db81130b3a09da2d1c4c70ae215cc2fd85ed1cc2116a247c1d30172149220cc419078e123a159c3550566168c2e04dbf898a038c6df4e9d80ea35ba184c3531a4e0c226a8ccdf01c2354274dc36b06ea10aa74cc2ef06a938f61ed8cc1899a33046ae47639c7a2bfa33fce75128d00763b38763003919f633f867d0039035606a8d2d827634b273dc08d1cf538f65ee825f185503be5ec825f184d025e04b8e3d01dd35f612f8b6080d300ac0ac8d7d00d1300660e8c0104ba2bda74bcd7f0a8214b465d4e95827604fc3fb4e9387720f42748c14f00aa136272ac14d1ca934361c58d9d1a1a322a639cd5d18e6336a747c04b01a10b0e22282c29c6338c40694e8d89aa0c741ad4e8b863a02c2744c22f1d09349669286129d0f04941b04e85872e080a703ce5d088a381a741c0671b7d0a0e1408283096e04ac1654e8188fa0c62682c0f51a09120e29b8e4e8903120424183809cff00d41034e7d857a0c2c6f783790525288e26a835a84fb1114235404384fa010a4c3c5371975091619e833b06460ca44c3421194460842072c341067a0392121c341067a0edc121421186820cfc10840e580ae091202dc54100b605b407284d89cf70ff40bf4e79876e092273bc58b0a6e3672694c3d909f9148e7078d29057502160428083010e148a73ac41b09f5101e205840709791fbe09881330fdd0ffe20083ff097939ce09f8ae589962b940f04e7188e2123a656c079195939be252845a9cdb078408d85710a2a3522735c3db09d139a61ec83ea9a3b04fc68e80809ccf02ec21a84cb03c215c428a85ab0bf61a1c6ad82a508ad384605d82df1c21399617a82170471352609c8d489cc7331c66d4d5d899a3572730c4a507d90b2622282c89cbf135c17d835a874f0e9c25e4d4f827e332a684c13f03c10c5e09f84cf062e0782447c4c7111d30c61458c308a1f00bc0ac850f0149116609f845893130ca41ae4565806a08122a6c4c71311078e265814303c60bb4684410f899e0f6c08781730226045c6a7410f8a9a320c2b2856d0372043c66d4e5d89ae0d8a6f5c14b007637aa27ec4cd09f92fe661c822717f1200e09c88028a870f7c2a1432588fa0c92295c1510a55396e06b8cc703b539666098be9044e2a82661c4cd19860faa72bcc0d05fd391e0518e089997336c6658e469b2f017c6cb4e5580821882303c60702a9394e14580a3165d261601d8cfe90f3261416a88789ca300f401d8b74881f0fd42104099881e0262535c02f14d5393e1c881589c9b00f401d8b7299a3133c6688cde9c9703846df4e498276336a22cc4cb08b207824c4ce0f075e3302447c3af07d921f643e898910f20b9c4474517872a145a723c4cf07d5256626689589333028c4cc40f9826203e2722c39d1a1d382e6658cda9b6b132c21b8db4846707c40f782328ad311c469c40f19a8e15a40784db9874a382a667c141199d34fe20d82e31a7d302e582825d1815333e0338cce88b336e422c4e4380820592275c4eb01e10d7e090835e95cb36e45724803827604c4401409981320a62720c31d093538fe08f8360991305141b14b0191e20f2447f498985d62622575caeb044e2c02633c3c9193d2fee49289170bde249a5f0c02518ce05521f2c36b06da0f921c7c38f19112ae61d78ab917f6) (ReplayFast.packedGroup 6 0x1ba2118c1f103ea10d421b82308e6330342df8ddb0e59044e08981d10d9219ec71646df9d42074436481270f5a1ec43d4833b0c0a11ec1bd834d086e171c2ea83db0dc11b7659c82a116451b6e1508b388da707d459746c98d920d3c3d046c983de07cc1354349827a0d2234dc0730d351aae09881390c810bb60f881f5086a0bb2282c1f303ea17446b884710a091a160a08c788cf707c40fa8435086e3a8a325c33f067a1ee21bdc1f103ea1cc460687a686ef07c40fa864a844307c40fa80bb01720882176c43704410b160f881f50da63034371429b83e207d421a84370d4908c63dc8c0d0e69049e1668231024d04ae1ec8cca824f049c166837d06e20dec1bb86ab02561a143dd829b1ac61b2214dc12b0d760dec1bb837106fa1a14093801b03de00340fa80a901460a6c592423183e207d416281211c4a12ac0f7836304620bb41668e1b0ed619ea364c2eb0f7d1aae1a5837d06e20dec1bb874505ca1a12349c3d5050119c62628d1c8cc7075437345058f8634143a94319899e0fb2143c3db0dcd08ce03986de824f049c095c73d05aa0b4433d4127859a08cc70d86ab024e04ac36e86c8825704ac17582e30d1d04ae3ea82e50d25049e0f882cd1c4a12dc0f981f5058a04ac09384b1063219c40e9842f1c3603dc33186db05da1d9c75082870faa1f2c3f187db0a0a0cec23885d50b8e3382143c13103e207cc14381d305e21f0c3d687d30fb20cf407183d908e237fc03c86e68ed71e2c178878e8ecf07bc0f882310cf5198e00d8011002e00343b383270cc619f23b3c2cd1c361d9a355c23304ae1aac16681f103ea0b1409381f31c4a12c418c8e1b0ed51aae16686ab0465198e16681f103ea0b1409381f31c4a12c418c8663066d1dae19787678cc61a3c171869285db0b3470d82ed05de0bcc3ea42ed859a386c34782ed0d2508ce166837d06e20dec1bb868505d208cc3c4475f8d860cb43cd4745859e0b54347473d859a08ca364c6c906521e82394cd8d1a111bbe03385088dbb0bac00d8011002e003433483290cf91b6e16686ab9c4a12ac0f881f5022304441624671859a07c40fa8e1b181a19c4175873c8cc707c416681f5058a04ac0f98e25096e0a1c09384b10632386c00d800d05d60b943e587b30faa348c19380a90d921e8433180a300ce08f45614651826a038c07d462588e2131424845bd829600ac02b8c648a8f052c1c883b71b410b060f781f1058208cc0f885bd0a8e066c5518b5b17d60e5401381590a5a14e428b803d04b617f407e878d0dba133c1ed84e90a96154c12f850b12c1172628b8b5a8a8f08cc39485470b7a06b43c780fd0cf610dc09d84cb017207842b885150bf61a1c15684568b7b07bc54781f11796151c11981ad16a61e3c07e867b17be009409d815b0a5a136c7338d768a8f08cc382451b87b61b7a282c3db0ddd0cc62e4805084b70e8c72142218e8230343e042018642080207ec65104421e14198877701fa096c193832b0ebd03f6198877715f208843c28ea70ee61b6c328807306561aac09980e300fe141428d80fc86631df432886db04b6142432882210f0a07d41988773068a0c843af43318ca21df40a086db07b6330c2a38c8f0442372c1c28c4d0b7e320c274839d19220ee42d987850c4a07941988257065a318435584750b790cc618286db0efa19441a582210f0a1d9c198842d03861d123afc76700ce1aaa2a3c65102821df426686db07b601cc11087850c4a006c008801703ca00346618c8f1b96379c2df85c5070a0e6c64185990b66030c6488ced010201541de825d0042318400e83d1065a0c842ee86ab0ee60a442a3472783e607d4740467980e614860a0807e84430884355867904b61484191876707921df2290c7730a421ddc261865102820d4c2e280c30b7e158c64186db00e619e4393838d0676088455781d503ca1df41ed83c90786142464880810ba213a4010803b074231c41e047278a421ddc2618aaf0ca2050464983528cf31df429087770db60f6c75286508a43088435581ef03e61484134c32904d114863b3834f83de07cc63e422199562cac1108781097e2abc754875f0db6075470c85210eee1dac30c80e1069e1494393876f017619e23b5c33d06821dcc091876a96572cac655c1310cf12cae55781f503e61d14682877301c608843c084bf1c321b6c0ea875f067a18641a785250e4e38a43b7472783e207d46068727017219e2557c1f303ea11cc55745218ebe08843c084bf1c321b6c0ea81f303ea0cec09b852106aa16fc2e385d51ae22aba3afc6db03e207cc1ea83df05021daa290c2f10cf10d3e36d80730ca108862908777026e130c0f981f5044234143a280e1069e1dbc16783550b82146c71f434f83ea07cc682874501c21114712867905f2028c655875e844314843bb813701ee122400d81ef001a07c40fa87730666349c3b78c0d088a1c9c7128679015202e416682f901462cac592875f04420d3a693c13709860b3c6628d2706a914867548d9f0ede34f43b985210ca134f626b831b1a79148607181330a423312754c7670efa1b6c68d86509d4f0c74100425b83de07cc137825b0ecd3a960a08cc29d471cdc60687ba8caf3034396464b8c96303432b463d9bfa18f2750cea10faa13343ed4ea1898e13243e946a58d4a303435d420183e6)))) (q (q (ReplayFast.packedGroup 6 0x30343968309984a2f7460b8329054602a436d42ed83e22fca0f9c6c9083612fc089826b0682036c0f981f50ea6198c33d8d050f8611c424886090a0a0f7c3734113822603f2165c34f01b607cc0fa87491a0a1e6214dc28b05720454654426b853607bc0f9826b06fa0dc4212834f01b61b240f981f50e921e94682841b065e3092162c1ef03e22a2a14dc6c903e207cc0fa826905060b1414d4269869e036c364801b001a07cc0fa826908361d6c3d287c10d2e341413387cf0152394c366426986fa0dc4212834f003607bc00681f517ba305c15186dd184a02a4134832918810b1606d81bf0e9909a61a780db03e607d4134429b83e207cc0fa82b505060dec3db86b91c6a1a0a134c3231a0a1d2212cc4371acd08860f98c06840310dc22b4113824e328206dc6c901b60804089837d06e2109420d81ef17ba07cc60382591855044e364820108e607440f881f50442044c66682690f320cf414d8c0d0f2e17bc2b582cb0f3d0a6e13482010442044c3648127199a1e643968437067a12fc23981d1196617e42e8851b0f3d0a1e09c8daa84d3088413381138d92080425f8113024e0a6c07e8669027636cc65942218442044c364820104d21b0a110c221058a0714386422184421b2410082690f35088619186c904020884134c0fd08e6050c69f422184021b2423981d10f860cf43e9867b097e049c14385d30bf632ca100c11301b61b240f881f50d9a088460687c104021e9413387d90c0a350c3e7426783de07cc134420181b607c40fa8221181a1f0419f81130d9a080436482ed03a207cc18487cf0bde15ac3ef84c704ce175434987b68613036c08986cd03e207d41108c0d0f820cfc10086c905da07440938ccd06121f643db84c90621099e0e884c704cd088606d81130d9a080436482ed03a2049c1108ccd0fb20cec26483090f6e0c461a685bf0ba20f7c379430981b6044c36681f303ea372425981f10501088606d874102261b3436483110fb21f3c1a2833d04020bb40e886f306121744289833d04020bb40e881270baa16bc14787c105820bd434b879304423524333431181b61f3c19e81130d9a080436482ed03a213241ea83110b7d0f562648127069908060f981f508da11ec6e487ce822703f436480db022608043ec8137024e13246ea43118ba21bcc184c3db0fbd080636480db0402044c1888309068b131c3ef431183e607d4236847b0f9e0c6c18843098d92074406d820102260bb40f881f303ea0d143db81230de61f7c141864b0f9e0f6c18487c0868b036c08987df01b6044c33383410d92036c08982ed03a20f64070813300ea187c110869682271b2425f84730225080606d820108e60d3c3d2420181b61b241a787a5097e044e20d84910c2615dc62180fc81b7044c39380db03ea0d1475381d10d92049c10086c30c8213240a083550b961a6c1ea833b03e207d429f848f0d490f5610081f502260d14334437789ba0142100c11304023a9c09383770e6a1e6a1bbc1131d4e3a84089872701b63a9c0e3871b199e191a184ce270bdd0a360f781f1157108c62658e468227044c0f2828d0f3e0a3408988d10d8e0a3411886c901fa132c07680fd1d06197a146c6c9098e044c0f288d1046211ec19e81d103e207cc0fa828d0d6a0a6c18485d51c5a15ac35c85ef05061aea184c1f103e60f541ec82810d710a3614680fc8597131c0f881f50a36175421a84370cae1e5a146c6c9098e044c0f2823101da07bc0f98c7d026a006c0088017001a194c39480a30cf9099e1ec8e2c8463044c36487c7098e234435f81e50f32038407e8e830cb107960f781f3064e099a089c6c903e207cc0fa8ea102261f4c3e386050f7a079437483df05061ec20f2c1f103ea18143de8c0d0e7610dc23d833b03a217442df85f70282197a089c11304ae3a8424481d10d92049c0f2828d0c5e1f0c118833b0dca19641ed81411aba38f42df895907520eb42e8847708f23182146cea103a21b240f881f5067a11ec146867b050e17542b582cb0e6e30343dd828b06110b2e19e8ea1050e1b2433d85d10a26049c165868f017238ca184cd390597095c3af82c583de07cc133428f851602fa146cea1051a11ec19e81d10d9218141bb8437051e17442df863c851f0f6c321428d81da11ec0e881411b361b240938d5d0b7e16cc0a0833d04ae12241848307051e0a3431682c5086e17441ed86e2858b049c6ae85c50bda16fc0f2842d0ba20fac6e58433076e0eb4630428d824e35742e585bf028207c40fa828d085a174421782cb0166149403982c4885b0f6c162428d824e35742df84370ba20f641ed81f103e607d414186e082273a840e886c903e207d4089879b0f3e146c3cc86530c0a0cec23d8c8f0e621e5a089c6c903e207cc0fa81130dbe0a343e987c70c0a0a0c3de428d82261b7c75081d10d920a3419e847b085a19ec37382870cb6129c30a8073018617b42da83eb19ea097403f81390d1d10b623d833d1d420744364812703e207cc1a685c7085a1a4c2ea442d886a10dc162842d06ed0a360e886c9024e07bc0f881f303ea1f0c37282310cb20cec1a680731c7a0f6c0a085090b7e17146618c830ba2030c12e825f02e611dc0408bc7051a2f3a089cea1024e07bc2cd83d902261f0c32c81411a8a31dc6614735994203f22cdc7c70b36) (ReplayFast.packedGroup 6 0x335a07eccc9001b044c1f883db03aa052407e81a100e60c4400687ab0c661dd43eb8341099e353c6b7813f1a120c5c1e483c30aea15b4285859f190613b466a8de3192205d427980210076015c2a4806f06fe0472006c3110226068403983f101fa0f6c0ea800d0d6e1aa41348341099e353c6b7813f1a120c5c35885750ada142c2cf8c8309da33546f18c9102ea16dc27980210a920c6c1e0811d01da1af2006c31107e206840e2800d04cf044c1ed87230df61c241e48d4e801b0c440e28267028a0064007800b0652162467884d7015a0d7408682f50e4603cc00687111cea30c43894589838a06841f887010df6044c2678d09062e15d4340850b009613b21bfc05b09f10c4607e837f0622072435b437f83921b02188c113034201cc1f880fd07b6072435484cf1a9e35bc68485750b3e335411d825d0d620c9c13641a181fa18fc0e2864481fb044c1f883db06fe0c4432a864d09ee199426080e1022601e41a0815301fa193c0f085750ada36446418d71016605d421781a1034e192227bc1c70c890c46089807307e20f6c1888489038e13dc66884cf1a9e35bc684838500ce15d42b6850b190613b4648817500763a4c1ce85dd0bbe14e426f81650336158418b870e8ac335e41da44f78622071c37d431187e20dfc07b81cb06221d0c3c1876906e2130423981330cea0d04089807307b606a4392842d035a1dfa188c0f703960fc4089826900e60f6c0a48cd1099e353c6b78d09070a018403285750ada142c641856309da32440ba803b07720e740d681a909ee0c44315874b0e5e35840bb81790c410c46089807307b6133c684856d190605d42ba850b09da00ec648859f1ade01940308d4f026605241a0831719aa378c0f5831101c203746988d7e8623044c0398d090ada320c0ba857503aa04742a48673062219ba2a4c0b901760e9227bc133022601cc0a487590f6a18d463087e10e7e1a54070834108ee10b21bfc0f709ee15240e0837e8a93070433244f789ee06f432244f7891203dc1bfc1bd06fe1c3a225c7690e8607040de837e86230c446b842db9a26150c6888cad044a36242ca858f09ee16146d482db18d50b6608981d502a603140d5876d0efe0b6421a8c4f08950fc62a487af07e21f74362811307be0d0438e85610f8a03d43aa847301c21de432e86c50266044c1ef834103aa054c26282ed0aea15b46c885d1016610bc18881a70e71158632e86c50226075407184710ef21314176856d0ba20c440d4873887e3071c38e439f810e37b21bfc11307be0d0434f81330e4607540e586fb036203d42628c430e2615d42b6856f08e2207c2b5859f190617442fa8491071a33a42a18d11073e0fc41bf4549838a1c722a2c06718f514fe08d80d68a77038c6548101188514ae0a08c8689e7020403f803d0042015c02884f300dd146e09c804b0c36223a1d3c0351ae90e962c4825a8047008c6dd4097874a0e9a006c00d012d12060068480825300340944505801a31b2060c00d01810e06006838089bb006400580ac896705dc26c44ad810e0fdc29544858276396a18cc3db063111b609e8e988287050c6394463833232da22fc1431d2910ce17b8e06885b074c6ff4425827a388a1eac13119c50e862628e2086ff053c2a4437d85e232821bdc3610242069a1b9c3db19950dc63a180e10d510d56664864e869f32442a983458b8e323a198c57503b50cae236847108e6380a188c56d190615d40ea8073027e13a4184c1a102390bb62628d09188618fa162c14506520bb20dcc1b7058a06e2176c4d706c10b2e0128dea858b05a41d041b5836a06740cf861e858310bc0d3428f80ea3472146c13f19b509d6062830084d309a435b86cb0d520f24095c13f025509a6033813304d20f6403a8e9d0a8a1e0a134c7b50e421da2089c1130d9e1bc41348699037a1b5433586d703bf04d40ef85750a3e03846714269838a1b3a133c37f06e610aa089c1c70d9d03d607a81128467132c68e4221827a0b941aa420d841a16642d38279094a37da0fac45f08c612f20f9c4b7095a11aa0f8c4c50a7607720f7cc1707fa2f020ddc3a31ca9044e0a98485037503f609a81330c9d004659f81da801b044c07e84cf0022003438286470da201cc33681e580963472006c1ad0019049e09d8e630d0d044e162878d024e0b0400682fb02261f4a088c441051d036e0e780e31b8102a609e80b90ac1006e19e80da801b00440064017804e0cc2008c1ef03e208d2006c00d024e0c0c160400d83e60d3c00d8011002e003405481e50cf902a60f881f5044207cc26a80a905ea0442054c1f103ea088460681f3069e049c054832706560b2c39686530d561ad419e81d3017208cc06dc0a31c6102a60f9834f015207943c340a9801a07cc364801b01b6070c054826701460a3432f804b14dd036e06d86c9051a1d5a133c01b001a02a4356422183e607944688221069e1ad400d8011002e003433e80a901461b4a110c34f16760b2a0f9c1f304421b341be8371084a006c0f7800d0d2e02a405186dd0da5088608981f30fb20d3c13387a483e71b2420d81f3044211c4134426b85ea307a134c2cb06fa0dc4212801b03de00340fa830884430df41b884250d92106c0f98a47044209ac1768275097e0d041a7801b03de00340f881f5092218242e8843704d2)) (q (ReplayFast.packedGroup 6 0x1324212423185d608c220cc4c7083102ce1ce80b28813260420d8982880f321460e42e187ee182a07ec2e101f90ffe6058c3a87e306b40e542c790b232d448940c181820b1a1a2c345043102f609880bc83bb132c0ee43cb879605621e8c39d07ee0e8e0f585468703089c53b437f817212121bac229147506ee0f481ba86e30fdc5b14351898e116a1a3c26718a50cae24a832a868b111c224838086872bac530413d827a1fb2195c49704310c461758cb286131184232821885fb08b41118a5c85db0ad417f42d9872e2ed2160c7e901462002125c02b18b200ac5a741858496061214dc2190936075c0e5427d870e3112056c013015902f61758d02812f02f404b41f5817a07d2134c0bd1695099e05e8406849b02f41ff424b817a1022047c0bd011d086605e84bc825f02f409741a1897e387a0cfc0a31939060626b82f704f905de1d185cc817b27d44d88025017a28fc4e08c9b05fa08742268d0e817b02f451941538a5e137c6ca40bd817a26c207dc3fd030102f605e8343068e0f8205ec44d01f628fc4e080bd02930094687411390f203f616782e510ed03ee1168a3e81eb0fd42be40ed86ea10a206dc25f0a2d02fe0128db0817b09344df40b3805e343a01fc5c50186148200ec205040600141b5821880330ca46b140158c2215ac30785ab0535003e22080be801b003c00684f70cc90036007800d003207140de81c7002a1d6436587dd01c204fc089807303aa054c1ed84cf19be0c442ba856d0f46320c2b184e9192200743e6833d18e211ec08e81b50ba202cc160873e803b048c26887d68033003c0898073001a1c8c0e481c10df61a7c37b813f0e3a0f6c2678cdf062215d42b685770e12320c2748019068a1c4a00cc47b003100560e38782801f044c00786230c8a1974260864f038a06f431f82ed0c9a04d42b885750ada15bc23980e10aba147c2b185f51aa206dc0b381691ada0f241e38c991c9603ec0148da3035a06a427c86610c7219240b08d56801f003c12b800d04e600540e281bd003a1de43628755027e13140f080e108e615d42b785c70a3e17d401f87c502461f441a88d990556124201fc4c503c215bc2fa85750ad611cc6df8ce9123a18341e68c4b01f90076006800f002a06f40e2825704e6044c00e86a70e86337c68385750ada1d442b58c83024632443a785d919d10076260811307b600340078015037a071412b807304e607540a98473003a02f409f8cdb0aea15b42bb8c8309d200fc35e833d01da04742e88309016610bc0d386a2807f044c039813f07b6336c2b68c8309d200fc31885631ac20384648816902ce15bc2fa85750a3e11cc2608d930e523264306806502c214b40d681a902aa1a243e4873313e610b201fc0e119b615bc2fa856d0ac615d42b584730982044c1ed81d5067a036c67485d10c1a00fc0f581b8817b1304089807303aa054c0a486270d520dc43b88133067a03d428f856b023a33746578ce91952020c030806501fa16542ac85370006055401f80bd1cf62d1207ecd97048e13aa07ac4730982044c1ed81d50aa6159c2ea84e91ac2067c0d48724803b130408983db001a003c00a81c50246068400e85530ace15d464884e919b60b643ba401d801a003c09185c7003a323c3ba401d801a003c00a81c50246068466d8269038a003409186c10a3e32c4051868c802b095c089807304e61c7437d83db098204fc66d85750ada15dc2b58c83192213a400a81bf0dee11cc00c87130646092c1364019822607540a9833d01da174408e8309085e02cc0d386f4802b12240e5869f036203d42ec8ce90e25003e089807302a6006400780150016099c38486290f3a07140de83db09821ac400e87470266337c23980e11aa2059c2ba856d0aee142c641856309d2358407e833f13e61e5427682cb018a05dc39540fd88e6044c0ea81531ae2047418480fc84cf12241bf826706550dfe089871d038a1b143bc8067098a33f2195c11307b6346c1e48d4f0d51099e0e2826685b30cec089807303aa07140de86a906561d0c1b882d91ac206d43924309861218621aac47d1c090d3e26083c91ae50d16125832104d90c46267811300ce33f2183c4f91b010b6e6ce852d0a5e14e426f8dc303361582120c0c5035d06860a081330d8103f62178e390e5500361f8800d034208fc66480fc847f050426685990b7e0d4a07ec3f101fa06843b4800d0282044c1ed8cd51bc60b6c68a8cc302260d3c11f824103d601cc0a48c8f0a5614246eb85bf004200f41c2839b0b660f4463085dd08ea016c148830685b706841f880fd0ed233540068113099a0f6c1a285530be232446b983ed070a0b6c12e850885b736242c68c5081fb00341aa800d07e203f40a084cd02260c44673807307b60fac2f8850b010200842f48c830b3e2f444ac8c5b05b61da2188c769022601cc188852b07b6351c2df8c8302ea00ec2b18141099a171c07b83c7067607546f381e90656175422580e103710c463b4811300e60f6c0a08c5b0622154c0ba8c9107860f1c266833b0a921684286808100fe00ec313837e8a93044c03983db0282316c188855302ea32441e183c7099a0cec66a8de303d601042a4837f0a11152608980730a550dfe2b3811303aa052401083c11b0211cc27c85d500b606e2188c1410b8e2572134c141099a) (q (ReplayFast.packedGroup 6 0x554517849710f9065e0aa8302830b000c18789b282ab27244d689ff043a000c5208a3b13e20e141ce84eb14060b6c0aa822f145e114c0668a49032e277a0aac9ad148227c465d852d09b627fc10e8a3b09d611340aa823914320bb46bb415583b212bc09283631c020d8471b81c5157a04d44f889c9135a0554296821d13fe00ec5f089ff007614e4001822f1342087403d8a3b1432277c5008e451b8607a40c24135826a200c2f7435784ca0de204ec43706ad000e04e89c9000628444d489a71372036c1568375137632544da409d800638dc4da4017871234ba001c9c9142227b451d89ff04560e7401d802703ce05340ec864713f627a412f838f00aa378427280170a0216042268003013a06bc0c989d68c8f08ac06d8a408c0b021c0524345857a285a029cda300da014c0b940c1868a03022a7c03b0bb6114c2a745db845a008a2a7c5db04f9004e15e80128a9307ac02f8d3a870f09741e64013852a004c73e4365870e0fa4228854906c912ae15e8300800701840238002807f133401f417783d205da0d2c1a50a9d05d61ed817488fb2fbc23e8257095632e459a8e891842306c62380091d3e0a7c60944ab88fa095c61484ab166a2fbc6108cbd0aca094c1178c13053a306a255c47d04ae0a941558bef1842306c609822f04a6080a1bcc2530b06001c004837888fb191c57d444383da12aa1a5c4d508f904f6302834b027906d60d981b48547097c15141578726055a109c443042511f623e8e408c6718cc6aa4135826204cc09a87ec87032d7c1c08b548c97192c26784c51325192e4bf84c113050a1e6c7859482cb095c102404f804a056c29784df07160e741158daf009e0bac501404f873a00ec012815b0a5a14e40b2852f09be14d427a838b045636bc0278dd91406131c143461b94be186c57d464997ea2ab41138c2c8c8f097460144b797522f946f98b26895705446d641f5895612c425b81f48c8b12bc743447788ee24bc0e4889e88ef071c0e288b882fb11dc0be8d34814f2ca41528bf281230244053440d8056368a127c4cf039e10dc206828c84930b8c0a1406f997614d427f852d0b1a00ac1db8057049233940378305049d0e3e12f838e8c0f0e7416d4277991636546e28d7704ee36a205fc607017d054e1c58d9d044e054a313c38b044e00f4313421988e62eda0fac21903ea34ac28246439cee3712320c5a30722309a31fc929122e0dec4938d9b12490f2e1c883ca8a57080c102836b0a5518f60d683008c7300ac6c58c5e831f119c0c7462d87b218b207ac1ed01e918d6245828c847b08f466a46338b8a046c669463182760b7c572462f80e60f6c28d45b589820f2473445a98272012c17984cb1cda3472281c0750c2e083428142c98592048472e4119886a11c41458d5b0b5216ac2da85d3023232a2316c07502723924315cccb0aea142c2cf8dfb00fd05b61dc816c8a0300b42808cf28c53382c18c4191863e357a057c191015d189e0128d688c47074c0e7896286ff012c1bf42238c46088c1168a9a8c472ff41128aba8c4312946e9461b844e2ba230cc4451bb918561ce81648c2729641288a888c2324ec49c83c91261025e04b821a8c1f0e443044351994a0d42305c3971cfd03b61b580ec8c13168c5b2838d16cd168e1c58387070a2da2245c3af0b4504be0ac8e4f025d117e1f3848a827b117c09e460588be181409c88248c0b117c09e88708253085c094413d828204f20c2c0851d21060e0c1818482072044650881a814f040c05345f780ce20c22f7cb3f10690dee2f7892885b70e2c16d424186f60902250c063008e37b20dcc4a1037106d60e881b486e702240438bb885ff0dcc46482ff12510d1625583448bdf050440845e385f62eaa2efc30f15410aee16f8435017628e415d45dd96222d641528b628bb3309460882a5166516f65fc8ab68b372a845ac8be91a1a304a2acc55909f50f3e21b80b9079d060e0eb818282af0fdc6c281568b1f2c8c59a822b14d9115e02a81e9010e0b2a1a6cb891b862ada01fc03f06990d5e2648456861b0d5c1864589804e00c453442ff850224aa120c1ab04820bfa2bbc3db0ba90dce650895706e6233a13ac275035d159e4a8836d10d502b600380ac8ac30ebc59a455985a60bac43045539252233c432842f12ad13de1ed88c8881711f4205446584ae13da221cc5504b50d1625884b709720d121baca1106ea28ba1d9cd9507660e7453c42a395ea0a8c562433988861192082c105067111b6025814118f211b22a4cd6b0bc5151e2fc845484cf099c149452b800a086a232c44504350a061ed8958825304a4140424d9102019c41d410988ca093408444859aca1212290c38b073a285227bcbd70a2e2d72275c02b1c89134617c8d40890f0aac60b437186e22d32097c393187904262438308820b0424082812e897b120418a4497897212bc2354495926e328448f43799bde0de47304485877e072a23dcb511afa2b3a230c42b1c5e093214ac30b0529116e6078c1f054a2cc2225c4a312390c3618682188377021c02a83b9037511260438366833f04c40cf4447897e327a217c13b06e50db609d842e8403132c1004253861609941b6825300260dbc14c444182661ca200dc13100350d9e0f585bc85230d9c148405b829e016a217c2d31ccd02160e98084884b) (ReplayFast.packedGroup 6 0xb645108a43064a0cb4468825d131d082650989af147a28dc04a8cb904ae00d41cb82091486288412185950a6e36744f94095812a272a103c4830b15025651b8a4b148609d45168207146227cc1348a1304be0ab44f080950482288414a82bd1436087c28b426984ea28b41ab82411441081e1348275145a0d5c1038a2084eb0a845098207144228dc13a829d14610a1665d89f284eb099413a42078682081c4f94275947a051c4d789f3043a08bc108cd9d0422286a10fc21f147909a61538a1284830d04103c247130e1652068c04b030a141c06841a5834a13a20fac1f516dd07f65fb8292839b2a2c0a38e5881af012c09c85c30b8a145406180d702360612000c1c7039a000423385ac834f0e44631815880030c9c0e684d5034e0d6c0068429080a000412081ae839b071c19384d5039a0d6c17a81fd0816126a0fec8d101560c9c2ec41cd834e081c00488d1064e13540fe83551bbe07320fec0ab0bb104be0ad812e836f03840db41a7864e0e5c0e384d5034e09a46ef8355064e13540d7818104a617620d3c327072e071c26a849b04d211fc65181fd03560a140d3827506bd0a160c385d884d323440e380aa83eb2b4412f8b80800300040fa40978002025a133c00106190416000810484a700041334109800204220f1c001068d0766000832a83af000418441cd800209a2047c001011d044e08982e905a2222209bc1371a8e320466e4189872217920c2c13910d105a609f83d900ea18ac146413182622bca0b2c54d075e18820aac0f7015604b433f8427167104b6051885c824b3a44183410780021182081c2a705522ce2044c1391cc63522037c1d50aed014e1158c26809b345c11a4001800227c2001c057076e34ea000c04d0002000c0aa860b1d0a26dc64b89a504ae0e2c0ac853509fe26ac0eb8d8101ee26d424c819503950136000800302aa28ec6ce853509ea27fc01d860b146a277c2ed8c95145d007e012822d1c8900065248a3b135a27c4037801f004a02240818227000201344ff839d02b214b4299852f0bce137c1d880530006277c50c8a2b074e0af4083405393fe05340f683f5081e17341e18a40809b089c044802513fe00ec1ce806f1b3a14b429a852f0a72163427a84ff09be370c0b182a50762049402683db029239240968052829320a40d6881080a70b342b8856d0b56320c6808053138a273415e8107102d04b60aa8165000504961ed800300960494146813f062e332c2ba850b12c2091c51a8a2b143e094c104412590ea06b442c40018206089c4f889ff007601bc00f83af08a200046ce8cff0a5a14e40b18155000612ec096887303c6342444685750b3e150c4438205024a0a12000c45102060ebc4f88089059a00944ff806f003e012c0ac852d0a72370c05c8001104e01ae6968686800327fc01281590a5a14e40b18dc30aaa114401d839d019606141fb80871be605a4000806b02de05c40a4406b82b214d427f89c302aa000c051820504ae01aa0b4c9ff029a173426c83dd02d211e40748077133a10b20c2c0cb13fe00940ac852d0a72370c0b1844f08a200ec1ce84f10abe156c2ae85510ada07843bd8185082a27fc0a685cd07ba05cc03b809f09b106164ff814d03ae05c40c285cd02d225b20c2c1cd07e60fd42e989a31b06267a081c9f101120b3401289ff00760e740378155029a075c0ec81590bfa3914501852d0a5e113422881390a72137c0d78dc302c63764081818509e2157c2ad85510ada324472489690eba071c0b48df112e906164ff853902c60f6c0398dc30aaa00ec0aa814d010e37cc0e281491a9a270c3ae88b502cf018426c414993fe26840da4103817204e40aa89ff029a075c09380d312d21d742898c830ab632446f48167096502264ff839d145e08b4229814880df0e2c529401f800600d400f89ff029a01bc08180891b0604940c289bd1352275c4fd89ef13fa27e430489f713d607ac02b83b707ee34ea0c2c1251b06007c4ff8185053606244dd89d514522f0401d81eb00ae0e7a14dc9ff13a629444dc8a0d144e168c0cbc03b0891049600184af024a09941b041898726360c001800913fe065c0c489d1136e282c527803b010e09941b38a24832f360c1f783f705320c6c504418993fe0e74001801f074619141328a1e830b000c01a801f13fe279459c89e713b60e741fb83a313ba099451a4089800600d400f89ff011227944f189d71672279c1ce815b03da0fd4296857d13b102260018103031209944f889c9145602240f68185032e0a94514419793fe015c16541898c8a01ba083c1550c79040e0378103020e075c0ec800900060554101836f03120e0c0a38035095e04940d6830106c228ac1bc82bd135a272452089df032e007c4d68a3b13fe05345038a01143e021c1fb83b90a91065e4ff8a05143a27f422b8bc0820f12bc0928362820701bc0eb84af0206041c1a581ca8207000c0aa820306de051c0048299145501be0378009032e0bb4166800302aa080c0a3836f135a125451d8a2b044e314c15e8a1880df000c25d84af032e040c07b84b5097201bc132829a80df095c13689c913e229040378a1e832f0bb40aa846883070ef42a4410385da065c0d682ed059a076425d84af0012060c001803502aa26b44f8849513be281c51d838b010e040c025850e85db))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c0c983a7053a2de2015c193074e00d4015829d16b100ae015803508a6007c1d3829d154100d6015805916c60404555402b984e01646148b5f072600d404d8b9b15f60ee40158cbb0a5a14d4298854109fe17846bf816b02e2308408580af177e0fdc037847d18ba10340d38d81189204cc28e8cae80b332e40cc83a7072e00d416680910156118c11a8d5309ba02b41ae80b10182023c1f081c9085610040eb826d04fe0952026c06902ea013460d8b7b16b6307c305821d073a064c16d8aa2809b01640c983a7009a2aac5c18c2b02a22e72026c193006a182c6bd8467012a01320a8c3b902a230a460b8b6303de183c1ce8d9d03da35620bac069032638dc5ae8c23074e30445be83f503da308457c839d197614b42be8b9880d301a45c7416183ba15c42fd820080d32f6c5468ae316a200940348391160d01a6571806917ba06545ec8b5116de2f5c64a8bd5151a04061ce822d05b501a60348b231c6e2f5a034cb5107220ee4015805500d233ac2bc8bd70a5a026c20881b1042204040ba8ba702c207a40f5841b02062f245e68ce504ae004a080cb510af214cc2f3802b07220404672842118fa0fdc2948ba6820303dc5a885790a5a06c424481cb065e05840f58677179a0404185868a82c305845b7432f83162e9a108c0a300d105d60c5818680d32d441dc8055191a15e45eb852f09be14d427f852d09b600ac1c88069054a36045e9825718ee31f410883cb00e611dc267813f0c5234242ba856d0a16167c64180811a2605d40a78dc517aa004c5e4421196a206c4646857917ae01541c88069005614d428882a517a613fc6c0825718fa0c2c039852d0aaa026c2088a0f091212341988187174e021c0d98a450c0a02e409c81031cea087c108832f0ada16ec17b81e117f50cc60e28336865714f46a5423f847e3352191cc2918260a9459a40a7814e2fa2081cbc302062f741558b2284eb09d413d411395d22fc412e8be681fb03f4089431590ca028c45540bf804a02fa187c54506610c0e1ec8302861b0f6463f8cec805f00bc587430987b60c0e26383ec80f701ec0674301893a128c1f6414f88a6053a0a8c14b02a22d32081c1031785059e5ad8a7716222d8c5af8167168d005e1ce8016820b122408242fd9cea3092176c2d516610b762c88e7885b3038c14342d187b213346a242cb86360d6a122c0e108e609120f8c47303e10afe0a282f71cb90aa6742834a8203310c0808ce8854f13a4699817285270b14055428f85aa0a4a0bbc2dd051d01be0a6817680c3133c0304033806601ba150c39708b909361f4824c844b08941a14223844616f214dc3c90896332a14ac0ab16650226025867102360222143cc431a420f5213dc27b04fa217414381bd07e10a1e13e814304f605544428883083621bc0f88473037a21b213ec1c510b909ee13d827d038e06ba13ec1a910b909ee0d6885c84cf106c0c14097812e11aa022c0451651091e17b8d62847315ac2b4402d805a296c53a8021159908d6055821b839233e20ecc13f0305063605285cc800707ac00140d785de035c65f4183898a3494312404d847208d40268c47084e100c0008e5682cf08b42a7414f845a09f2001c021070a000a082c4271cea2ce2052c43108de104c25f80e51b8d003e6bb800f0c29006617b8018806300cc2c4402f806200bc6fc40a1902224ac4648e3d1251018626584c5133500a601483d3014a01846f64093805202840b34059812606346a94045844e2cd2021c14f0305007601d8366800f00740038c15045e051a00ec22f057a14aa003c22f028e080c1b58205000a086c15e8b591d1208bc0a3801d04e6080c1b58205000a086c15e8c17057e01140038565157a2bd402c8bff008609ec2ec826703b2041202cc2470b2a14dc1438579167900de01b80591bd904a62d7812884eb219c1e4886a84bf2b14591825f166d00b601680270066295a134c26904ea20da149c0bb1c290a3e05d81390096140a0a1c8b710720a4c0a1836d1181050e45b82931072050c45d85a91009050e1498805051e230c45b883905e2050c462428f916e2cfc14984cb03c215cc2f685750b3e201473288bf00ea0ad435786b3118a0a3c1ec8e6919da373c6f18cd9076e0ea41d6820b1aee015c70985870b0a22cc2c885cf1bea093a147c805118a133c14788be8527231c0d688a2850b0f1c141c3c31a6d09d6051885a84d3028c45040b1862a02c474d8480812f12c42228096844b0bf4576822514c501be0128a6a8017002c037411980160462127c00b049d0936005845e836b002c0da42458016187a121c00b091d021600580848483002c6b8422b8016149a08ec00b0239087e00584e68423002c29242098016129a094c00b0ba9039600585d0812b08bc496400b9396002c521825f13e628f428b822b135d002e4e58a130016039451b400b812a284c1cb861d0015043618f80f3028a0432005c2091396284c10f8a370016039612b8265144203942ca85370485002e04a839713c20d0462382111d0a00240058a31135e033414f8a2d08060d5c50b8129049a1fc210fc1c5043e28c41208a3684870a145214241812a0844122826506460cb411782d906520d0419e833f067626541418996842302544d78e8913e6084451e421f93c2272c04a833d067628dc14f8a2d06ae) (ReplayFast.packedGroup 6 0x3dc23b80d30442105c20f8ea51b9616fc12683c3073234da002c21d089a24ac37c86fd113e001444580ab00222ca459c8b35166e24bc1cd838d082e0a0a06bc0c5125624a4266837b089a104400f80d3111631a417281f70565034e12b892b11920f6c4088073125213341bd821d0dfa03dc00982e50442028401885bf0092011c64180a902e6005c092809f05650316408891f004e216406284d705d2034c44588c900e6034606880b90356244a069c92f123e24ac0a28cf1124203f41e481f9063e03cc6448be2818b2164408891f12520bbc02580d7125502a649588111cd62322045c923022213ec0698859125237f42e280c30b7e320c2e185fb0aba204409c81510092172c495818902ca131c37c86fd084a249410b88c905fe075403983db0cf213a40b980550116244c6e180c5181a14f40c380af037e068c1a4408b848602a407481b50116155a069c92309f6044442c8189043a24ac26388111cca249406988c9035e066c1098b4714f6152c5bf8049040e3712069c8590176204409c892b09f6131c70882bb0b6239d428c892f01a62344445418985e20b7c4948e65124905966608e0f094a0d42088c4fb1256204448f8859075e131c17981110be6180c737888e8223143428c818502363522046c04b011901c64908071102103f6490892b124e24bc27b85ea81f72484408892b124e248c11e85990bd203ec2da892e81f72044493892b1242248c11e85990b7e323c49485a10a1a234407d889e81af00c403988c88023007c269801103820d5430c863e800b204449580d700ce24841058929099a0dec002892300ea0f646f3400581ee001448f821709f603f400f84d303820d5431f40fd925224ac07b8005123e085c49284cd0df21bf44978d470b8a17b407e82cf000a247c10b8925041624a4495837b0a4602ec42c40fd894a10f421c83eb050a0fb206bc9291256204428488c8800b035c4958929102200140b284fa81af232444f8929102224bc6a385c5018601cc04bc18510b10236494808d0e3e2042046c8110992130c27d892f004f071c002c21d003e134c06b8111011a009c10281470c3207cc002800901fa078c04b8648804f009c046c4d3003e0d5410e81c90156044406b861903e603f4129845a804f023413d80d700d2009c077411181ae023410e81c9003e0444000820504f6377400283390bee0892088c1c90156007c08140d7811a072400f8011069604f405582f7059a09ec06b888b106a019c56240d784f604d40ed85710b560c3c41e883f022206ac419408d8912012c046801300ca019c53b8a8103122aa2046c1a7011a07240e380d70b5a22aa06bc1c9038e0234455801f0302035a0d3c01105ee035c09ec327000209c206bc1c7009608740e4801f0696035c0fe85df0409035e055804b00d207e40a180a314d902361778ca1009606b40d5892b115e244a038c1f900e100460e38011059a12540e382cd089a06ac0468a9501ae206c494837f1229035e26680d68023071c17c82cd039206ac0d1801119420b1a008c13d129e2194494811d198e00420d1c3151942222a00fc467003d06860008202833304b40a1401f8932288c23381a1089a06645988b11166a29b400f8b148343108c0e480aa8333108c0e4888b19920c520a4c0490781035e65080d7029103ee09980fa831f089c13b4025804a128201bc025006d034609c80d0831b08740e64175891a0d9208cc4bf023105961bd816480e3019c038416b911604120aec4fb1042205c40887e91cea18c2019c36d129100c63428d5c805f00c4019802e801b003425e415b801a14120accb0111f502b60e880ac82a318cc6fe411d85aa315a085c2e3194104064b9887b020222f449c81c7037a262c0ef896e8203071449c40e9817210ec07283fb0345032e12f82ad0ec5000e0a6800281070f0c0c640398072020c26c409b96c60ab458840278452101a009ca5f00e207dc70b8acf072a004c5018ad0802701c40fb802d159e009c57e801315fe057429685350afe297c57e8071159e0e540a581f7005a079c57d8e1715a23784290839d1b4d004e57d841115fa01c4567839503ee00b4013815914be385c56885b90a2e013c57482eb04ae31d463e809b15ee004c151402780e2297c01381f71c2e2bec5678e4515a101c60158ac500e22bfc02682ab15ed01c6571839700562b140268af7053e2bd457c840309320654215404d80562b3c562807114be2bec026803b15a101c65678aff15f6032c038802b1589032e0158ac50af214b45718393054a2bd40a58af906ae2bc457e81eb076e186c15e8ad1052e0e746858adc80e32bfc1528af515fa2b8c61f815b0a5a0e2c0a58af906ae2bc40f583b715a20e7405984150b9901365718c3f02b614c42f0853509ea14b41c58397031e2b7408580510bfa032c063804d02022bd2026c555138e013422180e900e208aa085c397031e2b7457e838b187e087430d892d0406002412b834515ea0ff457c826515e20f341d583a28203033457b819508ce0a8207dc0671a3d030623981a0808b329c015804514d902de03388a081630b741b440af816a02dc27140ad81c2047204ac29f053a2ce2048c927093e245a047c27b0146050a046c8651942216202cc281152223ca026c08d01f500d668c8616805701a4026802b00b2)) (q (ReplayFast.packedGroup 6 0x11417d81c711a213541b0806b059a09ec4688143002208c470484cf132101160e388d1015613541b0806b1262163c003804480d70c9c0cc405d90fe01744c682eb12ea01744c6893b020224041ed882b051a15b464184e90ae217ec2ae8d4d099e01cc09c87910352259c10080b909e2057c127841d00d606d41dd84ac80bb06b449d405b827607842b885150a7e347202cc2f30915014601d85da8093052c1cd83851b3a054c6d2852c806b256c1e48956803702dc4094011802201244688143003625e401a898104f602ec02885b10a3202f2028c0351302006c4bc827b0022012421a8d5b05120144745828f12f5014608f801b12f209ec01a89810022012426a8435051e25ec18e8360809301240a181c50001005625f8435051e046400a8e710b4e0f9c2a3404981ee260c01a8981124209ec05181bd12d6012467b80c08037006c0d480008093050c3f78caf12d5006e008896511e2006c468827d009225c4732897712fe192c02880b907be208c4c08437034a04e44c1807303a6102422382eb06220f3c04f80a50c0217e42ff850b0b3e03942f6807f1a260c040018e6880a3004402489711cca006c17a88d109ae06440d68181020e086c1f281bf02110126008801b057e208c008801b04fa012c09c88d1130625944c084bf05e610241e7401b92fe050c4b28011009200d400d898112f6131c13d819f08220d2a00dc143104623c40398965006a26040e9827b01720bac00d4049828600d44c18965130238d413d403f8042011c2704035835a0002018c2e91d1d0046478897d04f6208c3b2876112fe0b941ed807303aa05047078031050238f401f85bf0b96011c0248c83192213a41dc80550022002e02d800b060d0046121821f1b8602bc29e400b80e6038406e82a6800b0ee402a802100a20ddc27785410b9a05f40b64001800a000427d400580b2002a000c005102224ac01a820b1bc61684008892900160b34000805d113e04cc03a84d710b20b5449284450356244c2358243003e33e407181cb124e36e46374035806a002c27d805985d6216201ac0111252002c166885905aa0b24492401180160b9442c400b80ba227c01a8929125600144088133152201c412b8059125e0014408892b00ba227c01a8929047e08ec09984cd06a6171c1ec80751bce1be437e83b704da375c190801107360e1449384fb18c223242188475001501c602e889f10222484033801280b3122400288111256017444f8035125208fc11d800110b2222c05581cb020a01641448d05124e0ccc693899905f2249202cc05d111602ac0828001102224ac002889f006a24a409984cd06a601d42e185a507b2379c10582af03ee016449282f9046d0166408892b000a017444f8035125204cc266835300ea170c2d583d91bce083c02c403580ba00d4038892f015605aa038c08b1022017444f800504e6248407d8067063a222c0558ac8806b000417d805d111602ac5984001800224bc48f8811125600141ec8075006a31242f8850b012d00d64958001125e130448f881100ba227c099800500ea01c4116803480e324ac48f83af09f60014408805d00ea216444580d08003247c02e889f000a24ac408802709f60ebc0008d2912510006408891f004e13ec002892b098e0ebc038807500020c9c137823b0619022e02e832711160a52038c91f00ba01c444f405d8116204442c892b000a028449484cd05ca088416885bf0476320c2cc8de3011a0244192892f00ba02a427d405d814224a44088859027224ac00283d905ca0b4411d8091064a24bc182808d123e133411085bf0b32378c10585c10bea172c045892500ea1be437e84d11226090c02e81bf122e11cc120843b087e133463384930c1a0f0c058409190b2028449482e5011a247c00288111256133411085bf0b32378c10585b30116249404e82f905860a240df8090813b0284494800504e603ec42c82e5011a204449584cd044216fc2cc8de31906022c27d809d065a24bc054c259074a02a204ec4fb12520014408892b10b2133411085bf0b32378c10585b30b8617ec172808b124a03142088427038602740488cef1225031617e81c9125d0236002808d10210286045892510b20014139892b1022031407d8329003213ec050891f0c5e2322062c08b124a0c7c123831f10b224ac00283d9102201d427d80a10a36247a050c85909f60bac468892f1cea109c045892505ea30d2045c0a111a224bc0458927037e245c23981d11256130442c82d5017600141ec80d30512031409482b8818b022c49380a1063e21640028811086a13ec0628d6281a724ac468892f09820c7c0798859000a0f644088313077e08ec2548cd503221674104843509f6031617d8177123d0286045892710b20b54408892b000a0f6449484cd05a2088411d85c30b7e0c942d58599125e378c107805905120adc6828241122d0166002892b102224a416b8859017604e413986f90dfa251415c843900b20a14050408b856a0c1404581bf0c7d022e04584fb000a09cc18282c501f5022e1458859125600141ec8945023224a4468892e800b248c04580c5000a399417d85e3124a216444580ab05d90016495881112520dec46483db000a24843778c5b08ed001642c80c5125623241ed81d51252133410e844d0df21bf440880d7000a) (q (ReplayFast.packedGroup 6 0x82030c5750a16018400d804500b60014004872102a901860028009003e0114458894700ce25844694021804e13ec02d84cf008a007c00580050066008200dc575008a007c0028009003622c42a289468037011402d801f027e006c14d8142803715c428a805b008a1c840058005004e007c09f808f003624f4732811d127d016e013801f008a22b4030857500b6147c4a1806701fd0186002800912be1314684804480b7002c002801f115a00244af802700b6254c18d8e5f1c7613ea02dc5750a3e2ebc3284027800a002443588670016001401384fb05f6135c00f80451062310c390857504f6147c2b582cb10c611c40ec80598ca20a9469c402790ce0014004886b089a00140048427003e0114418841b0e4205540ec8c250636218a010c8a71cca229200fc00b043a0114002801f04e639942f184fb0042016420d8861004e39ca02cc0050016178c010800900c213ec213821d008a39d4175845900b62d8c3038b82806704fc0f085710b560b7c05d86311ab60a940934021800a002c00f85e309f639940048566803f001402280090042257c4a684cf1a12007c4a383290b6d0086022813f0042252c02c8021000a217c03584fb0016262417a8032804301ac27d84c501ee002c10e8045027e073c03a807f02563a7468483c90aea15b42b9850b0b3e17b430b8ced1bc60c0c010803d09e6361c1cd84f909b6085421a824d0c6101fe2628045027e01ac27d81e10ade17d40df83a1123501ae00285e30015006e226801a80b30a6c49e401f800a00244af81690089006e022800b043a0a340b48dcf0e0e1c2c031827a8017002c27d801f000a0b1400d8059099e0114035807f00960c5c68485750a1613b4466407f80d6006c02c8045062e217a035c06b003e01642678045000a048c03f883110c6310c07181d9088215d4152823880ff0164022807f018615cc146407f80d6011400d804b030a13b408b8287112101ae00f801b001613ec02c84cf008a0014004886b009601ac45880a305d20352035c2c50009007e002800b09f60164004806b003e234a035c059001613ec035801f808a007c002406b80360164022884105d2022200dc00b09f6011402c80050012006c035893310b60014004893b001613ec26b812319e224d416c88a080d70164267804507b2373442d86ff0e060014004893b00160164267804500c6342200dc01b1195018e03a83d9099e04fc0e785750ada15cc285859f0bda185c13c8e69008e0e6c1e383c31a6e0ed423785d701ca136c21c8214801701140028009001601742d4886a8017016426780451a1215c42b985fb0bda002c1d7888f094a113473a82e708a9002e42d8e3b10b61bfc3818059099e011468485730bda15b42b18c830aea142c031891908e6232c1ed83091ae60d3c2768cfd021e13a412083ad0786011c00581b880c7216c02c80450362232c2678d090ae617b42b68c830aea142c6b9834f09da33f40a48c9080b30404002886705d20114025800912be131402d404580b2001402280630bc62002031c045000a0bec00087e90276135c40e800910420b6414d88190596205202cc813000a011400087e909ae002441082e91c56200402c8cf11029016600280010fd220740048821079210bc4034045808a00040028009100213ec4108e3b0fd1011600287e9000213ec40e80091042392402c881302ba109c73a82f5185626241e48814800b00146648000806b0ea41eb84fc800b233c2a9881b12ae000414685730bda15b42b18c830aea142c09f81cf008a087438b871907b601cc2768d4d063213a44b0802100aa0ee41c2839d007600d4002800b043e02e4057832a801713a401d80550042002a01ac81b006a019c0e488aa808b018c4ab881b0002133c0228d1c80c724dc40d804b10c9011603988ce804f156442d8e6510bd006e00084cf00e60f6c00d801f004e184423680351281009e6a78000803f006c09c83db0002332c00084cf0012006c03981e50c21006e42d83db0002009c13a8d4e801304f40048a230932071c00488d10156288c74684890036050c008806b04f608c459c8b31012a2cbc588809902ae2c7200dc0450012006c0e388d10156288c00f8357180204d427d800105d61fa41878830808b23440e380091d1a135430c81f304a602ac00fc45b015602542438b2e8037006c00481c711a202ac081401b8012126451140098012011400d849918e9006e00481c711a202ac022800d819601a2004c009038e234400f80450026003403181fd05ea006a031c013038e23440558abd000e0024022807f072e177419180a7011a07fc0f4803d01163674024852d0522018c1f1408d83d2166c60a8aa1182e1054024407f8026071c46880ab157a001c00480450b0601fc2ee8323014e177c32081e9007a022c12e8d9d009214b429a852f07c6136c27a84df00c60a440c7408b966e30ac1528c1480ff007c0e38d2b1a2e056c2028499038e13541b081211ba100360e384d5063a0d2c1b080ed072e0a8408f800c8013011410e81f900d20684102800706de00240c682a90531007e02281c711a20bec00f80ab00fe009c160825e80ff02ac134825e803f071c46880ab003e0d2c17b82fb028e001c0fe818d04d22cba022c1c7008a23440558143025a0d64599407180262cdc06d8068808b) (ReplayFast.packedGroup 6 0x2b5a01bc1c5028500ce0078001032a064c55e812f0a5e137c0058bc100660aac5dd4033963e053c589401d80162b041558ade801f00040ca8193157a04bc2968555059a003c00e8032804300040ca8193157a04bc29784df0a5a155429c864115de00da00ec001001e00840ca81930c82007c59b8087184609945c0801d180900de000819503262c345658ad51bca37cc0598163017e376419a845102720f6c03981b515b500860078001059a06540c98abd025e14b42aa80210067004413d813b03b615c428a8033006b0714047403396721a1c1fb80b9016a05fa010c00f000206540c98abd025e14c42f0853509fe14b4320801f004209940158b3516fe065c601402b800206540c98033010e00ac5c1801d180d00ae0008193032a00cc04385550a72052c1fb8de51be605d40e9802b03d6092c1c3863900ae0edc1d18039006e01f41f38ce507320912015cb7702c600240e2802b172900ce59c8b1507a22cb2010cc21000206546128001001e007c0ca8193157a04bc29a84ff0a5a155429c83f702ea00846f28df300632df40b18009038a2e64015c135004f05c40da40218002064c599401f83ee0132007c00b000206545e082cd03262af4097852d0a72136c00f801104f6001c09d81db0ae216ac5d68e4d177e2c745b582a5001d007e0058001032a064c55e812f0a5a19040a58013003e099458e8bb316d607ac12586390076024a00fc00b1779006e55f814f158d006658c814f168100560098b9d1d2e30aa005c18b00010026039807700d90016002806511fa005400d800b001223fc4058139088e235400c8e1d02b230ac0d484268033001400c884705d6007a00cc00b000a00644778257002a008417a8b310b9200aa010c0050016006400a8847004e23dc18d8b3300421192013c0050016002400a8065004d006600c8035000a202c47d88fd075e002c0048e1d002a23fc26088470096036200cc033000a002c01888f5003206b40554031800a202c01a88470272002c26b8015001200c447f4035800a0ba442340338002001447d8015035a158447e4031817600c428985b3006623cc0918cf111ee331444b403380ea083200fc06511f9005600d800501460054000401b800a211a00ac1c5112d002e000800b002a06b401a4015800a016c47f400b91f20016002800b00ca01644284005800a002c0328854800b006c02282d3059a00540058033000a007c42689891cca09f40b4884a808b005420d800b0002001409f8db7086e06a4421401f8016001409f8009006620bc0238c43008a018200dc00b0066006c00f86350009007e00588488037002c1738848802b002442b800b80020194019800b002a00244888e490ae2145400d889d05d6028c09881a911b1005603280010016071c00a400b80ca0164005805f003638ec44c400b8066018c09d80650016310c3908e3b0146011414385710ae6240c37586ed120e045428a85ed024600c400f8904801704ec000800b000201940e2889a80170bac20d81f11b6e002c21b81bf0352224a031c00100ca203c71d81c50ffd01864278123063616dc425405f80be242200ac0151215016602d8014803f018c00f40338066016c487403390a60194486841b00020bac406813f035236d446b401580b20182005c06511d6016c02c88e7108a23a4263880911b616a446e800b11be18b44708e650066238a005c06511d623a402d805911ce019c44a88451012236c2d488dd11da262400582cd05ea239400a88e280cf211402d88ed11b6019471d88ea80cb06b40004061806a244202fccc911f9016e0e3800080b3016401a88ff0492243a01ac03500b3203c405837d000900d600081c5006a226c0858896806b00d468388fa806b341c47e86d9006a323c2df85630b8217d402c8001037a236a02cc4c308e604dc07882191ac2124420c82e0808f215c417872104f5011662185750ad6147c2388059030500fe1e4805c804f23d470e82b111f900860fb802a803f0f64624401588360052005c31f001233c4138810d095207141d38484800b007c00580090ffa1fb400d80050fea14ec3f2401f8016007c00287f505120a2c21987f2803f1fec3f6801f0ffa002408587f6803f006c3f680050fea1fec09a8266800b1fe400f87fd09821f9c1ed830500361f9431b863b000a1fdc00087ed026a310c67d86290aea15b41e383c90786167c641856304f6048c3f880791a22344c02f81bd0b261fac237824107f206da00fc0090015006e0e2800080171fdc002ccc90fd90006000801b000a0024213803f004e13ec00580210ae2145400f82eb06da02f4458841b04d6229a01fc01f0156009c00d84fb008a046c11980c9018e02ec005800500122cc417a810512a1006e00580050042006c2ba850b008a009c09f82fb052600fc08d8081018e0324598403f800a008400d800b09ae0bec165804500b6095c2ba850b0ada133c013801f027e073c023869d0d4222a401f821f00e6224201fc13f022e039c0758cd9007e0202023c0050042006c00584d705f60b2c14980450aea147c2b88515004e04fc004806112aa1c5414380a301fe037406f80cf00ca011c6f68b1080c300842ba851f0ae214542b68027008a04fc0e780e3043e028c03d80f88043016c14680448037016c013801f008a006c03081430c5a)))) (q (q (ReplayFast.packedGroup 5 0x2c543400f800206540c98abd025e14bc26f853509ea14b42aa85390c8207dc0078011002a00c40008193032a002c015801905562e1c5818bc5149a00ec6e18163010e37cc0ce81c506ce2e8409a801d04c10056008800f000206540c98abd025e14d427a86410016005457d847d04a2082c01e801b18722ce41118022803714b400d8b1705562e1200dc3f700de0ee458d82ab173d0056008800f000206540c98abd025e14bc26f853509ea14b42aa853903ee002c00a825100362ce45c1803b0bb60ffc61a8357185e2e8c02a84428037006c58a82ab16f5006e1ce814f183230045cb835701ea303a00ac001032a064c01c80010326065400a8abd07ee006c1558de51be6273c569819d073a058c0e283a315b204d4131801d82de06cc10f8596802b002c00e8bc08023003c000819503262af4097852d0c82002c0088afb184e14e423e825103d200f45bf825b002a0fdc0bd8e911749005603783b9173500460078257000e00040ca8193157a04bc296853909b619040088e51002a00840148b1916ea021c0f48627004a2c22014c257000e07dc0b18b37010e0d9c13085970b32344c6e28bf0804314bc26f852d0a72002c5908b6d1762370c0b181e90c4e190c5848c8b027201e40428024802b002c0108ae0802300040ca8033170600040ca8193157a04bc0078257000e00cc014852d0a72370c00a8bf302f20042019c00f000200a412b8007032a064c55e812f0a5a0fdc019801116e500ce1fb8257000e0e740e281c7002200cc19b811317260c2c07a8be88067001c5f6402983ee002c128804c802307a4024400f800206540c9800f002200a4018cc3716860aac61e40298022003c000819503262af4097852f09be14d427f84f50a5a155429c8641005200ae5c68b3900a230ea014cabd001600641558b8716062f1401d8dc302c6021c6f98367001230246198265038a071c5d081350c96009a008c00f000206540c98abd025e14d427a8641035a002c008802b17822e2c61c8b0b167200ec066808700460b9c4c28691005100ae008800f0002064c59a82ab183500460078001032a064c55e812f0a5a14e40d68031167200ac008827b019a2e241a681611c8a012c416402b800206540c98031157a00cc009802b184900c60008193032a2af4097852d0aaa14d40078033002613fc0228df30062004413d813b03b6031c2ba8005001202b401b4031800206540c98abd025e14b42aa8033001e01146f98de507ee05d429c8535002613fc018802b8002065409785310bc214d427f852d0c820994015404580020654097852f09be064c598814f162900e659c8b0500a2) (ReplayFast.packedGroup 4 0x2d1c5888b61169206ec5aa400b8002064c005400d800a2d72005c005000206540b34009807e0402002c009000a2aa2004c0010326003400884110012002c1ca81e7001e03bc0fa804f066a280c04f802500250046004800500a50036005800f0019002e0028aa9001236f429a857f000a378461340058002064c0024009801e01a2002c0110002065459a8005055a30a2002c001032a2cd4007802f1c9e14b42aa800b096e2ea45f28de501de003c000819517ca002c5d48b7115ce393c29a84ff072207140028b91026a00242f2848d004d00460008019002206540078069055a2aaa00cc001032a003c017800d1c9e14d42bf800f1bc201a2008c00f0b1e01c2007c001032a064c0078019003a004400e801b04ba2aac53682ab15622a7c1ab82a5155900766158a7305562ad2008c019001e00040ca8193002229c455982ab1575006e5338a550556298200cc00f154e0004007819503262af4097852f09be14b4320800b0032095c3098007003629fc5328a731532021c0f480411d222a1200dcaab04ae001c55e83f7003e09745368087003629ec54e8a9306ae01bc0c683c50765006e53e8a9703d201047488a828033003c55480118002003c0ca8aab001e29ec0008193001e2af400883f7073a0e8c5368a9d154a005613280348023)) (q (ReplayFast.packedGroup 2 0x64c5b080050c1200340048381000e12ac1328011000a004c53b8b4716220dc41b9800316ad00260028abd038e00240088a77168e2c445a6837116920054043804316ad00660028b60802300145af400f800206540c9818b00160044002822f03ee2af4304800e8023001404d8068801f00141b88b4d009a) (q (ReplayFast.packedGroup 1 0x3c00081a900160b343048003005a383423d80190c46040403481e7002207ec1f3857b168e05341ce80170106071c02e4003800a003c000800b0316) (ReplayFast.packedGroup 0 0x206b40008195000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19143 : (runProg 6 (evenMask 217) (s19143,get4 s19143 0) p19143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h46 h76 h84 h86 h88 h92 h94 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19143 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4754 u26 26) u72 72),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1757,(R (R (R Z6322 u40 40) u85 85) u104 104),Z1757,Z1757⟩,⟨(R u113 Z2943 113),(R (R Z7798 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5021 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z2024 u104 104),(R (R (R (R Z6786 u40 40) u68 68) u85 85) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3162 127),(R Z4090 u76 76)⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z5472 u87 87),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7028 u70 70) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3380,(R Z4382 u26 26)⟩,⟨⟨(R Z1260 u26 26),(R Z5723 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2540 113),(R (R (R (R Z7381 u40 40) u83 83) u104 104) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3641,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4825 u26 26) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1822,(R (R Z6603 u40 40) u104 104),Z1822,Z1822⟩,⟨(R Z2987 u26 26),(R (R (R (R Z7827 u40 40) u46 46) u104 104) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3886⟩,⟨⟨(R u42 Z466 42),(R Z5105 u26 26),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u42 Z2144 42),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u63 Z3237 63),(R Z4135 u26 26)⟩,⟨⟨(R u79 Z743 79),(R (R Z5533 u26 26) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2382,(R Z7105 u118 118),Z2382,Z2382⟩,Z3458,(R Z4415 u26 26)⟩,⟨⟨Z1361,(R (R Z5927 u40 40) u104 104),Z1361,Z1361⟩,⟨(R u49 Z2609 49),(R (R Z7481 u85 85) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3688,Z4616⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4952 u26 26) u76 76) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1886,(R (R (R Z6646 u40 40) u104 104) u118 118),Z1886,Z1886⟩,(R u63 Z3037 63),(R Z3980 u72 72)⟩,⟨⟨(R u79 Z551 79),Z5159,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2224,(R Z6888 u70 70),Z2224,Z2224⟩,(R u63 Z3266 63),Z4174⟩,⟨⟨(R u15 Z767 15),(R Z5555 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7165 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3517,Z4468⟩,⟨⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6040 u70 70) u83 83),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2743 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759,Z4692⟩⟩,⟨⟨⟨Z249,(R (R Z4973 u26 26) u76 76),Z249,Z249⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6726 u68 68) u70 70),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u92 Z3101 92),(R Z4042 u72 72)⟩,⟨⟨(R u15 Z621 15),(R Z5446 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u42 Z2253 42),(R (R Z6969 u70 70) u118 118),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3321,(R Z4340 u87 87)⟩,⟨⟨Z937,(R Z5586 u26 26),Z937,Z937⟩,⟨(R Z2504 u104 104),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3578,(R Z4517 u96 96)⟩,⟨⟨(R (R Z1630 u24 24) u30 30),(R (R Z6143 u40 40) u104 104),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2846 127),(R (R Z7763 u46 46) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4801 u72 72) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1763 u106 106),(R Z6434 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7810 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3873⟩,⟨⟨(R u1 Z415 1),(R Z5043 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2083,(R (R Z6816 u68 68) u118 118),Z2083,Z2083⟩,Z3177,(R Z4102 u76 76)⟩,⟨⟨(R u94 Z713 94),(R Z5504 u87 87),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z2319 u46 46),(R (R (R Z7034 u70 70) u116 116) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3395,(R Z4386 u26 26)⟩,⟨⟨Z1287,Z5784,Z1287,Z1287⟩,⟨(R u49 Z2544 49),(R Z7391 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649,Z4568⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4857 u72 72) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1832,Z6626,Z1832,Z1832⟩,⟨(R Z3015 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3939⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5110 u26 26),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u42 Z2151 42),(R (R (R (R Z6867 u40 40) u68 68) u104 104) u118 118),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u127 Z3248 127),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z748 79),(R (R Z5538 u26 26) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2389,(R (R Z7138 u40 40) u104 104),Z2389,Z2389⟩,Z3465,Z4432⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5962 u68 68) u82 82),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2652,(R Z7594 u116 116),Z2652,Z2652⟩,Z3718,Z4632⟩⟩,⟨⟨⟨Z152,(R (R Z4956 u76 76) u87 87),Z152,Z152⟩,⟨Z1896,(R (R Z6650 u40 40) u104 104),Z1896,Z1896⟩,(R u127 Z3061 127),(R Z3998 u72 72)⟩,⟨⟨Z574,(R (R (R Z5420 u26 26) u87 87) u96 96),Z574,Z574⟩,⟨Z2240,(R (R Z6897 u46 46) u70 70),Z2240,Z2240⟩,(R u63 Z3270 63),Z4184⟩,⟨⟨Z811,(R Z5560 u26 26),Z811,Z811⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525,Z4480⟩,⟨⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2767,(R (R Z7734 u40 40) u104 104),Z2767,Z2767⟩,Z3763,Z4702⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4977 u26 26) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6731 u68 68) u82 82),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u92 Z3116 92),(R Z4052 u76 76)⟩,⟨⟨(R u15 Z632 15),(R (R Z5451 u87 87) u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u42 Z2257 42),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3328,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨Z1038,(R Z5653 u96 96),Z1038,Z1038⟩,⟨(R u49 Z2524 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596,(R Z4522 u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6174 u82 82) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2870,(R (R Z7776 u40 40) u104 104),Z2870,Z2870⟩,Z3826,(R (R (R Z4737 u26 26) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1786,(R (R Z6542 u40 40) u104 104),Z1786,Z1786⟩,⟨Z2965,(R (R (R Z7819 u40 40) u46 46) u104 104),Z2965,Z2965⟩,Z3878⟩,⟨⟨(R u65 Z437 65),(R (R Z5088 u26 26) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2099,(R (R Z6844 u46 46) u68 68),Z2099,Z2099⟩,(R (R Z3200 u30 30) u46 46),(R Z4115 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5508 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2342,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2342,Z2342⟩,Z3418,(R Z4398 u26 26)⟩,⟨⟨(R u94 Z1320 94),(R Z5814 u120 120),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2548 49),(R (R Z7450 u85 85) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3665,Z4587⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4907 u26 26) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6635 u40 40) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z3019 63),(R Z7839 u46 46),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3955⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5114 u26 26),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6874 u46 46) u68 68),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u127 Z3253 127),Z4154⟩,⟨⟨(R u15 Z759 15),(R Z5542 u26 26),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2396 u106 106),(R (R Z7153 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3491,Z4440⟩,⟨⟨Z1447,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1447,Z1447⟩,⟨(R Z2669 u20 20),(R Z7603 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3724,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4962 u76 76) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1920,(R (R Z6702 u116 116) u118 118),Z1920,Z1920⟩,Z3082,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z587,(R (R Z5429 u26 26) u87 87),Z587,Z587⟩,⟨(R u42 Z2244 42),(R (R (R (R Z6925 u40 40) u70 70) u83 83) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u63 Z3274 63),(R (R Z4316 u26 26) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5576 u26 26),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2477 u46 46),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3540,Z4498⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6090 u70 70) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u22 22),(R Z7744 u46 46),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3769,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z5008 u76 76) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6745 u68 68) u116 116),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u63 Z3127 63),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z646 79),(R (R Z5455 u87 87) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2261,(R (R (R Z7009 u40 40) u70 70) u104 104),Z2261,Z2261⟩,Z3352,(R Z4366 u87 87)⟩,⟨⟨Z1142,(R Z5708 u96 96),Z1142,Z1142⟩,⟨(R u113 Z2528 113),(R (R Z7359 u83 83) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616,(R Z4534 u96 96)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2914 49),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3831,(R (R Z4743 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4821 u26 26) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1814,(R (R Z6574 u40 40) u104 104),Z1814,Z1814⟩,⟨Z2976,(R (R (R Z7823 u40 40) u46 46) u104 104),Z2976,Z2976⟩,Z3882⟩,⟨⟨(R u65 Z452 65),(R Z5098 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2134 u106 106),(R (R Z6854 u68 68) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u94 Z3222 94),(R Z4130 u87 87)⟩,⟨⟨(R u15 Z733 15),(R Z5522 u26 26),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z2347,(R (R Z7066 u83 83) u118 118),Z2347,Z2347⟩,Z3439,(R Z4407 u26 26)⟩,⟨⟨(R u94 Z1333 94),Z5858,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2596 49),(R (R (R (R Z7470 u40 40) u46 46) u85 85) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3680,Z4604⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4912 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z6640 u40 40) u46 46) u104 104),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3030 63),(R Z7847 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z5147 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2212,(R (R (R Z6878 u46 46) u68 68) u116 116),Z2212,Z2212⟩,(R u127 Z3259 127),Z4160⟩,⟨⟨(R u15 Z763 15),(R (R Z5548 u26 26) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2400 u106 106),(R (R Z7157 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3498,(R Z4458 u120 120)⟩,⟨⟨(R Z1471 u30 30),(R (R Z6022 u68 68) u118 118),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2707 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739,Z4676⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4968 u26 26) u76 76) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1930,(R (R Z6718 u68 68) u70 70),Z1930,Z1930⟩,(R Z3095 u28 28),(R Z4032 u72 72)⟩,⟨⟨(R Z591 u28 28),(R Z5442 u87 87),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2248,(R (R Z6941 u70 70) u85 85),Z2248,Z2248⟩,Z3317,(R (R Z4327 u87 87) u96 96)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5582 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2493,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2493,Z2493⟩,Z3561,Z4510⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R Z6110 u85 85),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794,Z4720⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5017 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z2002 u40 40),(R (R Z6770 u68 68) u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3139 63),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z693 u46 46),(R (R Z5460 u87 87) u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2276,(R (R (R (R Z7018 u40 40) u46 46) u70 70) u104 104),Z2276,Z2276⟩,Z3372,(R (R Z4377 u26 26) u96 96)⟩,⟨⟨Z1248,(R Z5719 u96 96),Z1248,Z1248⟩,⟨(R u113 Z2534 113),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u42 Z1723 42),(R (R Z6222 u82 82) u116 116),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2927 49),Z7790,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3858,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4757 u72 72) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1759 u106 106),(R (R (R Z6324 u40 40) u85 85) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2946 113),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3864⟩,⟨⟨(R u1 Z408 1),(R Z5027 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z2025 u104 104),(R (R (R Z6789 u46 46) u68 68) u85 85),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3164 127),(R Z4092 u76 76)⟩,⟨⟨(R u94 Z703 94),(R Z5479 u87 87),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7029 u70 70) u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3392,(R Z4383 u26 26)⟩,⟨⟨Z1282,(R Z5724 u96 96),Z1282,Z1282⟩,⟨Z2541,(R (R (R Z7382 u40 40) u83 83) u104 104),Z2541,Z2541⟩,Z3642,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4850 u72 72) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1826,(R (R Z6604 u40 40) u104 104),Z1826,Z1826⟩,⟨Z3004,(R (R (R (R Z7828 u40 40) u46 46) u104 104) u118 118),Z3004,Z3004⟩,(R Z3895 u72 72)⟩,⟨⟨(R u42 Z472 42),(R Z5106 u26 26),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u42 Z2145 42),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u63 Z3238 63),Z4138⟩,⟨⟨(R u79 Z744 79),(R (R Z5534 u26 26) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2383,(R (R Z7130 u40 40) u104 104),Z2383,Z2383⟩,Z3460,(R Z4418 u26 26)⟩,⟨⟨(R Z1364 u28 28),Z5931,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2610 49),(R Z7482 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3708,Z4618⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4953 u76 76) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1892,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1892,Z1892⟩,(R u127 Z3049 127),(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u79 Z556 79),Z5161,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2236,(R Z6893 u70 70),Z2236,Z2236⟩,(R u63 Z3267 63),Z4176⟩,⟨⟨(R u15 Z768 15),(R (R Z5556 u26 26) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7170 u116 116) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3519,(R Z4470 u96 96)⟩,⟨⟨(R u94 Z1536 94),(R (R Z6042 u70 70) u85 85),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2755,(R Z7623 u46 46),Z2755,Z2755⟩,Z3760,Z4696⟩⟩,⟨⟨⟨Z251,(R (R Z4974 u26 26) u76 76),Z251,Z251⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R Z6728 u68 68) u70 70) u116 116),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3109,(R Z4044 u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z5448 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u42 Z2254 42),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3325,(R Z4348 u87 87)⟩,⟨⟨(R Z940 u20 20),(R Z5598 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2505 u104 104),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3589,(R Z4518 u96 96)⟩,⟨⟨(R (R Z1631 u24 24) u28 28),Z6146,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 Z2849 127),(R (R Z7764 u46 46) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3814,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1765,(R Z6438 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2955 113),Z7811,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3874⟩,⟨⟨(R u1 Z423 1),(R Z5045 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u42 Z2084 42),(R Z6839 u68 68),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3182,(R Z4103 u76 76)⟩,⟨⟨(R u94 Z716 94),(R Z5505 u87 87),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2326,(R (R Z7035 u70 70) u116 116),Z2326,Z2326⟩,Z3397,(R Z4387 u26 26)⟩,⟨⟨(R u94 (R u92 Z1315 92) 94),(R Z5787 u120 120),(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨(R u49 Z2545 49),(R (R Z7396 u83 83) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651,Z4576⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4867 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1834,(R (R Z6630 u40 40) u104 104),Z1834,Z1834⟩,⟨(R Z3016 u106 106),(R (R (R Z7832 u40 40) u104 104) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3943⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5111 u26 26),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u42 Z2152 42),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u127 Z3249 127),(R Z4148 u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2390,(R Z7141 u46 46),Z2390,Z2390⟩,Z3467,Z4434⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5970 u68 68) u85 85),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2653,Z7597,Z2653,Z2653⟩,Z3719,Z4634⟩⟩,⟨⟨⟨Z159,(R (R Z4958 u76 76) u87 87),Z159,Z159⟩,⟨Z1899,(R (R Z6651 u40 40) u104 104),Z1899,Z1899⟩,(R u127 Z3063 127),(R Z4000 u72 72)⟩,⟨⟨Z576,(R (R Z5421 u26 26) u87 87),Z576,Z576⟩,⟨Z2241,(R (R Z6899 u70 70) u118 118),Z2241,Z2241⟩,(R u63 Z3271 63),Z4186⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5563 u26 26) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2454,(R Z7219 u82 82),Z2454,Z2454⟩,Z3536,Z4482⟩,⟨⟨(R (R u94 Z1549 94) u96 96),(R (R (R Z6075 u40 40) u70 70) u104 104),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R Z2775 u22 22),Z7736,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3764,Z4704⟩⟩,⟨⟨⟨Z269,(R (R Z4978 u26 26) u76 76),Z269,Z269⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6738 u68 68),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R Z3118 u116 116),(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u15 Z633 15),(R Z5452 u87 87),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u42 Z2258 42),(R Z7004 u70 70),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3335,(R Z4361 u87 87)⟩,⟨⟨(R Z1046 u22 22),(R Z5654 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2525 113),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613,(R Z4524 u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7777 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3827,(R (R Z4739 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4816 u26 26) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1788,(R (R Z6543 u40 40) u104 104),Z1788,Z1788⟩,⟨Z2966,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2966,Z2966⟩,Z3879⟩,⟨⟨(R u65 Z440 65),(R Z5089 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z2130 u106 106),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R (R Z3201 u30 30) u46 46),(R Z4116 u76 76)⟩,⟨⟨(R u15 Z728 15),(R (R Z5510 u26 26) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2343,(R Z7055 u83 83),Z2343,Z2343⟩,Z3432,(R Z4402 u26 26)⟩,⟨⟨(R u94 (R u92 Z1326 92) 94),(R Z5815 u120 120),(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z7454 u40 40) u85 85) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3668,Z4588⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4908 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6636 u40 40) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z3023 63),(R (R Z7844 u46 46) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3959⟩,⟨⟨Z512,Z5118,Z512,Z512⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z6875 u68 68) u116 116),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u127 Z3254 127),Z4155⟩,⟨⟨(R u15 Z760 15),(R Z5543 u26 26),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2397 u106 106),(R (R (R Z7154 u40 40) u46 46) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3493,Z4450⟩,⟨⟨Z1464,(R Z6006 u68 68),Z1464,Z1464⟩,⟨(R Z2670 u20 20),(R (R Z7605 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3733,Z4644⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1922,(R Z6706 u116 116),Z1922,Z1922⟩,Z3085,(R Z4016 u72 72)⟩,⟨⟨(R Z588 u28 28),(R (R Z5430 u26 26) u87 87),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u42 Z2245 42),(R (R Z6927 u70 70) u83 83),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3291 127),(R Z4320 u87 87)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5578 u26 26) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z7252 u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3542,Z4500⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2779 u22 22),(R (R Z7748 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3773,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1977,(R (R Z6746 u68 68) u118 118),Z1977,Z1977⟩,(R u63 Z3128 63),(R Z4074 u76 76)⟩,⟨⟨(R u79 Z648 79),(R (R Z5456 u87 87) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2262,(R (R Z7012 u46 46) u70 70),Z2262,Z2262⟩,Z3353,(R Z4368 u87 87)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5714 u96 96) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2529 113),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3617,(R Z4536 u96 96)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2917 49),(R (R Z7781 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3832,(R (R Z4745 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4822 u26 26) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1815,(R (R Z6575 u40 40) u104 104),Z1815,Z1815⟩,⟨(R u42 Z2977 42),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3883⟩,⟨⟨Z459,(R Z5100 u87 87),Z459,Z459⟩,⟨(R u42 Z2138 42),(R Z6855 u68 68),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3224 u118 118),(R Z4132 u87 87)⟩,⟨⟨(R u15 Z735 15),(R (R Z5529 u26 26) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2376,(R (R Z7079 u85 85) u116 116),Z2376,Z2376⟩,Z3452,(R Z4408 u26 26)⟩,⟨⟨Z1341,(R Z5872 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7471 u40 40) u85 85) u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3682,Z4608⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4913 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1871,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1871,Z1871⟩,⟨(R u63 Z3031 63),(R Z7848 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z3975 u72 72) u76 76)⟩,⟨⟨(R u15 Z519 15),Z5148,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2214,(R (R Z6882 u68 68) u116 116),Z2214,Z2214⟩,(R u127 Z3261 127),Z4168⟩,⟨⟨(R u15 Z764 15),(R Z5550 u26 26),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7159 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3500,(R Z4460 u120 120)⟩,⟨⟨(R Z1499 u85 85),(R Z6026 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2718 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3741,Z4680⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4969 u26 26) u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1931,(R (R Z6721 u68 68) u70 70),Z1931,Z1931⟩,(R Z3096 u28 28),(R Z4036 u72 72)⟩,⟨⟨Z618,(R (R Z5443 u87 87) u96 96),Z618,Z618⟩,⟨Z2249,(R (R (R Z6944 u70 70) u85 85) u118 118),Z2249,Z2249⟩,Z3318,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5583 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2501 u104 104),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3572,Z4512⟩,⟨⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z6118,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u63 Z2815 63),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3799,(R Z4724 u120 120)⟩⟩,⟨⟨⟨Z354,(R (R Z5018 u76 76) u120 120),Z354,Z354⟩,⟨Z2015,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z2015,Z2015⟩,(R u63 Z3140 63),(R Z4084 u76 76)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z2285,(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),Z2285,Z2285⟩,Z3373,(R (R Z4378 u26 26) u96 96)⟩,⟨⟨Z1251,(R Z5720 u96 96),Z1251,Z1251⟩,⟨(R u113 Z2535 113),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632,(R (R Z4543 u96 96) u120 120)⟩,⟨⟨Z1735,(R (R Z6226 u82 82) u118 118),Z1735,Z1735⟩,⟨(R u49 Z2930 49),(R (R Z7791 u46 46) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3860,(R (R Z4749 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4759 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1760 u106 106),(R Z6346 u85 85),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3866⟩,⟨⟨(R u1 Z411 1),(R Z5028 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z2027 u104 104),(R (R (R Z6791 u68 68) u85 85) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3166 127),(R Z4098 u76 76)⟩,⟨⟨(R u94 Z707 94),(R Z5486 u87 87),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2295,(R Z7030 u70 70),Z2295,Z2295⟩,Z3393,(R Z4384 u26 26)⟩,⟨⟨Z1285,Z5775,Z1285,Z1285⟩,⟨(R u49 Z2542 49),(R (R Z7389 u83 83) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3644,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4855 u72 72) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1827,(R Z6618 u116 116),Z1827,Z1827⟩,⟨(R Z3012 u106 106),(R (R (R Z7829 u40 40) u46 46) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3930 u96 96)⟩,⟨⟨(R Z480 u26 26),(R Z5107 u26 26),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u42 Z2146 42),(R (R (R (R Z6865 u40 40) u46 46) u68 68) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u63 Z3241 63),Z4140⟩,⟨⟨(R u79 Z745 79),(R (R Z5536 u26 26) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2384,(R Z7133 u46 46),Z2384,Z2384⟩,Z3463,(R Z4426 u96 96)⟩,⟨⟨(R Z1366 u28 28),(R (R Z5954 u68 68) u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2632 113),(R (R Z7487 u85 85) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3710,Z4620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4954 u76 76) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1893,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1893,Z1893⟩,(R u127 Z3050 127),(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u79 Z557 79),(R Z5162 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2237,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2237,Z2237⟩,(R u63 Z3268 63),(R Z4178 u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z5557 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7175 u82 82) u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3521,(R Z4472 u96 96)⟩,⟨⟨(R u94 (R u86 Z1543 86) 94),(R Z6066 u70 70),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2756,(R Z7625 u118 118),Z2756,Z2756⟩,Z3761,(R Z4698 u120 120)⟩⟩,⟨⟨⟨Z258,(R (R Z4975 u26 26) u76 76),Z258,Z258⟩,⟨Z1955,(R (R (R Z6729 u68 68) u70 70) u118 118),Z1955,Z1955⟩,(R u92 Z3110 92),(R Z4046 u72 72)⟩,⟨⟨(R u15 Z630 15),(R Z5449 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u42 Z2255 42),(R (R Z6997 u46 46) u70 70),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3326,(R Z4352 u87 87)⟩,⟨⟨(R Z941 u20 20),(R Z5599 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 Z2510 49),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3591,(R Z4519 u96 96)⟩,⟨⟨Z1659,(R Z6158 u116 116),Z1659,Z1659⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7767 u116 116),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3817,(R (R Z4733 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1770,(R Z6442 u118 118),Z1770,Z1770⟩,⟨(R u113 Z2956 113),(R (R Z7813 u46 46) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3875⟩,⟨⟨(R u1 Z426 1),(R (R Z5051 u76 76) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u42 Z2087 42),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u42 Z2087 42),(R u42 Z2087 42)⟩,Z3188,(R Z4106 u76 76)⟩,⟨⟨(R Z719 u70 70),(R (R Z5506 u87 87) u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2329,(R (R Z7036 u70 70) u118 118),Z2329,Z2329⟩,Z3399,(R Z4388 u26 26)⟩,⟨⟨(R u92 Z1317 92),Z5788,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2546 49),(R (R Z7397 u83 83) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4874 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1838,(R (R Z6631 u40 40) u104 104),Z1838,Z1838⟩,⟨(R Z3017 u106 106),(R Z7834 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3950⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5112 u26 26) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u42 Z2156 42),(R Z6869 u68 68),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3250 127),Z4152⟩,⟨⟨(R u79 Z754 79),(R (R Z5540 u26 26) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2394,(R (R Z7145 u40 40) u104 104),Z2394,Z2394⟩,Z3488,Z4436⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2658,(R (R Z7598 u40 40) u104 104),Z2658,Z2658⟩,Z3721,Z4636⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4960 u76 76) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1918,(R Z6681 u118 118),Z1918,Z1918⟩,Z3071,(R Z4002 u72 72)⟩,⟨⟨Z580,(R (R Z5423 u26 26) u87 87),Z580,Z580⟩,⟨Z2242,(R (R Z6907 u70 70) u82 82),Z2242,Z2242⟩,(R u63 Z3272 63),Z4188⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5565 u26 26),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,Z3538,Z4484⟩,⟨⟨Z1553,(R Z6078 u70 70),Z1553,Z1553⟩,⟨(R Z2776 u22 22),(R (R Z7741 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3765,Z4706⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4993 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z6741 u40 40) u68 68) u104 104),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3124,(R (R Z4068 u26 26) u76 76)⟩,⟨⟨(R u15 Z634 15),(R Z5453 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2259,(R (R Z7006 u70 70) u116 116),Z2259,Z2259⟩,Z3341,(R Z4363 u87 87)⟩,⟨⟨(R Z1048 u22 22),(R (R Z5660 u96 96) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2526 113),(R (R Z7330 u83 83) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614,(R Z4530 u96 96)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7778 u40 40) u46 46) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4817 u26 26) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1789,(R (R Z6544 u40 40) u104 104),Z1789,Z1789⟩,⟨(R u42 Z2968 42),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3880⟩,⟨⟨(R u65 Z441 65),(R Z5090 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z2131 u106 106),(R Z6851 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u94 Z3213 94),(R Z4118 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5517 u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2344,(R (R (R Z7061 u40 40) u83 83) u104 104),Z2344,Z2344⟩,Z3434,(R Z4403 u26 26)⟩,⟨⟨(R u94 (R u92 Z1327 92) 94),Z5828,(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨(R u49 Z2551 49),(R (R (R Z7461 u40 40) u85 85) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3670,Z4598⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4910 u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z6638 u40 40) u46 46) u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3024 63),(R Z7845 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3971⟩,⟨⟨(R u15 Z513 15),(R Z5138 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2189,(R (R Z6876 u68 68) u118 118),Z2189,Z2189⟩,(R u127 Z3256 127),Z4156⟩,⟨⟨(R u15 Z761 15),(R Z5546 u26 26),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2398,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2398,Z2398⟩,Z3495,Z4452⟩,⟨⟨Z1465,(R (R Z6014 u46 46) u68 68),Z1465,Z1465⟩,⟨(R Z2671 u20 20),Z7607,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3735,Z4646⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4964 u76 76) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1923,(R (R Z6713 u68 68) u70 70),Z1923,Z1923⟩,Z3092,(R Z4018 u72 72)⟩,⟨⟨(R Z589 u28 28),(R (R Z5432 u87 87) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u42 Z2246 42),(R (R (R Z6930 u70 70) u83 83) u118 118),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u127 Z3293 127),(R Z4322 u87 87)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5580 u26 26),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2479 u40 40),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3553,(R Z4502 u120 120)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2806,(R (R Z7749 u40 40) u104 104),Z2806,Z2806⟩,Z3774,Z4716⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5010 u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1989,(R (R Z6754 u68 68) u82 82),Z1989,Z1989⟩,(R u63 Z3136 63),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u79 Z660 79),(R (R Z5458 u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2273,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2273,Z2273⟩,Z3357,(R Z4370 u26 26)⟩,⟨⟨(R Z1154 u24 24),(R Z5716 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z7368 u83 83) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618,(R Z4538 u96 96)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2920 49),Z7782,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847,(R (R Z4746 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1818,Z6598,Z1818,Z1818⟩,⟨(R u42 Z2979 42),(R (R (R Z7825 u40 40) u104 104) u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3884⟩,⟨⟨Z460,(R Z5101 u87 87),Z460,Z460⟩,⟨(R u42 Z2139 42),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u63 Z3232 63),(R Z4133 u26 26)⟩,⟨⟨(R u15 Z741 15),(R Z5530 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2377,(R (R Z7100 u40 40) u104 104),Z2377,Z2377⟩,Z3455,(R (R Z4410 u26 26) u120 120)⟩,⟨⟨Z1355,(R Z5895 u85 85),Z1355,Z1355⟩,⟨(R u49 Z2598 49),(R (R (R Z7473 u40 40) u85 85) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4915 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1873,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1873,Z1873⟩,⟨(R u63 Z3035 63),(R (R Z7852 u116 116) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u15 Z529 15),(R Z5154 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2217,(R (R Z6884 u70 70) u82 82),Z2217,Z2217⟩,(R u127 Z3263 127),Z4170⟩,⟨⟨(R u15 Z765 15),(R Z5551 u26 26),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7160 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3505,Z4464⟩,⟨⟨(R u94 (R u86 Z1531 86) 94),(R (R Z6034 u70 70) u82 82),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2719 49),(R (R (R Z7614 u40 40) u46 46) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4970 u26 26) u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1934,(R (R Z6722 u68 68) u70 70),Z1934,Z1934⟩,(R Z3097 u28 28),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z619 15),(R Z5444 u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2251,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2251,Z2251⟩,Z3319,(R Z4332 u87 87)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5584 u26 26) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2502 u104 104),(R (R (R (R Z7274 u40 40) u46 46) u82 82) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3575,(R Z4515 u96 96)⟩,⟨⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z6138,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u63 Z2821 63),(R (R Z7753 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3810,(R Z4726 u120 120)⟩⟩,⟨⟨⟨Z364,(R Z5019 u76 76),Z364,Z364⟩,⟨Z2016,(R (R (R Z6775 u46 46) u68 68) u83 83),Z2016,Z2016⟩,(R u127 Z3153 127),(R Z4086 u76 76)⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z5462 u87 87) u96 96),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3375,(R (R Z4379 u26 26) u96 96)⟩,⟨⟨Z1254,(R Z5721 u96 96),Z1254,Z1254⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7379 u40 40) u46 46) u83 83) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨Z1750,(R Z6230 u82 82),Z1750,Z1750⟩,⟨(R u49 Z2932 49),(R Z7795 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861,(R (R Z4750 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1762 u106 106),(R (R Z6422 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z7802 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3868⟩,⟨⟨(R u1 Z414 1),(R (R Z5033 u76 76) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2029,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2029,Z2029⟩,Z3175,(R Z4100 u76 76)⟩,⟨⟨(R u94 Z709 94),(R Z5501 u87 87),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2318 u46 46),(R (R (R Z7032 u46 46) u70 70) u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3394,(R Z4385 u26 26)⟩,⟨⟨Z1286,Z5779,Z1286,Z1286⟩,⟨(R u49 Z2543 49),(R (R Z7390 u83 83) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3645,Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1828,(R Z6622 u118 118),Z1828,Z1828⟩,⟨(R Z3014 u106 106),(R (R (R (R Z7830 u40 40) u104 104) u116 116) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z3931 u96 96)⟩,⟨⟨(R Z506 u76 76),(R Z5109 u26 26),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u42 Z2150 42),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u63 Z3247 63),Z4142⟩,⟨⟨(R u79 Z747 79),(R (R Z5537 u26 26) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2388,(R Z7134 u116 116),Z2388,Z2388⟩,Z3464,(R Z4428 u96 96)⟩,⟨⟨(R Z1393 u83 83),(R Z5958 u68 68),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u113 Z2634 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716,Z4628⟩⟩,⟨⟨⟨Z146,(R (R (R Z4955 u76 76) u87 87) u96 96),Z146,Z146⟩,⟨Z1894,(R (R Z6649 u40 40) u104 104),Z1894,Z1894⟩,(R u127 Z3056 127),(R (R Z3996 u26 26) u72 72)⟩,⟨⟨Z567,Z5163,Z567,Z567⟩,⟨Z2238,(R Z6896 u70 70),Z2238,Z2238⟩,(R u63 Z3269 63),(R Z4180 u120 120)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5558 u26 26),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3524,Z4478⟩,⟨⟨(R u94 (R u86 Z1544 86) 94),(R (R (R Z6073 u40 40) u70 70) u104 104),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2764,Z7733,Z2764,Z2764⟩,Z3762,(R Z4700 u120 120)⟩⟩,⟨⟨⟨Z262,(R (R (R Z4976 u26 26) u76 76) u120 120),Z262,Z262⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6730 u68 68) u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u92 Z3113 92),(R Z4048 u72 72)⟩,⟨⟨(R u15 Z631 15),(R Z5450 u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u42 Z2256 42),(R (R Z6998 u70 70) u116 116),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3327,(R Z4356 u87 87)⟩,⟨⟨Z1037,Z5616,Z1037,Z1037⟩,⟨(R u49 Z2522 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3595,(R Z4520 u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z6162 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2860,(R (R Z7769 u40 40) u104 104),Z2860,Z2860⟩,Z3823,(R (R (R Z4736 u72 72) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4811 u72 72) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1782,(R (R Z6541 u40 40) u104 104),Z1782,Z1782⟩,⟨(R u113 Z2958 113),(R (R Z7818 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3876⟩,⟨⟨(R u65 Z434 65),(R Z5052 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u42 Z2089 42),(R Z6843 u68 68),(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R Z3198 u46 46),(R Z4108 u76 76)⟩,⟨⟨(R u15 Z726 15),(R (R Z5507 u87 87) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2330,(R Z7043 u82 82),Z2330,Z2330⟩,Z3417,(R Z4390 u26 26)⟩,⟨⟨(R u92 Z1318 92),Z5807,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u49 Z2547 49),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663,Z4584⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4906 u76 76) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1846,(R (R Z6634 u40 40) u104 104),Z1846,Z1846⟩,⟨Z3018,Z7836,Z3018,Z3018⟩,Z3954⟩,⟨⟨(R Z510 u106 106),(R Z5113 u26 26),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6870 u46 46) u68 68),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R u127 Z3252 127),Z4153⟩,⟨⟨(R u79 Z757 79),(R (R Z5541 u26 26) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2395 u106 106),(R (R Z7152 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3489,Z4438⟩,⟨⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R (R Z6003 u40 40) u68 68) u104 104),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z2664,(R Z7601 u46 46),Z2664,Z2664⟩,Z3722,(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4961 u76 76) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1919,(R (R Z6690 u46 46) u116 116),Z1919,Z1919⟩,Z3073,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z586 u28 28),(R (R Z5427 u26 26) u87 87),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u42 Z2243 42),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u63 Z3273 63),(R (R Z4314 u26 26) u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5573 u26 26),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z7223 u46 46) u82 82),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,Z3539,Z4494⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z6081 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2777 u22 22),Z7742,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3767,Z4708⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5003 u76 76) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z6744 u46 46) u68 68),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u63 Z3125 63),(R Z4070 u76 76)⟩,⟨⟨(R u79 Z645 79),(R (R Z5454 u87 87) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2260,(R (R Z7007 u70 70) u118 118),Z2260,Z2260⟩,Z3351,(R Z4364 u87 87)⟩,⟨⟨Z1141,(R Z5669 u120 120),Z1141,Z1141⟩,⟨(R u113 Z2527 113),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615,(R Z4532 u96 96)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2912,(R (R (R Z7779 u40 40) u104 104) u116 116),Z2912,Z2912⟩,Z3830,(R (R Z4742 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4820 u26 26) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1796,(R Z6558 u116 116),Z1796,Z1796⟩,⟨(R u42 Z2971 42),(R (R Z7822 u40 40) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3881⟩,⟨⟨(R u65 Z450 65),(R (R Z5091 u87 87) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2133 u106 106),(R (R Z6852 u46 46) u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u94 Z3219 94),(R Z4120 u76 76)⟩,⟨⟨(R u15 Z732 15),(R (R Z5521 u26 26) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2345,(R (R Z7065 u83 83) u116 116),Z2345,Z2345⟩,Z3437,(R Z4405 u26 26)⟩,⟨⟨(R u92 Z1330 92),Z5853,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2575 113),(R (R (R Z7469 u40 40) u85 85) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3671,Z4600⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4911 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z6639 u40 40) u46 46) u104 104),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z3025 63),(R (R Z7846 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z3973 u72 72) u76 76)⟩,⟨⟨(R u15 Z517 15),(R Z5139 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2203,(R Z6877 u68 68),Z2203,Z2203⟩,(R u127 Z3257 127),Z4158⟩,⟨⟨(R u15 Z762 15),(R Z5547 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2399 u106 106),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3496,Z4456⟩,⟨⟨(R Z1470 u30 30),(R (R Z6018 u68 68) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2706 49),(R Z7609 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3738,Z4648⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4965 u76 76) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1924,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1924,Z1924⟩,(R Z3094 u28 28),(R Z4028 u72 72)⟩,⟨⟨(R Z590 u28 28),(R (R Z5440 u87 87) u120 120),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2247,(R (R Z6931 u70 70) u83 83),Z2247,Z2247⟩,(R u127 Z3296 127),(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5581 u26 26) u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2492,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2492,Z2492⟩,Z3557,(R Z4504 u120 120)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2811 63),(R (R (R Z7750 u40 40) u46 46) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3793,Z4718⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z5015 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z2001 u40 40),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3137 63),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨Z671,(R (R Z5459 u87 87) u96 96),Z671,Z671⟩,⟨Z2274,(R (R (R Z7017 u40 40) u70 70) u104 104),Z2274,Z2274⟩,Z3359,(R Z4374 u26 26)⟩,⟨⟨Z1247,(R Z5717 u96 96),Z1247,Z1247⟩,⟨(R u113 Z2532 113),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3619,(R Z4540 u96 96)⟩,⟨⟨Z1712,(R Z6210 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2921 49),(R Z7788 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854,(R (R Z4747 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4824 u26 26) u72 72),Z35,Z35⟩,⟨Z1821,(R (R Z6602 u40 40) u104 104),Z1821,Z1821⟩,⟨(R u42 Z2982 42),(R (R Z7826 u40 40) u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3885⟩,⟨⟨(R u42 Z463 42),(R (R Z5104 u26 26) u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u42 Z2140 42),(R Z6858 u68 68),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u63 Z3233 63),(R Z4134 u26 26)⟩,⟨⟨(R u79 Z742 79),(R (R Z5532 u26 26) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2378,Z7102,Z2378,Z2378⟩,Z3456,(R Z4413 u26 26)⟩,⟨⟨Z1356,Z5903,Z1356,Z1356⟩,⟨(R u49 Z2608 49),(R (R Z7480 u85 85) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3686,(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4916 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1885,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1885,Z1885⟩,(R u63 Z3036 63),(R Z3978 u72 72)⟩,⟨⟨(R u15 Z531 15),Z5157,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2223,(R (R Z6885 u70 70) u83 83),Z2223,Z2223⟩,(R u63 Z3265 63),Z4172⟩,⟨⟨(R u15 Z766 15),(R Z5553 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7163 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3506,Z4466⟩,⟨⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6036 u70 70) u82 82),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2738 113),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3758,Z4688⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4971 u26 26) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1943,(R (R (R (R Z6724 u40 40) u68 68) u70 70) u104 104),Z1943,Z1943⟩,Z3100,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u15 Z620 15),(R Z5445 u87 87),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2252,(R Z6966 u70 70),Z2252,Z2252⟩,Z3320,(R Z4336 u87 87)⟩,⟨⟨Z935,(R (R Z5585 u26 26) u120 120),Z935,Z935⟩,⟨Z2503,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2503,Z2503⟩,Z3577,(R Z4516 u96 96)⟩,⟨⟨(R (R Z1629 u28 28) u30 30),(R (R Z6142 u40 40) u104 104),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u63 Z2826 63),(R Z7760 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3811,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R Z5020 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z2019,(R (R (R Z6777 u68 68) u83 83) u118 118),Z2019,Z2019⟩,(R u127 Z3154 127),(R Z4088 u76 76)⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z5463 u87 87) u96 96),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z7021 u40 40) u70 70) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3378,(R Z4381 u26 26)⟩,⟨⟨(R Z1259 u26 26),(R (R Z5722 u96 96) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2538 113),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639,(R Z4546 u96 96)⟩,⟨⟨Z1754,(R (R (R Z6266 u40 40) u83 83) u104 104),Z1754,Z1754⟩,⟨(R u113 Z2940 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3862,(R (R Z4753 u72 72) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19143 ok19143)
