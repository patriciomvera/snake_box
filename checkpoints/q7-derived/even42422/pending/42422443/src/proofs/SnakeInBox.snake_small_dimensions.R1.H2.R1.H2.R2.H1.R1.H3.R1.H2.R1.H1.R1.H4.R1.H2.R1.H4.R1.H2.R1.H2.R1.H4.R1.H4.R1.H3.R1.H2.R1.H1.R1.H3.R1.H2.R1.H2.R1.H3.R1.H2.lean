import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s39083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719037) (lf 1044932977064927282) (lf 57349)) (node (lf 778267) (lf 13086851088) (lf 7674692304856976687146) (lf 778267)) (node (lf 1630403) (lf 8855139800492854706200) (lf 1630403) (lf 1630403)) (node (lf 70925010313249) (lf 123159664394326) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 5033517067) (lf 3457297) (lf 1044957723861254236) (lf 5033517067)) (node (lf 127005875364007) (lf 1135001675037114412) (lf 8560226109981379395658) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 954848888547246108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500755017) (lf 1008922871206674508) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161191059) (lf 3309881) (lf 8117477196528920117260) (lf 14161191059)) (node (lf 12684992677) (lf 131954482479180) (lf 12684992677) (lf 12684992677)) (node (lf 8929206034056162730178) (lf 6715398563727063498796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943791) (lf 122604942131212) (lf 16040943791) (lf 16040943791))) (node (node (lf 1515673) (lf 3277149) (lf 9002776810074652622884) (lf 1515673)) (node (lf 31339772715033) (lf 95662343831568) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 138550143057966) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 1004423674189283364) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 909407) (lf 891816086688284732) (lf 1204363)) (node (lf 1318945) (lf 89620398833688) (lf 1044943972181000240) (lf 1318945)) (node (lf 12027664488512367419398) (lf 136349643374616) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 942183) (lf 8265123229802647207990) (lf 942183) (lf 942183))) (node (node (lf 42333143965709) (lf 3440925) (lf 6567779557548658819084) (lf 42333143965709)) (node (lf 57728186064937) (lf 13087719478) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712209) (lf 8043735265026314502172) (lf 1712209) (lf 1712209)) (node (lf 136905372803301) (lf 1135039055815114828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108525670547) (lf 3293511) (lf 9002749779680795328532) (lf 117108525670547)) (node (lf 130853629116558) (lf 1080981571400237142) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832804051) (lf 123156845821996) (lf 14832804051) (lf 14832804051)) (node (lf 16175145169) (lf 1004423672578670604) (lf 16175145169) (lf 16175145169))) (node (node (lf 8043618171440365453450) (lf 3211625) (lf 9002812838871671652388) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 100060390408208) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 12214435894) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130805) (lf 1004423674323501094) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 10000375941) (lf 8658067553) (lf 1004418178912763974) (lf 10000375941)) (node (lf 352291) (lf 981891931620196380) (lf 7674737345251296985138) (lf 352291)) (node (lf 1477237857751474246) (lf 8265123213309972791320) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1990851) (lf 138546787221576) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3211559) (lf 7305676342096147333132) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 16644595832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418129) (lf 95668786282536) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056427) (lf 8265123246295321624660) (lf 2056427) (lf 2056427))) (node (node (lf 10268893331) (lf 3408207) (lf 7674674278363839266836) (lf 10268893331)) (node (lf 32439284424723) (lf 927825091356721168) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 954857684640301100) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315699) (lf 1004411578487455764) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 3252619) (lf 8560181053094384680996) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 131948912115728) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556749) (lf 131953878499386) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615723) (lf 990885382885965866) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 1099000918181838922) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 13087637548) (lf 8560280143281303289912) (lf 8412490009117514285188)) (node (lf 1053955576127045770) (lf 783712102170083356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547813) (lf 1080983764853276744) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398541) (lf 3244337) (lf 6936804511016068513804) (lf 44533509398541)) (node (lf 33538124898341) (lf 116561319460936) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1008898681950765096) (lf 1728595) (lf 1728595)) (node (lf 1135039063198040236) (lf 9298240000213807661152) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1261038683667218452) (lf 3424597) (lf 8117513229723985657876) (lf 1261038683667218452)) (node (lf 93696104730989123407855638) (lf 92364077334544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950549) (lf 8855401020266358947884) (lf 16711950549) (lf 16711950549)) (node (lf 136905641205973) (lf 90164181729316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572181645) (lf 3408255) (lf 1044926379994775590) (lf 121506572181645)) (node (lf 139100906021037) (lf 1008922871206674448) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520916) (lf 15033172044) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 114355585286192) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 16980549821) (lf 1099000916571226162) (lf 155655)) (node (lf 86441664369572614215221262) (lf 116561319460880) (lf 846774590507466800) (lf 86441664369572614215221262)) (node (lf 6778691661) (lf 783709902878392344) (lf 6778691661) (lf 6778691661)) (node (lf 106390194929471084095471648) (lf 131956025983066) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624254603) (lf 3277077) (lf 1099005867393450088) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 878301994572759086) (lf 8560280153176907939914) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 1116978477548503068) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642281) (lf 981902372551442508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161240211) (lf 3522875) (lf 8117504218126684389388) (lf 14161240211)) (node (lf 1433647) (lf 981897981551394894) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 7895990184446622285868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 1004403881369075724) (lf 1974385) (lf 1974385))) (node (node (lf 6107144219) (lf 3408225) (lf 891802890870849572) (lf 6107144219)) (node (lf 1405154423445192728) (lf 12214255632) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733373595) (lf 95662612480046) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 1099000915631702052) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 2105583) (lf 936852082962071612) (lf 1597587)) (node (lf 2214797329) (lf 783715955829489692) (lf 990902974870536240) (lf 2214797329)) (node (lf 127008023109831) (lf 927825091357147160) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 963872580610654266) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3408159) (lf 7453223273088327909388) (lf 80999653353768227677749252)) (node (lf 12416524455) (lf 1335372) (lf 12416524455) (lf 12416524455)) (node (lf 44535523155985) (lf 8265105201110486532124) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117024664621465828) (lf 8265096221399022469198) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 117108525670533) (lf 3490121) (lf 6789167512429386874900) (lf 117108525670533)) (node (lf 62125695688749) (lf 1080983770423492698) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785941) (lf 819749695013699628) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 1099000914021089292) (lf 1990771) (lf 1990771))) (node (node (lf 18143888187405) (lf 3285391) (lf 8117396144929766834212) (lf 18143888187405)) (node (lf 33539064422427) (lf 1008906378532012048) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294605) (lf 119858981978166) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712130745) (lf 1099000915765919782) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 2617368583) (lf 17249050873) (lf 1044957722384859206) (lf 2617368583)) (node (lf 1400995) (lf 1135014318951071772) (lf 9002947954557074407474) (lf 1400995)) (node (lf 58829979623499) (lf 92369446043676) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876069) (lf 1135020364117164104) (lf 1876069) (lf 1876069))) (node (node (lf 5301723147) (lf 3424553) (lf 801717702841729036) (lf 5301723147)) (node (lf 102815948431499) (lf 927848737836482614) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 102265856147496) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943787) (lf 9150666041026793046100) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3539279) (lf 9002839851673342902292) (lf 12282159251)) (node (lf 11289920815357025861650) (lf 756690501989793808) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650887) (lf 1135001672419475500) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867109) (lf 1004417076045676564) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 103914386186389) (lf 3506553) (lf 9002920925262728740900) (lf 103914386186389)) (node (lf 1126003273486450858) (lf 116553870311440) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 105181121531399715726983244) (lf 13825065032) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255266875) (lf 1098971775352168490) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11342651525) (lf 3326211) (lf 1004423677142073424) (lf 11342651525)) (node (lf 30239724216359) (lf 94568939323436) (lf 9002920938456868274236) (lf 30239724216359)) (node (lf 44535388921869) (lf 10469572636) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 1135030259721961544) (lf 6912794663) (lf 6912794663))) (node (node (lf 82209907429036952849072140) (lf 3162419) (lf 8117396131735627300876) (lf 82209907429036952849072140)) (node (lf 26941055082509) (lf 123156241842248) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470512453668972429395) (lf 1008898681950797864) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 138554573095084) (lf 14965792816) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10268893333) (lf 3424599) (lf 9003056024455457079316) (lf 10268893333)) (node (lf 101717107957911) (lf 11543085072) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354475983060) (lf 9150593961442522431532) (lf 136354475983060) (lf 136354475983060)) (node (lf 1135043461982863572) (lf 828752497765449764) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117288054694580748428) (lf 3539327) (lf 7674755353052736733222) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 1117010363385823248) (lf 16980091037) (lf 16980091037)) (node (lf 1135028616763703452) (lf 116562057658446) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 120952655151152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 1056891) (lf 1004413779926663224) (lf 1138821)) (node (lf 1826977) (lf 123158389325840) (lf 936849882931986480) (lf 1826977)) (node (lf 1459221259950292996) (lf 10201137176) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15101304993) (lf 136354475212896) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624369291) (lf 3408153) (lf 6936642381429482881036) (lf 13624369291)) (node (lf 31338833174565) (lf 927848737299611694) (lf 8560280156475442823248) (lf 31338833174565)) (node (lf 113813078204559) (lf 963856087936237596) (lf 113813078204559) (lf 113813078204559)) (node (lf 108807751488355205487820840) (lf 1008926169741606988) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10182728842672787832836) (lf 3195205) (lf 9002956940865608237068) (lf 10182728842672787832836)) (node (lf 91277957943850287122137102) (lf 1080977173353726030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433491) (lf 100067101294636) (lf 7852433491) (lf 7852433491)) (node (lf 13577312605488242360368) (lf 909804096918732812) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10537361547) (lf 3514795) (lf 1044925280483147812) (lf 10537361547)) (node (lf 12416639145) (lf 13825064976) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 1116988373153185838) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926621122665) (lf 1004403883113906214) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483134469) (lf 2056415) (lf 1044938474623066172) (lf 2483134469)) (node (lf 1319069) (lf 13087506460) (lf 1044949469739221040) (lf 1319069)) (node (lf 963883583311200390) (lf 1008889885857775640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876131) (lf 9150666026733141884986) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3522847) (lf 9002749775282748817420) (lf 95118293049483)) (node (lf 15637749925) (lf 14362894422) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192783) (lf 6420241649148895789096) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465768) (lf 9150548944137946316878) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 954846693886673028) (lf 3260747) (lf 936830091722620948) (lf 954846693886673028)) (node (lf 26941055115281) (lf 1117015865977405536) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443416725) (lf 9150404810258172526636) (lf 16443416725) (lf 16443416725)) (node (lf 7718199347) (lf 1004393986301149204) (lf 7718199347) (lf 7718199347))) (node (node (lf 51129505521677) (lf 3457393) (lf 7453331372673524531236) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 1080966172666970128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 138550679928886) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712114409) (lf 1004406082405629994) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4765048839) (lf 17249018097) (lf 1004417079669555274) (lf 4765048839)) (node (lf 10773348923201055662114) (lf 11275624488) (lf 7674692312553558081592) (lf 10773348923201055662114)) (node (lf 12175328513094859710474) (lf 6715389547731715719196) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 958565) (lf 1080980466318344264) (lf 958565) (lf 958565))) (node (node (lf 11745222795) (lf 3326251) (lf 909804095509233676) (lf 11745222795)) (node (lf 8633913991695816810658) (lf 107214866579514) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 101553901350691461298454544) (lf 123156577386536) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980517099) (lf 8855446079352376918102) (lf 16980517099) (lf 16980517099))) (node (node (lf 14429905047) (lf 3342673) (lf 8560181044298291658772) (lf 14429905047)) (node (lf 1089973376620322978) (lf 85766739034128) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 8265069181109560524844) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272316500) (lf 1004423673115541524) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121508719730843) (lf 3391869) (lf 8117513238520078680100) (lf 121508719730843)) (node (lf 1548349) (lf 131948912148496) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 15033172040) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 122607894986800) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 92369178378372) (lf 3178765) (lf 1099000918584492112) (lf 92369178378372)) (node (lf 88859811084653856798556166) (lf 927848737165393964) (lf 7674755370644922777670) (lf 88859811084653856798556166)) (node (lf 6241787981) (lf 117658213859356) (lf 6241787981) (lf 6241787981)) (node (lf 15638257831) (lf 963883575726948428) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3359031) (lf 7748479264659274694668) (lf 3422724115)) (node (lf 11068316684945203691532) (lf 116559171977292) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12470512453668972421138) (lf 8265069178910537269288) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7584211023) (lf 666609717040283660) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780629) (lf 3359067) (lf 7674593222366639472676) (lf 10805780629)) (node (lf 100617327796375) (lf 954857684640038928) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354475983000) (lf 11677532206) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023543) (lf 1004411579561197604) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 107213926793232) (lf 828755793683021866) (lf 8117414157133615890572)) (node (lf 516143) (lf 1080987063388209168) (lf 516143) (lf 516143)) (node (lf 778331) (lf 131955220676686) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 134148203995184) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1138823) (lf 1007727) (lf 990893079467360312) (lf 1138823)) (node (lf 1237135) (lf 774708756306296856) (lf 990895278289027120) (lf 1237135)) (node (lf 47834058006599) (lf 117657945423896) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 138555109113976) (lf 843877) (lf 843877))) (node (node (lf 24740152582155) (lf 3522841) (lf 9002677717688710758412) (lf 24740152582155)) (node (lf 57728185999399) (lf 1008901984982138926) (lf 9003056058540317540434) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 1116978477548535836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807751488355205353373736) (lf 1080987063388209228) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981046450943836164) (lf 3342661) (lf 6789140490831622602772) (lf 10182981046450943836164)) (node (lf 131403384938639) (lf 1008922877850550356) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820693) (lf 113261241024556) (lf 6241820693) (lf 6241820693)) (node (lf 16175194345) (lf 1004417075508805644) (lf 16175194345) (lf 16175194345))) (node (node (lf 14698111123) (lf 3260771) (lf 7453286336677250744356) (lf 14698111123)) (node (lf 136901614297257) (lf 15033171984) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 9150666020136072118318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 936839988334166054) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 303109) (lf 1153058960071049438) (lf 1004413780866187334) (lf 303109)) (node (lf 1843361) (lf 927848736091652124) (lf 1098999263142838320) (lf 1843361)) (node (lf 5436416071) (lf 8043708241229526974488) (lf 5436416071) (lf 5436416071)) (node (lf 1892515) (lf 119852807848008) (lf 1892515) (lf 1892515))) (node (node (lf 94567463469188) (lf 3260709) (lf 8560036924712169029644) (lf 94567463469188)) (node (lf 32438747504683) (lf 16107462768) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843418185) (lf 7822194198753371848744) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960491) (lf 9150593980134220103758) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3457357) (lf 7748434233061047418900) (lf 3691192343)) (node (lf 11215841098488869093392) (lf 783709901133381648) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426781003847) (lf 1008900880974020652) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 1004400583371014164) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 3178869) (lf 8560136017098110894116) (lf 51131384569869)) (node (lf 103916399648923) (lf 116553870278672) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 116560715481146) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 1004413778987139114) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1368199) (lf 2105585) (lf 1004423676739420234) (lf 1368199)) (node (lf 95119098552453) (lf 963877533915988008) (lf 8117477220718175928376) (lf 95119098552453)) (node (lf 120410416439435) (lf 8264916049926136627228) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443580645) (lf 1008923970718318664) (lf 16443580645) (lf 16443580645))) (node (node (lf 13892968591) (lf 3408175) (lf 1044912086343614476) (lf 13892968591)) (node (lf 1417261) (lf 1135014320964337722) (lf 1417261) (lf 1417261)) (node (lf 16107839694) (lf 837761894768394280) (lf 16107839694) (lf 16107839694)) (node (lf 16175112365) (lf 8855446081551400173658) (lf 16175112365) (lf 16175112365))) (node (node (lf 31338296188949) (lf 3277139) (lf 9002920916466635718676) (lf 31338296188949)) (node (lf 1499191) (lf 774711497837576208) (lf 1499191) (lf 1499191)) (node (lf 14430150809) (lf 8855392013067104190508) (lf 14430150809) (lf 14430150809)) (node (lf 136905641320661) (lf 1098959680724262932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914654638221) (lf 3506557) (lf 9003056033251550101540) (lf 103914654638221)) (node (lf 12685107373) (lf 1008919572671741968) (lf 12685107373) (lf 12685107373)) (node (lf 139103322218709) (lf 13825065036) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250203) (lf 122608834625584) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2885787659) (lf 3326221) (lf 1044957723190165586) (lf 2885787659)) (node (lf 127005338443943) (lf 963877534184423468) (lf 9003002008747719229510) (lf 127005338443943)) (node (lf 1695823) (lf 136349911810076) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 1117005965339246668) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570453523) (lf 3522871) (lf 8117459182130410602508) (lf 5570453523)) (node (lf 103915460059277) (lf 119859854393420) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410819158163) (lf 9150539916047970631720) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194343) (lf 747674510333100044) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 3490139) (lf 6936741473815424745508) (lf 12416393365)) (node (lf 1107986675685277846) (lf 1116987273641295888) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 67626206978131) (lf 117659421818926) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130803) (lf 1004417077119418404) (lf 16712130803) (lf 16712130803))) (node (node (lf 516129) (lf 1597456) (lf 1044928579018031146) (lf 516129)) (node (lf 17181409464) (lf 1135039055815114768) (lf 17181409464) (lf 17181409464)) (node (lf 1827035) (lf 131955623329876) (lf 1827035) (lf 1827035)) (node (lf 16980598973) (lf 1004413779524010034) (lf 16980598973) (lf 16980598973)))))) (node (node (node (node (node (lf 90117) (lf 17249050845) (lf 1044957721042681906) (lf 90117)) (node (lf 188431) (lf 113260637044752) (lf 7674755355251759988778) (lf 188431)) (node (lf 1663171) (lf 94568200896536) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695248) (lf 131955757547606) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9597722763) (lf 3490065) (lf 1098999263142862940) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 1135014320024813612) (lf 9002947967751213940810) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 963856087936204828) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500754985) (lf 1080980466318344268) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013723795) (lf 3359035) (lf 8560199054298754662412) (lf 12013723795)) (node (lf 11611185293) (lf 138551552344140) (lf 11611185293) (lf 11611185293)) (node (lf 8043744303020015894674) (lf 783720897994670124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 801717705861644300) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 3342685) (lf 801730896981262372) (lf 1269787)) (node (lf 66524279136297) (lf 1008901980485435408) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 6863008546213539004462) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 1044925280483532836) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 115457138689183988937637950) (lf 1004411581171810364) (lf 1335435)) (node (lf 2214830105) (lf 107212584878104) (lf 1098987168514752560) (lf 2214830105)) (node (lf 12027736546106405347334) (lf 138548666662936) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 942187) (lf 102259682246714) (lf 942187) (lf 942187))) (node (node (lf 42334217707533) (lf 3490077) (lf 6789140486433576091660) (lf 42334217707533)) (node (lf 10920724719606218145828) (lf 12483584058) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535523156041) (lf 8265096193911231774748) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789388457) (lf 1135043453861691468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321931657349) (lf 3342663) (lf 6789149498030877360148) (lf 86321931657349)) (node (lf 1071952929991475342) (lf 1008926174237950042) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443416787) (lf 131952938975276) (lf 16443416787) (lf 16443416787)) (node (lf 17248952529) (lf 1044912086343999500) (lf 17248952529) (lf 17248952529))) (node (node (lf 1286173) (lf 3260777) (lf 6936804524210208047140) (lf 1286173)) (node (lf 1116994424628641944) (lf 100060658843664) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555817037) (lf 113261912113206) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554745) (lf 1044926379995160614) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074117765) (lf 8658034801) (lf 990900776048754758) (lf 11074117765)) (node (lf 417827) (lf 1008895937198424092) (lf 9002902918560800620594) (lf 417827)) (node (lf 1663051) (lf 9298140881439586730008) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 954876376337989704) (lf 1990819) (lf 1990819))) (node (node (lf 1140973575) (lf 3227943) (lf 7674611223571009454092) (lf 1140973575)) (node (lf 102816082665643) (lf 16912769148) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192777) (lf 783718698971414568) (lf 62128917192777) (lf 62128917192777)) (node (lf 1925323) (lf 8855419056655101018196) (lf 1925323) (lf 1925323))) (node (node (lf 10268893319) (lf 3440975) (lf 7748461254658811691028) (lf 10268893319)) (node (lf 11289668611578869858322) (lf 981868287690473488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134471) (lf 981879282807177260) (lf 14430134471) (lf 14430134471)) (node (lf 16309182643) (lf 909808494965243924) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 3375481) (lf 9002902910864219226148) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 136347495497744) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 136351925076026) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615707) (lf 1004423674591936554) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 945870277333106768) (lf 13355901063)) (node (lf 1026913085091496068) (lf 819749701120606252) (lf 7674737350748855124028) (lf 1026913085091496068)) (node (lf 1053962173196812426) (lf 8855220867485170778140) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892455) (lf 1117012562409111624) (lf 1892455) (lf 1892455))) (node (node (lf 10035244966473436872716) (lf 3260721) (lf 7305739392490930634764) (lf 10035244966473436872716)) (node (lf 24741897609229) (lf 117658683621448) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 1080956277062434856) (lf 50033618231379) (lf 50033618231379)) (node (lf 131957100675244) (lf 122605479125012) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 1261038684137005078) (lf 3539285) (lf 8560235087493820203028) (lf 1261038684137005078)) (node (lf 93696104730989123407757334) (lf 1008898681950502928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101239449) (lf 8265123224305089069100) (lf 15101239449) (lf 15101239449)) (node (lf 139104664461525) (lf 90166329212964) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730837) (lf 3441023) (lf 9002812839971183280166) (lf 121508719730837)) (node (lf 139100906021021) (lf 1080980466318344208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1008927827197329564) (lf 16107044940) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889558109) (lf 122609505796144) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 891813887665029176) (lf 155659)) (node (lf 1319067) (lf 117660831105040) (lf 936846584397054000) (lf 1319067)) (node (lf 5704884229) (lf 8855220865286147522584) (lf 5704884229) (lf 5704884229)) (node (lf 12987084341976450596896) (lf 136354072559706) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 11476787339) (lf 3293461) (lf 6051198665889813790732) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 878304193596047406) (lf 9003002010946742485066) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 1134992876326420508) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129453998121) (lf 1008923970718318668) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161436819) (lf 3350935) (lf 8560226075896518934540) (lf 14161436819)) (node (lf 26941189349415) (lf 1008919577168183374) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 8264925065921484406828) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 846753702135431180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107389979) (lf 3440993) (lf 909817289648767012) (lf 6107389979)) (node (lf 1405189058262908968) (lf 12482723856) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138003542139035) (lf 1008901980485648430) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 91265840840742) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 7158066364012550996100) (lf 2105567) (lf 945859282216828988) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 878297595318222876) (lf 1098989367538040880) (lf 6509830169)) (node (lf 118211393151111) (lf 954846689524023320) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 981886979388571706) (lf 1925349) (lf 1925349))) (node (node (lf 81000833945388945089052676) (lf 3440927) (lf 7674584201973245181964) (lf 81000833945388945089052676)) (node (lf 128105521160359) (lf 1597516) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 8265123215508996046876) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150666052579048063144) (lf 9150539936938691559502) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 702645114753925252) (lf 3162443) (lf 9002776801278559600660) (lf 702645114753925252)) (node (lf 26941189333009) (lf 1135026965952036954) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319253) (lf 7822239236948668891180) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 738671709124853780) (lf 7852679251) (lf 7852679251))) (node (node (lf 33537319477269) (lf 3375473) (lf 8560118002699601379364) (lf 33537319477269)) (node (lf 67624059232299) (lf 1080963973643681808) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605909) (lf 123157516910646) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283625) (lf 93464864096298) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764852231) (lf 17249050865) (lf 1098987168514957382) (lf 4764852231)) (node (lf 1466531) (lf 774711505823563816) (lf 9002956961756329164850) (lf 1466531)) (node (lf 58829979639883) (lf 756690504405811228) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852597349) (lf 963886874261880904) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154239495) (lf 3162411) (lf 828739301008605196) (lf 3154239495)) (node (lf 129205167038635) (lf 963877534855512118) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901350691461298487368) (lf 11274879016) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16846250187) (lf 8265123247394833252438) (lf 16846250187) (lf 16846250187))) (node (node (lf 14429642899) (lf 3178833) (lf 7674692292762348781588) (lf 14429642899)) (node (lf 133603213631667) (lf 774704900767711248) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430036119) (lf 7822347323339725979692) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867093) (lf 945837291984273428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230805) (lf 3187075) (lf 8117504231320823922724) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 117653516156944) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105180088500219139439820828) (lf 14227767368) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8255135803) (lf 1099000916034355242) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 92369178378372) (lf 3350935) (lf 1044949469739343952) (lf 92369178378372)) (node (lf 56628003282983) (lf 107213927022636) (lf 8117504244514963456060) (lf 56628003282983)) (node (lf 6241755211) (lf 10469605404) (lf 6241755211) (lf 6241755211)) (node (lf 16040927463) (lf 1135039055815114824) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090458612408334) (lf 3277107) (lf 8560117989505461846028) (lf 10035389090458612408334)) (node (lf 33538393350157) (lf 123158389325896) (lf 33538393350157) (lf 33538393350157)) (node (lf 12470404365078758055954) (lf 1080956277062467624) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1957999) (lf 122608834625599) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 3473751) (lf 6272640672762163413028) (lf 12416393367)) (node (lf 135802102669491) (lf 819749693805658128) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159665344664) (lf 9298167914032467279916) (lf 123159665344664) (lf 123159665344664)) (node (lf 1117027414004498644) (lf 1004403882979688484) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117414157133615939732) (lf 107212852920336) (lf 8117504232420335550502) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 1135024762163740688) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232471708) (lf 117661569302606) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14020102025499227422780) (lf 122610311200816) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 1204357) (lf 1056887) (lf 936849883938816056) (lf 1204357)) (node (lf 1269911) (lf 131952334995472) (lf 990893079265738800) (lf 1269911)) (node (lf 1459221260487163908) (lf 10201169944) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 17248821457) (lf 138553498501216) (lf 17248821457) (lf 17248821457))) (node (node (lf 13624500363) (lf 3424537) (lf 7453151215494289850380) (lf 13624500363)) (node (lf 57727112241189) (lf 954870335063883822) (lf 9003002014245277368400) (lf 57727112241189)) (node (lf 131405532717199) (lf 981870486714155036) (lf 131405532717199) (lf 131405532717199)) (node (lf 108807456308923179341512744) (lf 1080983764853276748) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 8560280119092047478796) (lf 83418980732527781374738436)) (node (lf 91277957943849737030778894) (lf 1135020368882270286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933397) (lf 102266124582956) (lf 5704933397) (lf 5704933397)) (node (lf 13577380161132323012656) (lf 1004413776973873164) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12550643867) (lf 3539297) (lf 1098968476816900132) (lf 12550643867)) (node (lf 12416639129) (lf 14227767312) (lf 12416639129) (lf 12416639129)) (node (lf 138003407790235) (lf 8265069182209072152622) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 891803992060379174) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 106501) (lf 2023663) (lf 1044957721713770556) (lf 106501)) (node (lf 15100813469) (lf 878301993364799516) (lf 1098992666072973360) (lf 15100813469)) (node (lf 1035941177349128326) (lf 1080947480969445400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 113254932774984) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3178789) (lf 6272640659568023879692) (lf 95118293049477)) (node (lf 15637881001) (lf 14631329882) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412305) (lf 94569274638376) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117024664621449384) (lf 8265123242996786741326) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 954848892909928580) (lf 3342667) (lf 945837291111579668) (lf 954848892909928580)) (node (lf 62125695672361) (lf 1135030262339436640) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206549) (lf 9297978762848117375020) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 1004396185324437524) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 3482023) (lf 7674692301558441803812) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 1135009369000722448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 12482838586) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114361) (lf 891806191083634730) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9666409167489918418951) (lf 17249018081) (lf 945866978798223434) (lf 9666409167489918418951)) (node (lf 88255274378863047984037892) (lf 13087604776) (lf 7674737348549831868472) (lf 88255274378863047984037892)) (node (lf 12175328519691929477130) (lf 774704902646890524) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7852564517) (lf 1117009263874179144) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892706443) (lf 3391789) (lf 936825693676109836) (lf 13892706443)) (node (lf 8633859947400709554314) (lf 927848738104918074) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353743) (lf 131952670539816) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175161517) (lf 9150593984532266614870) (lf 16175161517) (lf 16175161517))) (node (node (lf 7896026202252887867526) (lf 3162451) (lf 9002902902068126203924) (lf 7896026202252887867526)) (node (lf 1089971177395601554) (lf 85767007469584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 9150512896649229615148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 1044916484390510612) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88521223348365) (lf 3416479) (lf 9002956954059747770404) (lf 88521223348365)) (node (lf 33539064438813) (lf 136347495530512) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 16107044936) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 103360468844592) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11275534470) (lf 3244301) (lf 990907373118521426) (lf 11275534470)) (node (lf 88859811120682653817520134) (lf 954857689941966892) (lf 8117504250012521594950) (lf 88859811120682653817520134)) (node (lf 5436448781) (lf 119857237147676) (lf 5436448781) (lf 5436448781)) (node (lf 16040911047) (lf 981897974504865868) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 3408183) (lf 8560136003903971360780) (lf 5570207763)) (node (lf 103915460059301) (lf 116561319460940) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410953392339) (lf 8855364989270316662824) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 1004384090159480844) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 3391835) (lf 8560036937906308562980) (lf 10805780629)) (node (lf 135801968418983) (lf 963864884028997648) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354475966616) (lf 11677564974) (lf 136354475966616) (lf 136354475966616)) (node (lf 8121147479) (lf 909817291058266148) (lf 8121147479) (lf 8121147479))) (node (node (lf 270363) (lf 107214061027344) (lf 846770192460939306) (lf 270363)) (node (lf 12685090977) (lf 1117015860944044048) (lf 12685090977) (lf 12685090977)) (node (lf 778327) (lf 136353267253326) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 134155384815664) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1204359) (lf 1007711) (lf 1044936275599810616) (lf 1204359)) (node (lf 1826967) (lf 878296495538143256) (lf 1098981670956531760) (lf 1826967)) (node (lf 56630687899719) (lf 119856968712216) (lf 56630687899719) (lf 56630687899719)) (node (lf 876645) (lf 1080963973643829302) (lf 876645) (lf 876645))) (node (node (lf 42332338626571) (lf 3326235) (lf 6125057699778824273932) (lf 42332338626571)) (node (lf 31339370061861) (lf 1008913530592428078) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 1134992876326453276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803303) (lf 1117015860944044108) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981046451145187332) (lf 3162439) (lf 6936714443421567451156) (lf 10182981046451145187332)) (node (lf 96218677297294) (lf 1080980471888609364) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045589) (lf 116559775957036) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194321) (lf 945832893937762316) (lf 16175194321) (lf 16175194321))) (node (node (lf 12550627467) (lf 3309923) (lf 7674647265562168016932) (lf 12550627467)) (node (lf 136901614297241) (lf 16107044880) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 9298276001523035996206) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259417144) (lf 1004417077253636134) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1155205) (lf 2105473) (lf 936857580520210502) (lf 1155205)) (node (lf 1335331) (lf 954870333855924252) (lf 1099005860212703280) (lf 1335331)) (node (lf 7047028807) (lf 9298086838244058185752) (lf 7047028807) (lf 7047028807)) (node (lf 1990891) (lf 123151745384520) (lf 1990891) (lf 1990891))) (node (node (lf 94568470126730) (lf 3309861) (lf 765688905688498188) (lf 94568470126730)) (node (lf 58827026571307) (lf 16107724912) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388905489) (lf 8264916056523206393896) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255266891) (lf 9298167932724164952142) (lf 8255266891) (lf 8255266891))) (node (node (lf 5838675991) (lf 3490125) (lf 9002812830075578630164) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 10200743952) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 47834326425623) (lf 1080958476085690412) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 1004403881905946644) (lf 16577880275) (lf 16577880275))) (node (node (lf 85835946946058649289785356) (lf 3277173) (lf 9002857874867945439268) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 117653516124176) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057741) (lf 117660227125306) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712016057) (lf 936842187357421610) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1630343) (lf 2105569) (lf 1044946171204460618) (lf 1630343)) (node (lf 125905692598437) (lf 783720904101576748) (lf 8117504242315940200504) (lf 125905692598437)) (node (lf 129206509461643) (lf 9297933718055750565916) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638241445) (lf 1117010363385823304) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837190347636870) (lf 3457327) (lf 1098955282677366796) (lf 927837190347636870)) (node (lf 26941055131685) (lf 13086851144) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430990) (lf 92364077596712) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980517037) (lf 9150593986731289870426) (lf 16980517037) (lf 16980517037))) (node (node (lf 10330428900450345598996) (lf 3293523) (lf 8117504222524730900500) (lf 10330428900450345598996)) (node (lf 31339772796967) (lf 783718697226534928) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950551) (lf 9150539918246993887276) (lf 16711950551) (lf 16711950551)) (node (lf 139104664576213) (lf 1099000914557960212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506840682637) (lf 3539325) (lf 6936741474914936373286) (lf 121506840682637)) (node (lf 12685107357) (lf 1080977167783411728) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 14227767372) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 111057050353712) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 5033271307) (lf 3375377) (lf 1098993765584724050) (lf 5033271307)) (node (lf 100616656707719) (lf 981891932693938220) (lf 9003056051943247773766) (lf 100616656707719)) (node (lf 44535523139655) (lf 138548935098396) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 1135020364117164108) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3178809) (lf 9002902897670079692812) (lf 10134659219)) (node (lf 12684992683) (lf 123156241842252) (lf 12684992683) (lf 12684992683)) (node (lf 133605361377491) (lf 8265123222106065813544) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194319) (lf 1004393985764278284) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458905) (lf 3539291) (lf 7305676355290286866468) (lf 12416458905)) (node (lf 1107986675685179542) (lf 1135001672419213328) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626206978123) (lf 123156980039726) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 945846088077295652) (lf 16712130791) (lf 16712130791))) (node (node (lf 778273) (lf 107214597963792) (lf 1098971775351783466) (lf 778273)) (node (lf 140750106329248) (lf 1135043453861691408) (lf 140750106329248) (lf 140750106329248)) (node (lf 1827031) (lf 136353669906516) (lf 1827031) (lf 1827031)) (node (lf 139105067049149) (lf 936846585403932722) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155653) (lf 17249050813) (lf 1098976173398417458) (lf 155653)) (node (lf 778263) (lf 113262784528400) (lf 8117504234619358806058) (lf 778263)) (node (lf 1728707) (lf 774702703623634968) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600452128) (lf 138552827412566) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10403029131) (lf 3522833) (lf 1099000919389798492) (lf 10403029131)) (node (lf 8486322024707362447522) (lf 11678277678) (lf 8117513259410799607882) (lf 8486322024707362447522)) (node (lf 131405666967755) (lf 981870486714122268) (lf 131405666967755) (lf 131405666967755)) (node (lf 57731273269289) (lf 1117009263874179148) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161207443) (lf 3391803) (lf 9002920912068589207564) (lf 14161207443)) (node (lf 12684992653) (lf 954876383787122766) (lf 12684992653) (lf 12684992653)) (node (lf 8929188018558074372242) (lf 783720898263105580) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 1004400582834143244) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946378259) (lf 3318163) (lf 828752495148138532) (lf 1946378259)) (node (lf 66524279136281) (lf 1080959575597105168) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 819750794793762862) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 1044957720103157796) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 2105595) (lf 909830485197799484) (lf 1597579)) (node (lf 2214830097) (lf 927848735823216664) (lf 936859778536783920) (lf 2214830097)) (node (lf 12027736550504451858438) (lf 963853888912949272) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 876579) (lf 954865381221662778) (lf 876579) (lf 876579))) (node (node (lf 42334217674757) (lf 3522845) (lf 6936714439023520940044) (lf 42334217674757)) (node (lf 101716168335525) (lf 13087752250) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412365) (lf 9298113862040845713436) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899561) (lf 7896161339924160348238) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117108525703317) (lf 3375433) (lf 9002758786880050085908) (lf 117108525703317)) (node (lf 26941189365801) (lf 1008926176385433690) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 136350985551916) (lf 14295916693) (lf 14295916693)) (node (lf 141303419314385) (lf 1044957718492545036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944730714125) (lf 3309929) (lf 7305739405685070168100) (lf 15944730714125)) (node (lf 1531963) (lf 954863182198259728) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 116560447045686) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130793) (lf 1044957720237375526) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074183301) (lf 8658034785) (lf 1004423676470984774) (lf 11074183301)) (node (lf 1351843) (lf 1008913529384468508) (lf 9002920932959310135346) (lf 1351843)) (node (lf 50033081294923) (lf 6346436651858344083484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1597603) (lf 963883575726948424) (lf 1597603) (lf 1597603))) (node (node (lf 3154255887) (lf 3309863) (lf 8560054939110678544396) (lf 3154255887)) (node (lf 96218878664843) (lf 16913031292) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750363153) (lf 8264925063722461151272) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925291) (lf 8855446078252865290324) (lf 1925291) (lf 1925291))) (node (node (lf 12282175639) (lf 3457359) (lf 8117396136133673811988) (lf 12282175639)) (node (lf 11289920815357227327522) (lf 1080947480969019408) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650899) (lf 1008900880974053420) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 1004413777510744084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736230924) (lf 3424633) (lf 7674755351953225105444) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 138546787188752) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 138550948364346) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 1044928579018416170) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1004418179583852624) (lf 13356032135)) (node (lf 1026915284114751620) (lf 878301994438541356) (lf 8560181066288524214332) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 100066027552796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 1135026961187029064) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389081661512728588) (lf 3309873) (lf 7453313345080875483148) (lf 10035389081661512728588)) (node (lf 33538124898317) (lf 117660831105096) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 927833887450169384) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554573144236) (lf 122606552866852) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1261038684137005076) (lf 3359063) (lf 9002956945263654748180) (lf 1261038684137005076)) (node (lf 93696104730988573316399126) (lf 1080956277062172688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711852185) (lf 9298140892434703007788) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040563618513108) (lf 122606552743972) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730829) (lf 3473791) (lf 7674674288259443916838) (lf 121508719730829)) (node (lf 12684992669) (lf 981902372551442448) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976811344028) (lf 16643981388) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329235005) (lf 115455096930352) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 9518673074317735018500) (lf 16980353213) (lf 1004411580903374904) (lf 9518673074317735018500)) (node (lf 1319063) (lf 119859854393360) (lf 1098976173398310960) (lf 1319063)) (node (lf 1459221260487196744) (lf 100065759117336) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 15101305041) (lf 138553095848026) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3326229) (lf 666609713886167052) (lf 13624270987)) (node (lf 1384489) (lf 107214061240366) (lf 8117513262709334491216) (lf 1384489)) (node (lf 131405666967695) (lf 927827290380402716) (lf 131405666967695) (lf 131405666967695)) (node (lf 66527500509225) (lf 1117010363385823308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3547567) (lf 9002947933666353479692) (lf 1220629)) (node (lf 61026184060971) (lf 1008919579315667022) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241820755) (lf 8855220876281263800364) (lf 6241820755) (lf 6241820755)) (node (lf 13577380161132323209296) (lf 891789698409218060) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 85232590957988797898440714) (lf 3473761) (lf 936838887815643172) (lf 85232590957988797898440714)) (node (lf 11511308765289750265880) (lf 589840) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003407855819) (lf 954858784151928878) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 122606686961702) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 2056439) (lf 1004418178241675324) (lf 1089541)) (node (lf 6509830161) (lf 10469269532) (lf 945870276460675120) (lf 6509830161)) (node (lf 127007486173319) (lf 963853888912982040) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990885) (lf 1008908577555447866) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3473695) (lf 8117306059743079727116) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 13826023502) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 9298140883638609985564) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080992019110461608) (lf 8043744299713359953998) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 828743699055116308) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 1080987066810892384) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482325) (lf 7896026213243641315372) (lf 16443482325) (lf 16443482325)) (node (lf 7852679219) (lf 1004392886789505044) (lf 7852679219) (lf 7852679219))) (node (node (lf 51129505521685) (lf 3408241) (lf 9002839860469435924516) (lf 51129505521685)) (node (lf 67623924949019) (lf 102259413696528) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398294557) (lf 131953610063926) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018101) (lf 122606955397162) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2617434119) (lf 17249050849) (lf 1099000917913403462) (lf 2617434119)) (node (lf 55528357437477) (lf 878296496611885096) (lf 9003001997752602951730) (lf 55528357437477)) (node (lf 12175328519692063703115) (lf 6420241642551826022428) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 860261) (lf 981901273039798344) (lf 860261) (lf 860261))) (node (node (lf 5301723143) (lf 3195179) (lf 846753699786522636) (lf 5301723143)) (node (lf 102816082649227) (lf 1008913531129298998) (lf 102816082649227) (lf 102816082649227)) (node (lf 101553310987325458780586000) (lf 11274911784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16846250155) (lf 8855419057754612645974) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159239) (lf 3211601) (lf 9002857866071852417044) (lf 12282159239)) (node (lf 133602945163411) (lf 783712100156669968) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650839) (lf 7896134299634698403884) (lf 16577650839) (lf 16577650839)) (node (lf 112434676557187077582389332) (lf 1004418175557320724) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386186381) (lf 3219847) (lf 8560226089090658467876) (lf 103914386186381)) (node (lf 1126003273486385306) (lf 119852807847952) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890978005) (lf 14362001480) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 122607492284464) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10201645188) (lf 3482023) (lf 1044957723055947856) (lf 10201645188)) (node (lf 56628540203047) (lf 107213927055404) (lf 8560226102284798001212) (lf 56628540203047)) (node (lf 5167996941) (lf 113260167282716) (lf 5167996941) (lf 5167996941)) (node (lf 16577798375) (lf 1135043453861691464) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090458612408332) (lf 3309875) (lf 7305757406889440149516) (lf 10035389090458612408332)) (node (lf 33538124849165) (lf 131954482479176) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469814947858) (lf 1116985074618302504) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7584211051) (lf 122609103093823) (lf 7584211051) (lf 7584211051))) (node (node (lf 1253527) (lf 3490135) (lf 747687701318516772) (lf 1253527)) (node (lf 101717107859607) (lf 94562832187408) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867253227672) (lf 100067235512366) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1135041812513980628) (lf 1004406082002976804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939724) (lf 107213658325008) (lf 8560226090190170095654) (lf 8117414157133615939724)) (node (lf 516155) (lf 1008926169741606928) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 119860592590926) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 127550328922160) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335429) (lf 1056879) (lf 1004417078461595704) (lf 1335429)) (node (lf 1269903) (lf 138551552344080) (lf 1044936275599491120) (lf 1269903)) (node (lf 1459221260487196676) (lf 113259898847256) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 15101206689) (lf 136355548954736) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3473689) (lf 7674512144379207122956) (lf 1155085)) (node (lf 31339370061863) (lf 963877534318641198) (lf 9003056057440805912656) (lf 31339370061863)) (node (lf 131405532684431) (lf 1008892084881031196) (lf 131405532684431) (lf 131405532684431)) (node (lf 108807751456828358694338600) (lf 1117012562409111628) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10182981046451145187346) (lf 3260741) (lf 9003001976861882023948) (lf 10182981046451145187346)) (node (lf 96218744414351) (lf 981901280086278228) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 11543314476) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 936825693676232716) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14698127515) (lf 3162467) (lf 6789203550022498926628) (lf 14698127515)) (node (lf 16711622839) (lf 14362001424) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 9150512897748741242926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621024313) (lf 1004411579695415334) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2483200005) (lf 2023647) (lf 1098981670956818492) (lf 2483200005)) (node (lf 1319065) (lf 107212853280796) (lf 1098993765584617520) (lf 1319065)) (node (lf 1035945575395639430) (lf 1134990677303197720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 116553870311496) (lf 1990887) (lf 1990887))) (node (node (lf 774704907278172292) (lf 3195173) (lf 747674507178983436) (lf 774704907278172292)) (node (lf 1044936279962468516) (lf 15033983072) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843434513) (lf 774711499716657192) (lf 62127843434513) (lf 62127843434513)) (node (lf 1925227) (lf 9150566958536455831630) (lf 1925227) (lf 1925227))) (node (node (lf 954848893111279748) (lf 3391821) (lf 990873288056373268) (lf 954848893111279748)) (node (lf 62125695672337) (lf 1135030264486920288) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269653364884) (lf 94563100852268) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846332147) (lf 81370236190740) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237020685) (lf 3506545) (lf 7748479277853414228004) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 5100863504) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767885) (lf 12482871354) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249018089) (lf 1004411579963850794) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1171591) (lf 2105593) (lf 1004418179181199434) (lf 1171591)) (node (lf 10773348921001831055364) (lf 107213658619944) (lf 8117459206319666413624) (lf 10773348921001831055364)) (node (lf 12175328519692063694858) (lf 774704902915325980) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 827429) (lf 1135023662652096584) (lf 827429) (lf 827429))) (node (node (lf 11745222791) (lf 3522861) (lf 945832893065068556) (lf 11745222791)) (node (lf 8633913990596238000266) (lf 981891933633462330) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131956429430990) (lf 136350717116456) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980467885) (lf 9298167937122211463254) (lf 16980467885) (lf 16980467885))) (node (node (lf 1253401) (lf 3195219) (lf 7674755343157132083220) (lf 1253401)) (node (lf 1089973376418857106) (lf 954848888546885648) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101255893) (lf 9298086849239174463532) (lf 15101255893) (lf 15101255893)) (node (lf 13724936103172250566740) (lf 1044957719029415956) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 103914654638229) (lf 3441021) (lf 8560280132286187012132) (lf 103914654638229)) (node (lf 68723570860061) (lf 138546787221520) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 16643981384) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 122608163455024) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11275534468) (lf 3260685) (lf 1004423677276291154) (lf 11275534468)) (node (lf 100617059377319) (lf 954870334929666092) (lf 9002947965552190685254) (lf 100617059377319)) (node (lf 6241755149) (lf 123155772080156) (lf 6241755149) (lf 6241755149)) (node (lf 16040911015) (lf 1008919572671742028) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422773267) (lf 3424567) (lf 9002857861673805905932) (lf 3422773267)) (node (lf 95119232770189) (lf 117660831105100) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605092925651) (lf 8043735271623384268840) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449731119) (lf 738667311078342668) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 3440987) (lf 765702099828031524) (lf 12416393365)) (node (lf 828762948696850582) (lf 1008900880973791248) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 113261375242286) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1004413778584485924) (lf 8121147447) (lf 8121147447))) (node (node (lf 270359) (lf 286736) (lf 891806189405732906) (lf 270359)) (node (lf 17248526521) (lf 1135030259721961488) (lf 17248526521) (lf 17248526521)) (node (lf 778319) (lf 138552290541646) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 1004411580500721714) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1335431) (lf 974959) (lf 1044957721445335096) (lf 1335431)) (node (lf 1826959) (lf 10939990040) (lf 936857579513495600) (lf 1826959)) (node (lf 47834057990151) (lf 123155503644696) (lf 47834057990151) (lf 47834057990151)) (node (lf 942181) (lf 954863182198439990) (lf 942181) (lf 942181))) (node (node (lf 42332338626565) (lf 3375389) (lf 6272631652368769122316) (lf 42332338626565)) (node (lf 57727649128485) (lf 1080971124630487086) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 7896134290838605381660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789404841) (lf 1135030259721961548) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321931657363) (lf 3211591) (lf 7748371182666264117268) (lf 86321931657363)) (node (lf 130853629149350) (lf 1135023667417153620) (lf 130853629149350) (lf 130853629149350)) (node (lf 7852433429) (lf 117659287601196) (lf 7852433429) (lf 7852433429)) (node (lf 132507192074449) (lf 1004418175020449804) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111115) (lf 3342691) (lf 8117369123332002562084) (lf 14698111115)) (node (lf 12416524441) (lf 16643981328) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956382669815962) (lf 102266795671606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710125199416) (lf 1004418176765280294) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1220741) (lf 8658067577) (lf 1004417079401119814) (lf 1220741)) (node (lf 303139) (lf 963877533110681628) (lf 9002839868166017318962) (lf 303139)) (node (lf 57729796874311) (lf 8043735262827291246616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 131948912148552) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3326245) (lf 6789167508031340363788) (lf 774704907278172292)) (node (lf 90067113590792198824411146) (lf 16643981347) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 8855211866882985787432) (lf 62128917192781) (lf 62128917192781)) (node (lf 7181262891) (lf 8043744303011894837332) (lf 7181262891) (lf 7181262891))) (node (node (lf 5838659603) (lf 3539277) (lf 7305739396888977145876) (lf 5838659603)) (node (lf 11216124826914660876304) (lf 819738698689216528) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12618104422856248672326) (lf 1116987273641525292) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880243) (lf 1004406080929234964) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127537679366701088780) (lf 3309941) (lf 7674737337554715590692) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 119852807815184) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 119859250413626) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360888) (lf 945849386612178986) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 1044957722653294666) (lf 11208351879)) (node (lf 774711505958748292) (lf 878297596391964716) (lf 8560226100085774745656) (lf 774711505958748292)) (node (lf 1053962173398212802) (lf 95667980976156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007269) (lf 1135024762163740744) (lf 2007269) (lf 2007269))) (node (node (lf 26939175854093) (lf 3506479) (lf 7674647252368028483596) (lf 26939175854093)) (node (lf 33538393350187) (lf 113262784528456) (lf 33538393350187) (lf 33538393350187)) (node (lf 131956429430990) (lf 927833887450136616) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980418733) (lf 9150666044325327929434) (lf 16980418733) (lf 16980418733))) (node (node (lf 1261025489527685140) (lf 3342675) (lf 8560226080294565445652) (lf 1261025489527685140)) (node (lf 31339772796951) (lf 11274616848) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101255833) (lf 9298113870836938735660) (lf 15101255833) (lf 15101255833)) (node (lf 139104933028069) (lf 1004393987374891044) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719763613) (lf 3359103) (lf 828753594659766310) (lf 121508719763613)) (node (lf 16980091067) (lf 963886874261880848) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 14362001484) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 122609103093808) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2885804043) (lf 3408145) (lf 1099000918718709842) (lf 2885804043)) (node (lf 127005875314855) (lf 1008900885470511148) (lf 7748569370736682729546) (lf 127005875314855)) (node (lf 43435743043599) (lf 837755297698627612) (lf 43435743043599) (lf 43435743043599)) (node (lf 9076870068535266164902) (lf 963886874261880908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3211577) (lf 7674755338759085572108) (lf 10403094675)) (node (lf 11611234445) (lf 123158389325900) (lf 11611234445) (lf 11611234445)) (node (lf 120410953375891) (lf 8855446054063609479208) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194287) (lf 765688908842614796) (lf 16175194287) (lf 16175194287))) (node (node (lf 1319065) (lf 3178845) (lf 7674611236765148987428) (lf 1319065)) (node (lf 1107986125593821334) (lf 11677319184) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357961242) (lf 131953073193006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 1004418176631062564) (lf 16712130775) (lf 16712130775))) (node (node (lf 221207) (lf 107214866432016) (lf 9002812842170206535722) (lf 221207)) (node (lf 17181409440) (lf 85772107743256) (lf 17181409440) (lf 17181409440)) (node (lf 1827023) (lf 138552693194836) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 1004417078058942514) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 90119) (lf 16980549853) (lf 1098976173398679602) (lf 90119)) (node (lf 778255) (lf 116559171977232) (lf 9003001993354556440618) (lf 778255)) (node (lf 5704884297) (lf 95667712540696) (lf 5704884297) (lf 5704884297)) (node (lf 12987084341976450695200) (lf 123159932829786) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 11476770955) (lf 3178773) (lf 1099005860212703327) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 13087653934) (lf 9002956974950468698186) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 1008892084880998428) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528037642313) (lf 1135023662652096588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013756563) (lf 3506491) (lf 7748569336651822268428) (lf 12013756563)) (node (lf 846771849111306380) (lf 963883583041880142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929206032956583854226) (lf 7822203208151649861676) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040714415) (lf 828739303625916428) (lf 16040714415) (lf 16040714415))) (node (node (lf 3959660571) (lf 3375457) (lf 846766893926055972) (lf 3959660571)) (node (lf 66524279021593) (lf 1116988373152940048) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003542139083) (lf 9297978763947629002798) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 1098968476817285156) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 2105591) (lf 1004413780195098684) (lf 1335443)) (node (lf 6509830173) (lf 878296495806578716) (lf 945866977925742640) (lf 6509830173)) (node (lf 12027736550504854511622) (lf 1080947480969412632) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13060808272824844976162) (lf 1080966172667084858) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 42334217805837) (lf 3359007) (lf 7305649320498383061004) (lf 42334217805837)) (node (lf 11342766245) (lf 1597512) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 8043744272225569259548) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905372803241) (lf 8043735292514105196622) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235077) (lf 3457353) (lf 765693303735009300) (lf 117108257235077)) (node (lf 26941189365777) (lf 1080983768276009050) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206611) (lf 138550008840236) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731804368) (lf 1098955282677751820) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 51129237069845) (lf 3342697) (lf 7674674287159932289060) (lf 51129237069845)) (node (lf 33539064487979) (lf 963870381587218448) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 117659958689846) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 1098969576328912934) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 8657969249) (lf 1044943972181205062) (lf 1105927)) (node (lf 1368227) (lf 1080971123422527516) (lf 8560226096787239862322) (lf 1368227)) (node (lf 58829174317131) (lf 6420223628153316507676) (lf 58829174317131) (lf 58829174317131)) (node (lf 8929278100447367282850) (lf 1008919572671742024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301739535) (lf 3326247) (lf 9002776796880513089548) (lf 5301739535)) (node (lf 129204361732267) (lf 107214598144054) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843385361) (lf 8855220874082240544808) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943819) (lf 9298167936022699835476) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429659287) (lf 3490127) (lf 8560117993903508357140) (lf 14429659287)) (node (lf 11289920813158002606098) (lf 1116976278524854288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430134423) (lf 1080958476085723180) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 936830092729516052) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 3449251) (lf 8117477209723059650596) (lf 86322065875085)) (node (lf 846779546229620890) (lf 113254932774928) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718491165) (lf 622664) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255332411) (lf 1044957720505810986) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11342651527) (lf 3293443) (lf 990906273606893648) (lf 11342651527)) (node (lf 1368103) (lf 878304193461829676) (lf 7748542341442337062972) (lf 1368103)) (node (lf 5436448843) (lf 102265050841116) (lf 5436448843) (lf 5436448843)) (node (lf 7047274535) (lf 1080987063388209224) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750796) (lf 3326257) (lf 7674674273965792755724) (lf 10035389090457605750796)) (node (lf 33538393350181) (lf 119859854393416) (lf 33538393350181) (lf 33538393350181)) (node (lf 50033618214931) (lf 954855485617045544) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554170441900) (lf 122606687084582) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10268893333) (lf 3408215) (lf 9003001981259928535060) (lf 10268893333)) (node (lf 101717107957927) (lf 783720896249823248) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950489) (lf 8855446056262632734764) (lf 16711950489) (lf 16711950489)) (node (lf 1135043461982863588) (lf 1004400584444756004) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6936696433977169445004) (lf 3506559) (lf 8560118003799113007142) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 1008923970718318608) (lf 16980091053) (lf 16980091053)) (node (lf 1135030266232520860) (lf 16912449612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 122609640030256) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 909828286174543928) (lf 1106053)) (node (lf 1319055) (lf 123156241842192) (lf 891813885987192880) (lf 1319055)) (node (lf 1459212463857270788) (lf 102264782405656) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 17248821469) (lf 131956428636256) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476885643) (lf 3375385) (lf 6789068428839538032652) (lf 11476885643)) (node (lf 26940786663461) (lf 107214061273134) (lf 8560235120479169036368) (lf 26940786663461)) (node (lf 131405532717255) (lf 954848888547278876) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205487820872) (lf 1135024762163740748) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46731190542357) (lf 3178821) (lf 8117513225325939146764) (lf 46731190542357)) (node (lf 91277957943850287122169870) (lf 1080977171206242382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 9297942734051098345516) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323209264) (lf 1004411577950584844) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10537361555) (lf 3490145) (lf 945846087204601892) (lf 10537361555)) (node (lf 1405189058262794264) (lf 622608) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 120410684874907) (lf 981880382318805038) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 1004400584578973734) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1409392645) (lf 2056431) (lf 990895278490615868) (lf 1409392645)) (node (lf 10805813401) (lf 10940022812) (lf 990906273405468720) (lf 10805813401)) (node (lf 1035945575865442498) (lf 981868287690899480) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876163) (lf 8265105217603160948794) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136196747268) (lf 3490079) (lf 8560027917512914272268) (lf 81000834017453136196747268)) (node (lf 12416524453) (lf 14228676692) (lf 12416524453) (lf 12416524453)) (node (lf 44535523123217) (lf 9298239962830412316700) (lf 44535523123217) (lf 44535523123217)) (node (lf 1117020816129425576) (lf 8265105228598277226574) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 954848893111279762) (lf 3244363) (lf 846758097833033748) (lf 954848893111279762)) (node (lf 62125695688721) (lf 1080987068958376032) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832803989) (lf 8264961094718503436332) (lf 14832803989) (lf 14832803989)) (node (lf 8255332403) (lf 747678908379611156) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537319477261) (lf 3441009) (lf 7305757420083579682852) (lf 33537319477261)) (node (lf 94902964506261946789871642) (lf 954865381221548048) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605901) (lf 136351656640566) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283577) (lf 1004400584847409194) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4764917767) (lf 2105597) (lf 936859779543466058) (lf 4764917767)) (node (lf 10773096719422698307588) (lf 878297596123529256) (lf 9003056040948131495986) (lf 10773096719422698307588)) (node (lf 12175256455500821782538) (lf 94568469331996) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7047258149) (lf 1008922871206674504) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3244331) (lf 891789696731316236) (lf 5301985295)) (node (lf 129205167055019) (lf 107214866546746) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901283135817486237712) (lf 116559507521576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15772246187) (lf 9150566962934502342742) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429642887) (lf 3244369) (lf 7674737328758622568468) (lf 14429642887)) (node (lf 837769598262853778) (lf 10469212176) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 8043708252224643252268) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681428) (lf 990873288258060308) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121506572230797) (lf 3375485) (lf 9002947946860493013028) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 123151745384464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218715) (lf 14630469704) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 101161445556272) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11275387012) (lf 3457287) (lf 1098992666073096272) (lf 11275387012)) (node (lf 88859811120685952419553314) (lf 927836092177694764) (lf 9002947960054632546364) (lf 88859811120685952419553314)) (node (lf 51132458688525) (lf 116558702215196) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638257863) (lf 954876376337989708) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3326259) (lf 7674692288364302270476) (lf 1204243)) (node (lf 11068316686594672508940) (lf 113262784528460) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12470512453668838203410) (lf 1134999473396219944) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7584211047) (lf 127558314950719) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393367) (lf 3539287) (lf 6789149506826970382372) (lf 12416393367)) (node (lf 135802102669479) (lf 94563100622864) (lf 135802102669479) (lf 135802102669479)) (node (lf 136353804877976) (lf 102266258800686) (lf 136353804877976) (lf 136353804877976)) (node (lf 1135043461982748884) (lf 891802892548751396) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414155484147122316) (lf 94568939094032) (lf 9003001991155533185062) (lf 8117414155484147122316)) (node (lf 516151) (lf 1080983764853276688) (lf 516151) (lf 516151)) (node (lf 794719) (lf 123159127523406) (lf 794719) (lf 794719)) (node (lf 14020102025498824769596) (lf 127558314950704) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 1597573) (lf 1056863) (lf 1004418177973239864) (lf 1597573)) (node (lf 1826971) (lf 878287699444989976) (lf 936852081955274800) (lf 1826971)) (node (lf 1630279) (lf 116558433779736) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 138554572243056) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 15944059559947) (lf 3490073) (lf 7748299120674179547148) (lf 15944059559947)) (node (lf 57727649128487) (lf 981891932828155950) (lf 9003002015344788996178) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 1080949679992700956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807751488355205487591464) (lf 1135026961187029068) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10182981044251920580612) (lf 3293509) (lf 738671705970737172) (lf 10182981044251920580612)) (node (lf 131403384971431) (lf 1008922875703066708) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 11543347244) (lf 7852499029) (lf 7852499029)) (node (lf 13577380161131920359472) (lf 936825694683004940) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12550627475) (lf 3195235) (lf 7305712384087305895972) (lf 12550627475)) (node (lf 101717107875993) (lf 14630469648) (lf 101717107875993) (lf 101717107875993)) (node (lf 8191345281055680184474) (lf 9150593962542034059310) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 1004413778718703654) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 172037) (lf 1958111) (lf 909835982755938374) (lf 172037)) (node (lf 15100813465) (lf 107212853313564) (lf 1044956066809086000) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 7822347312344609701912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 117653516157000) (lf 1892547) (lf 1892547))) (node (node (lf 85771370446980) (lf 3227941) (lf 7674593209172499939340) (lf 85771370446980)) (node (lf 1400875) (lf 16107044899) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 774711499985092648) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960523) (lf 9298140911126400680014) (lf 7449960523) (lf 7449960523))) (node (node (lf 1237015) (lf 3440973) (lf 1098959680723877908) (lf 1237015)) (node (lf 62125695639569) (lf 1117024662070427760) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 954857684640268332) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 122605479002132) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569877) (lf 3539313) (lf 8117414159328276348964) (lf 51131384569877)) (node (lf 103916399648939) (lf 113254932742160) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 113262180548666) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 909820589593149482) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1237127) (lf 17248952545) (lf 990902975072010314) (lf 1237127)) (node (lf 10773348923200854310916) (lf 927848736896958504) (lf 8560181064089500958776) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 8043555121041219354652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908965) (lf 981902372551442504) (lf 1908965) (lf 1908965))) (node (node (lf 13892706439) (lf 3359023) (lf 990868890009862156) (lf 13892706439)) (node (lf 8633913991695749628042) (lf 1008913531397734458) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034097870) (lf 138549740404776) (lf 15034097870) (lf 15034097870)) (node (lf 16980517093) (lf 9150666042126304673878) (lf 16980517093) (lf 16980517093))) (node (node (lf 31337759301653) (lf 3227987) (lf 7748542319452104507412) (lf 31337759301653)) (node (lf 8929061901273685835922) (lf 1116978477548142608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 8265096202707324796972) (lf 16711868629) (lf 16711868629)) (node (lf 139104933028083) (lf 1098959680724000788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121506840682645) (lf 3473789) (lf 9003001990056021557284) (lf 121506840682645)) (node (lf 68723570745373) (lf 963883575726948368) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 16912449608) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 108858027065392) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1138699) (lf 3293453) (lf 1044950569250971730) (lf 1138699)) (node (lf 96218610196615) (lf 963864889196724268) (lf 8117513257211776352326) (lf 96218610196615)) (node (lf 12249052440094493458444) (lf 131951865233436) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781959) (lf 1080977167783411788) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570256915) (lf 3506487) (lf 7674737324360576057356) (lf 5570256915)) (node (lf 11611234469) (lf 119857706909772) (lf 11611234469) (lf 11611234469)) (node (lf 133605361361107) (lf 8855392010868080934952) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194347) (lf 1004392886252634124) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253525) (lf 3473755) (lf 6789167521225479897124) (lf 1253525)) (node (lf 1107986675685277862) (lf 1080958476085461008) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398278219) (lf 116559910174766) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 936838888822538276) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 1335312) (lf 936842186350526506) (lf 270351)) (node (lf 12617973920) (lf 1117024657037197328) (lf 12617973920) (lf 12617973920)) (node (lf 1843423) (lf 123159530176596) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 909824987639660594) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1597575) (lf 974943) (lf 1098979471933562936) (lf 1597575)) (node (lf 999887088542466190) (lf 13087473688) (lf 990900775847247920) (lf 999887088542466190)) (node (lf 12027736550504854519879) (lf 131951596797976) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 876647) (lf 1008906378532192310) (lf 876647) (lf 876647))) (node (node (lf 24740957921293) (lf 3391773) (lf 738667307924226060) (lf 24740957921293)) (node (lf 57728185999397) (lf 12215148598) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 8043708243428550230044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835915945) (lf 1117024657037197388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 3227975) (lf 8117306064141126238228) (lf 117108257235091)) (node (lf 130853629149326) (lf 1008923977362178134) (lf 130853629149326) (lf 130853629149326)) (node (lf 12544308438262509879316) (lf 119858310889516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952553) (lf 990868890211549196) (lf 17248952553) (lf 17248952553))) (node (node (lf 14698373275) (lf 3178857) (lf 8560090981101837107236) (lf 14698373275)) (node (lf 16711622825) (lf 16912449552) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 12214403126) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 990883183862710310) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1351813) (lf 8658067569) (lf 945864779774967878) (lf 1351813)) (node (lf 319523) (lf 981870486713819164) (lf 9002857882564526833714) (lf 319523)) (node (lf 7047094345) (lf 8855401009271242670104) (lf 7047094345) (lf 7047094345)) (node (lf 1925283) (lf 136347495530568) (lf 1925283) (lf 1925283))) (node (node (lf 94568470126724) (lf 3162407) (lf 6936741460621285212172) (lf 94568470126724)) (node (lf 90068884478223274941366282) (lf 16644333688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395921) (lf 9297933724652820332584) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958123) (lf 8265105231896812109908) (lf 1958123) (lf 1958123))) (node (node (lf 5838921751) (lf 3359055) (lf 7453313349478921994260) (lf 5838921751)) (node (lf 1466419) (lf 83567715745808) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 927836086473424940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315731) (lf 891794096455729172) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 3342709) (lf 8117459195324550135844) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 123151745351696) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 123157785346106) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 1004418177033715754) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 1098989367538212938) (lf 13355835527)) (node (lf 1026915284316102818) (lf 11544059948) (lf 9002956965054864048184) (lf 1026915284316102818)) (node (lf 981897982089117834) (lf 783712101901647900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1876133) (lf 1008926169741606984) (lf 1876133) (lf 1876133))) (node (node (lf 26940249612301) (lf 3178801) (lf 9002812825677532119052) (lf 26940249612301)) (node (lf 26941055131661) (lf 116559171977288) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107962577) (lf 954855485617012776) (lf 16107962577) (lf 16107962577)) (node (lf 138554573144292) (lf 9150666047623862812768) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 9002947938064399990804) (lf 10330428900450345598996)) (node (lf 65424767508519) (lf 92363808899088) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711868569) (lf 8265105209906579554348) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028053) (lf 1004396186398179364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386137229) (lf 3383707) (lf 936839987327270950) (lf 103914386137229)) (node (lf 103916399599773) (lf 981901273039798288) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053717661) (lf 14630469708) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298289549712696230074) (lf 114354578513968) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 5033385995) (lf 3440913) (lf 1044956066809110620) (lf 5033385995)) (node (lf 100617059360903) (lf 1008913530458210348) (lf 8117504252211544850506) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 85767007830044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 981901273039798348) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3277113) (lf 7748542315054057996300) (lf 12013707411)) (node (lf 103915460010125) (lf 131952334995532) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605092909203) (lf 95669054717996) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943823) (lf 76972189679628) (lf 16040943823) (lf 16040943823))) (node (node (lf 12416458905) (lf 3244381) (lf 8560054952304818077732) (lf 12416458905)) (node (lf 1515577) (lf 819750793317302288) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 136351119769646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 990882084351082532) (lf 16712130743) (lf 16712130743))) (node (node (lf 221199) (lf 13086818320) (lf 6936804527508742930474) (lf 221199)) (node (lf 17181376672) (lf 702645109854011416) (lf 17181376672) (lf 17181376672)) (node (lf 1843297) (lf 119861129461846) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 1004418177570586674) (lf 141304224719069) (lf 141304224719069)))))))
set_option maxRecDepth 524288 in
private def p39083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc30b53c988024f3a9d1c39b27914e8632f93a2a72710149c9538584924e12322c64527414d461189350a633092c98c52d9848e4b629ffc0a11bc94ff632c8766a7f71bf439353f9821e37ea9fbc15f27eb262c449c9c711254fce14182890cea0c7a9f8c6fd063d4fbe18d80d500d522a64548208a7db00dc20953eba75604629f4c0f327594f9e31a87669193271c464496d932225b247ac9c711e94f9602e821ea7c71d449f0c41327bf245c4de53dd81e24eb29edc52f00e94f6611a83fca7af222c4de53d58cf219c43de53d38da21b5c32353d1833a04ba18cc8390632087a9e7c0650cf610da9e6c0d501a200aa05fc0170c5e02fa9e5c637003e0a1a9e4c77f278f05141bc533b897a4cea90cd135243206cc86b4505880a14124b3c8450be64f04271897112e6277c4e9898712ce181c0fa853ea78b195c35753c3908a16e49d98227132606fc452c90d11494f060c587cb09c615f29dfc7d30791182e2f7860aa77b17ec2fb8568a77719c435753b98df21bdc32353b7828a0dd29dac98b138b271c4e253b38bde089c2dc8606a76319c435553afa2ce144c94b53ad806e045c9d5d35f082514163a18504a7533d6c289907ca46b44dc28992348a0b042c28253a790964c849c88646a74b100c3678646a747010c18180bea74318dc00f8288a73f00fc9cec05900d5234648588d0a73704042835399807a04b400d806aa72f17ec2fb856ca72b016414453938bf217ec28053918cf219d441c434784860d1a9c7c405020214129c6c7d307954c864259320a717213c1fd5389880a14129c3c03d02ee01c287dc4010cde10ca4d5d0fb220a11ec88648d79356235a9c2c6cf01260b529c1c23107ed0996122866104c94e063268694a6ff0c749bec7050e02191a160c24100f20b029bdcbb518fe027c69a537990b60ffa9a9ce151c164d4c70c4ea19d263a842d28e98a6ef1cd439c83cea6eb090404082c0a6e7091417f9368922f261448b53718cc21d9a9b7c0f3006a145497992eb022d222e4c2888aa6db010c12e536b870e1d429b4c04304c94d9e32e88090ecd4d9640593638a5a1da29b0c475036a4be498b935f92322236485888ca6bb18cc31a87dea6b718ac31687dea56319ec95853598cae19c4999535790b608e41fd535590b608e41fe5353907e1f0c2d787eb0e2627444e989aca6a30fa442783fca69f1bcc389534d8bde211c2648608a53702c494d805d00554d2e4748886a6934ccc42488388f6f10042fe85fb086d1e9e3d387b710714d1e04082be858b0b14163846291d3272c47453458c8e1d5c36f5343821614221b0c3ef06c10d3632d80be829300ac0a4834d06f14d0632d82f5008602fa99fc08908bd4cf62fd814f0056063c10f533b899212c45e3533993be235a99bc5ef0c1206f499ac989113f274c44f53338f9e1f3432342618b4e350a05fc24504c102ee05d8011017d0a1e1238286a663022423052b1848e4ac2997c855072a0ffa996c1ff01d14cae379832d0e290c4637982690621126e2fe80d909354ca60448462a64f1f5427b8598931f26444c753258f96062c1d853238fb64c8637b8838a63f17e43ee8838a63b1d7c407531b84720ffa98cc74302160d4a0f8c7330c8e1dec3b541ef83de082c0f853178a3a03c408c53158c9e0952989c66900a21092988c7d310714c3e0f280bca61b217c487530b901a1b92984c29d05b6094a983c62f0c5210ca982c1e30bd14c0e11e82e104ad4c060ec80b490cb21944dd8752a5ff1e240a88378925724ac4e5890ea5fb05c497dc167043d4be632880370a3a105297bc71f0e3220e297ac51501e60462979c65304ad4bc611382090c0e229c4ef8986a5df1cac07984eea5db0464975c8b9111326a4444479f8f3e1eac41c52e982761dcc973c16325cb1e6c971c89713222722970c20f041a0c84419837aa5bf1bf4190413587de04e43ba83630f3623c44ef89c2825f1f442cc4075826a004c097407380ea003c03952dd8d521e9496dc7b510714b5e20192d6a5b319c4155836d00c20a2296bc6cf0126118207ec7db079103ee07e80fb043d4b3647489cb137122fe96688be89371c1c24d52d58bfa1c1c24f529b838e074c058821f01f6091c05b802b038e074c94d52a384964a8a463c5fd093521ae43588c6a5a72314490c98512414b46411871513ba26ae4ef89aa9237272c495485f90be246a967c91b259b272c4cf4939936624e2465c9cb11954b2e48e892ca593051c10f495990ca2562963c001258b199421149a18d2a218e43189a091d72194475491d90c62472460c9cd1181233646089cd11994b0e0bc812aa583272c45f48cf9382233a95fc24504c94af63338694a57708ac2f784bf0c1203b4440c98d0dd326cc440414f8296053c01546e58dd218ac3724149829a052401552b98286050401552b78fa206542cc52b5814611da959c6570e4d4ac60328288a55f0f6c956c23107f94aae48189df139d4aa637984bd108e17c41168609254f2634436c86d13621c4a952c0ff06a51dbe04f80e28ed31dbc3168768a54703fc39c8352a4b311d4236925884a708f4129529fa5464a7c9528e3b09922ed2952c4c3095a39d2951d2a31d322f442628e3ca5472f64950ce67097e2f025ecc4b70976128c5ec529f897212f42538e46a53b017494dc061043d) (ReplayFast.packedGroup 6 0x21faa37d0ab21860b6c869546ba8ca31e470c8de50b8e51aaa36c041016d51ae38b83d113960f641bf839d0722370c6108daf030e088c09c8b9d0142070497988a0a8d3134c6f980c701c9519642d9464a8cf0b0c18f54659c2a1b946f28e1918f220fc2e3871707a208e41ff83d906fe0e741c88dc3184236bc3e2822302721fac97989d4a8c71faca30c8a513b5375625d8dd4a89b1c5c6f2944d1c2a215c25089cb1baa128c6f986fb05661c9aa2fc14506f51c5e38b942390b2508aa2ec059050d516e6e187c51bca516642085bb28594cb699681c0a8af19c41435455845204ec0b154538466177430b5451832a166aa27c67b086924a649489d8a89b12e46ea5445844e5112a24c6f11be550de117812503d150c6a188712a6a7067c3ee859a9277043c0df471792761c5c1f48c78935b0ecc15b831e8e2f335470a94371baa1a2c6f284b907ce34940538711136a220c5ce822501d91c4638b88150e2124ee6f28dd519aa385425c868b1c32512441f8717136a263c49d89ad13764d4c63c944b87ca1b929a9ce151c3220fc25c83d10b8e1fac3df88190f8a4d4c6e1819f07b234940538477080e110c6fd859b0b9a38441138608a8930cdc5ce5447807e098aa22d34d28874cd40e054418cb21abaa1fc47321ad50f604480bca877070499a8608a8731f442cd5407807e501aa1bc33307ce3492a1ac89f112150ce1bf83fea8635084305542f91a621f2a16d40d0c1150ae455806ea85306041ff542783121f0c271857ca84b1284a0e542380e64db49d35421931e26d2442c88501d5507e383831ea83b4ffc076541b8c5218cc3735419931226ec1e883d91b86505e3e287eaa6db060403942ff85fe4db2a0ac9591229504e3e1857ca823031c434540fa7a250363f5940b93762622a04c88101d5501e32d8262a80b26544c35403832a382aa00c869130d4fce11883fe9157015402b821e90cf219c45553c18cae1aaa9d3c23507fd4dbe1048998936f03a43898885910a26da9b0c6fb09394d6600c806aa69f19449f153479352189a9a2c0c701d54cde37d8726a64300fc12e531d8ca2464a98dc5bf27a14c5e068831aa62b12fc6f253098dfa0c72981c90913254c06085874306a94bce4498162a5e3091c9d3529b80824a6a954c65d268927a62f792f093cf168c95449e5848e4fca4b3c77312cd278e11393368c0f211430349e1907e4d3a188c32d062104d61c281348edf08943b749df8be24f023e7c7cf26412776123935893a708f49b749d1806e4d824e6c6bd268d0b1620182c49397215c98d49c7806a4bca4e0c653260526ce11e9314932300ec9804985806e4c5a4bcc8492639243632793088687090c1a1424f847a093a187c3f1061d0afe12082be8c1317bc304436387de0d8a139c23f04e509be11f826e84e308fc138436587de0d92189c3f10625095611e825484a308f412842bd84820af212bc23d04ad0d261218348868b090c1a2457f8be215fa23fc5f508fd226e486889a9213243448448f9921a23e246ac90d11a922664868898910b2434442420993220822451c991114524ee4c8893a928f26444a34929932225e2441c9911105242e4c88928912f264444b418d92160632006c90b0019239e48588e6917b242c45e4879921621e2477c90b11dd219e4c2886690ef261443b495b930a256a029c9b300a526c64d989b0928b26cc4a249279366249a46dc9b311b525864e3896092d3271c4b449bb93a627424b9c9d312e5257e4e9895e926b274c49a490593a62412469c9d311a526564ef899490d3277c434497193be25c24b2c9df12c924fe4ef893e9207277c48148f193be23c24d4c9a9137526064d4898091ff26a447f497f938225fa4a7c9c1129d24be4e0892e91c327044704873938221ca4a6c9cd129923f64e688fc915f272c457485d939621724a9c9cb12a5208e4f28822933b27a4411499b93c2208a4ccc9e71045265e4f18822932b277441146279332189a458c9970c4d22be4ca8626915b267431348ab9336189a104c8af0411229e4568208913722c4104486f91560822434c8a70411063644d818c80a721bc029400d90d20032433c86700192186430800c90bb217400643b587da0ed21d7c3ed075d0ec61f683b087670fb41d9457d8be215f229ec5f30a7914fe2f9853e8a8317cc2a044818bea12029e8c5ef0c0d180e2f786028c0b17bc30253cf8bf24f42097c5f9025d4de611c9378a72b091c9ca53a584924e929cdc40527354da61229368a6db09149b6534d845a4d329bac6bd26e94cfe201933ea6871d0c9a1532988064ca2983c05b260d4c961f69324a663100c99853278bf24c9a95bc5d7256d098e122826284bb091412e425f848a097a24fc5fd093d0b4e12482d285a3092416845958bf21652232c40308c9117e201845e88bb100c22e52a584964a9224cc5fd0931125e2fe8496893b17f424e4501880a1402144c24705110a1612382848517091c14542d584920b521a7c24b069d0d4e12583528a1310142844503880a140a141c247050510d620084348aa717ec2a9435784960d5a1a8c24b06a10d56125835485af092416b4437880210da219c401086510be200842e88631004218446188061182231c40308c5141e20285068b3b17e42ce45998bf216622cbc5f90b2d166e2fc859a8c2f)) (q (ReplayFast.packedGroup 6 0x20ec3888e1526a24d5470894ab13c235fc9ff8dc3050202544db82fd063d0a0670c828121a6500c9a6898d1362379404e87130de20a8c6f942c5973a0a041678c79058a385442c83fd07f2083c7058d2513c60cc41938cd51afe1bf496f82ab0e4d278e63c8b9d1a4a027c14089e29c170b3c70a885907fa08d4610821104160fe49aa8e110bde52ac996898b130e23d4a0e8e0b1afe4ffca264e0b927e0dfc42c82cf07e203141958cd5072236bc09c88690312061c7058dc30fba0f2c19f931906c216743b8881d088620e423f86fb1be55076a5582cf26aa3844996898d0dd25072a33c6fb0e2d4cb6a4d94a4858b31e45ce8281058a349404f833513c702ec86942c5859e4d54708884718f252aca338d7f058a0cdc66a89e3012a4ffc6e181871bca16f49a69445130e4cb41ea82031c3252644278c2107f20dfca3853ffa92e0b0c1fe820b041e52524f1c33719aa519c6bf82cf26aa3844a5589e31b86061c6f280a10b7a51149a683d5130e3864996884f0182031c1fc8df30e0e52e24f1d49713c64fe610783fca65b0b3c9aa8e110bde0fb40c383d510d23864a4c884f18420fe409c83911b5d278ea4b82c307f20c1c152831a858b31e4a338d7f059e4d54708884729560a049ff80951bca16f49a6922f131a1ba407480c103fe031c4f18df309364cb43838e19063e52641628c210ba64fe29ffc28118f24ffc8695467859e4d54708884729560a041979493065e485c42390d328ce06e49a654bb92ca0ece4c3860a8323061c1d9418f831e064401554b985520c821d9c3d5076552de09c8162a96b1ba4453494192e62502140c2cf26aa0a02a24d0d708d643424dbc0c101b251244db428185020b3c38884dea9671e0441c54b1888a2af637a847e91931f5c1e5873d8e7a20e2388c2310ddf21641fe46ed808a4afa1dac86311690a8e06c87070642099c18f82b7108e52ac1678abd0b761f149a6898b130e26244c688c911ea240c4dd86e913621f9c38987112706207437686ef0c960dfca588cd501d60a8c0ff8257076a22cc39688aea9630dfc1338275073a36bc610813906c552be4148320a95b00cc05754ab859e08b49aa8e10a953016c03654a788ea11b491454a18fb60f324f0c84713c2524e04a8abe93c34d4470c823128064d344c689b113c1500e167859f0b4a500c0f654678de64a9a55fc0c50de626da140c281059e4d52140d4a1292633546f28c791c2216f45ce80a1044a0b3c42c83fd07f2083c108823518420e8ca538d7f0dfa4b7c140836f10722afc1988d2528ce51366e194a525770894a4d8ac187aa513255fcac1157e4aec4208e190f9a4f4aa53c32b01da528e374898d0c095286a498cd51bca31e470885bd173a02841678e1509b60cdc423932d25763864a4c8c20a927384426f8de518f216f45ce8225059e2b0455f885928ee0ff41fc8c21041e08441bf83911b5e04e4a4994a31afe1bf496f826704f2528470c86d7266620e43b8836311ee263c30254a390b251dc61082cf07f20e441bf83271a4a528ca52c6db1c31528e6d794a182722104a38549390b251dc61082cf07f20e446d7813906fe0ff4107820b1bca31e42de8b9d0142524c0628d7f293f0aa496f549d85fa02eaa49c3ef0bde089416780e910fe21ec37488f510d226340c3949b0c12370c70c8813271a0cfc1b0532d8b7a4d344c689b10dd2262444f884701424cb419a832f1a4a35fc06c870728ce370c1ea9492a65b089499680e90e260f5c1ea80c1018a1bac6928dc328ce35faa4dc5bf10821822a4cc84f27b1525e161882510520f3410a9466a92b519c41783cca92716fc3e2940ca923061c1d9c7c5076551a62ce93190795516e42b8616a8971b1416850c385d2430a964c5fb259137ee3e2822b28b10b3e5ce8dd5059d1c5e42c8726859f2e74a2d82cf0466512c42b83e51a4a1c5c30b936503ca078c2ed8de51bf6028c886851d21291c5e38b944b10ae51dc61089cb072236bc09c8229059e0f94692837f1bca028ca34545b973a516c708548f924e2632a46c123023a00aaa2dc22d059e0f441f483db28b63862a45c9690a81512e16783e9289551d642d9476a8e308b4a12c60b27ea058aa06c847281a4d3298ac96f1132058a167cb9d059e37566ea8de4859f0b3c98a8e11109a31e4a3a8d25173a027c38b94251c2a08e4a38880d0c2d51c6a3b937918420dfc1c89471027236baa12c2cf262a384463c94751a4a2e7404f8717066a02ec869884d044a51dc9bc8c2106fe0e446d7813925e65092a44c89310fd4c565ce9315059e2e7463c94751a4a027c11283d11bca16f41ee8dc3030e521e0e0889f13121812a42c255290722f448c548181da51fe440860aa8fb1f2c222857ea8f3033c240547587ce0b3aa0cc5bf28e90b3e70c8c79059e3844a0c8d2528f22e72a3dc7dd0b3951e62df8841262a027c11383d10c1226244c6889f0dd207040ff80e4a8ef08d41ce83fea8eb089c2648335013e4d34a22898d03fe1ba407454199c320b3c708941918f151ce36c8646a83316fc420822728324f42a35c77728cb04fc2a0544d8f8a16fc420940c859f513463c87171bca519442b946b1a4a0fac05389cb06fe0e741c88c211b5e04e45ce80bb28e2434c1938d7f0dfa4acc39386e705560b3c18e5471844651a6a3492f3a5e6) (q (ReplayFast.packedGroup 6 0xd4a460c367051121864608860ac232574b07c88d022d58363c494f6ac1718ac31484830866582600c8460ac0f00e412b56058592066c1e355f181f20d24af88256ac07008405e5601851e094aaffc581273557f61a489852bf70f543a955f9907a5422afbc72d2b5d57d601080b8abe7194c3968255068e57c647488b2abdf1cdc3d8876aabcb202418295e4abdb03e439884eeabd755dc4cc55e9900e579e32e876cabcb197436186e6aa931974aa455e38f661daaaf0c3492bbf23bc456407d8a5e21b2006c23f00fa0124006534b81e200dc08b934b068d57764358918abb719bcab155d98906548aaebc0370231573614a95ccabab4b0413855d3803202e2ab8c03b2ae157460098021016d573ea0a84ecab57195cad555cd86160ce2ae5c7930ea157260bb8072ab8f15dc22955c38cca570aae2c85f0845570e21e95c18e161a4aadfc6650d2556f602c95a2ab774b2c22855b98e6e4e22adbc0f3022d56d612a9483082156ce31d82d6ab631ec435455af8f1a1d42ad6c3070d8a0b5aad5c7210d5156a62919388ab4f18cc36f55a58cba1d9431d86deab4700f40bb806cab4304eca7992e3a5c6057aacfc7090d2556763619330ab3719744038764ab3326a43a853dd8a3a4f72ac3c0392b0e0952acbc7bd2b2b1e4c1405593900e4d8aac8c5310ed9563e31d8766ab1b1cdc080852b2711562e007801b026156261da8690ab0f22d44319542ab0b0b1412a558380f202b2ac0c60d09bd55fe3c6876aaafb1b3c04982d6aaf71af422855798aee324a432c865117155de2fa80cf0411551e07895469c8f256c45d4bb7976e2f6472384a9177d55d633d8065051555ce3619328aae301b4ab7c019016d55b603d88bb10ee02baab5c48325ad55a61628256aacf199420f55658b024ca2ab1c5432ac3016c21a555f80f602baaaec72909dd556e39b8764aab3042c3a18356aaaf1b0c36f55558a5e05dc3068572a6d71cb40789555068e23b4474888b13724dac08b555587020e0caa9c11727ae1d429b4c65f06064da2aa8c079015d553e30685ea90e721cc45b5537aa6e0952aa6c6590ed5552e4038768aa931cdc403876caa8f045c97589b2aa8b00d408b92eb04a9550e21d8665270155062a1938eaa7f1cc407c84ecaa7b0404098553b983a306c2d28c22aa73095ca9bc7512a6b26a445c55338c5a004c13155318e5a1d42a97c737273554b601f866104c554ae1f687c5132954a6a418252aa4f0924123831c89ff13fc2a9552590b251da39ec7410e79548e30684d6aa4300d412749e7865e279aa8fc0a1044a0702a8ec75b0ec64df2163c31f06420b1c13c8646aa371dcc3cb54c5841e231a55ec0cf157925ae11680c7298a182a40ac0c712d625944a2898709022054a885519846a0fdaa05c8412815545e0c387c50761513611c944caa2b168c22284a524fd544e1f283fcaa2308b4262860aaa1f0e7ca81550d87ae0ae4a48550b82761dcc29f55098b8e5032a83c8bd1159541632a8412aa0721541ff540d87aa5032a80c60b29fa23e647c8992a9ff089c0c485a72887510c9e854f1870a53c2a7ec38502721dd41b154fb8ee653cc4e4898f12da182c0fa853ea9f30fb43e286f1132953de0a88552a9eb1f0ca1654f38ee61e62a78c13929c553be0848105043d53b63e29458a9d71a2c22054e989e615c2656c5bb0b7a168c65654e78b7616f42da8ca4a9cb00449ac54e3908a50961159424a9c3003c00c80bca9bf0e444e554dd8326087aa6dc5d10c2d536641287d70fb64acc32349e385a61bfc4f151f38e0e036424e5187a30e433417191f2a94b04fca5254d7810e535636282d2976f129425f84b7176d2f4ea6a8bf317ee12f45e954d5a9aa12fc2648e9ea9ab3b7c2608e9a8d670cc404f909e8d63089441f80a1157d049e35886290d65047e08f8127005552d6a5a80e8a8ff08b4a3f80eaa80300ec05a48a18bde04eca00860a8377061c1f68225114206ec06e94d510dd228645094d59126056aa69c2fd0799534632e8766a9571c1ca5554cf8d9a0b52a66c4d90c2d532e3e187eaa99300f403654c7915601b2a62c47f298725144c654c181fe0d3aa05d3d128161fa26cac0c7018a3652a5fc5090a6950b6420942c84ff0c8413b827f074552f69e68320a97310142018596a9570364190541182725042a52c77706c1525e24d93851b85525600d812aa9270354036548ba7fe058aa31c13902c6061c9ff5453a916250a4a4c89b1291513642d8616a86b2094414859b283f08544634e0b87220ffc41388291c155076a3081c091b3241446c540d830e1f14a3181c0a807056ca1a81c4a7ff224c437486d82f201d240cc335099221049a6940d131a2064436532d8c9a104270cd4610fd138561f6890310d20ec409b833f06f1384610a859a9be709d418e831b106637ca705c275064237ce10c837a9bcb0f649ff4dd58586370e06c941e9b5f21e448c4b9d90c62442140c281173935fe119945a9a4b024c1694cd5807a22ac0154c79915601aa610d40b27a1278e36788c68503375414049e18c5618ec3b549b7807e1c4e32f92be859f25cc4c442c5a906104a151c84d28a50a065ce82cf058a4d4438886e5059e08c41fe883b0e2238549c1837f26aa3844140833719aa0e441ce8daf184204e4a38428185b20b3c11883fd1052) (ReplayFast.packedGroup 6 0x13bc0898729036e4d9c81956778e4e1b7a9ebca3f27ae420429793d7210228fc2908f5527ae4204b2e905d0bfa41e4079967708ce548c8365677806e422451f850b2c1e4be29ebc59f147e597482e8c2b0bee17e423593d7024a59966f08c6b0b4e377a9ebd0890a1617ec2fc8f550a6a00dc97c840526862464801888d01e2045a51fc5fb0bf228fc83c84052686595c28193932cbe400c7aa80ef003618d439490890f6e41249eb90810a36597482e96770bfa194423593ad083239ba9ebc5f70bf214742f085e30fc2068c328875327ae261251fc8751e4a17dc2fc966521121cac51f90810bc2178c3f081a303c219442888f55006e5a1408d5665990a28fc8404c858bee17e4b324a3facba41742bb850d2cba41742fc846b1cfd21d6b2e905d0bf221d4790908108de28fcb2f90790aee143473f4a3f947e148c83c4a3f9e4214c4840965d20ba15dc6158095042e50dc285803300f659dc2fd85f90bfa3d540da80f3147e327c0898c85110e106442e9049008e10c2790c8070a5a5a1a61bc8070bee17e429985e090eb422443a9081186e5a6cb2b90790a22597482e969d1f0a194c0188f212d4311b420a4f218062194cb2b90790e5617dc2fc8919122a22f44d482570ea60bb43f08f2120655a76b2b90790e56597482e807b0bee17e432f846d0066194428884151232245443c89a90ea61f842f281a30dda0b64057569b8a5e30deb508f552d3a5a6c61b56a1812a5a7e2fb8211042e17e42f1965903cd5a76b2e846d20b95a6e2fb85f9034606cc2f3880d206521d6844965d20ba01ec23780332d3a5a7c7aa81b5015e21d4444969aad3f00ccb4e965d20ba11bc844807b0ca2145cb44891910f222f405781b92066598c12b8f84ad3b0b6484485fb0bf25a74b4f90790202142431686ed1fdd5a7e84485170ca25a2448789531236597482e846f00f630acb3b85f90e5615dc22784ef2bda03bc80181792d3e412420c8dcead3f086c2fd88350bfa4f24217837b0c6a0d4ab4ed69d1ea93fbe7f78f84ad3b146c0da965d20ba11bc4e892f920062464b46888d20f203cc089569b805e06d428d811aad330c0495f5697882a520cb0356958c761422b07d60f12315a1e2fb85f90bc15a0e2fc85fd01261b3c232567990161792621c80b0bcd30f63f085e69877595c83c4c378a1614bc290852d1eaa41e4844803725f203ccb3c4c2b8bf25a0c2fb8c2b0fc2179c0d185e10a1617ec29785210a5a3d5483c9089006e1944079872b0226222c4de80cdab5e15c2064c0c9019a2172615cc372d0617e46158c43100e42242979657187a144483c4c2bacba417461b96830a5e59dc2fe96571856138c83c4c378bf217f4b2e905d186e310c61d8445186930de7aa965d20ba5a0c2fc85fd100e4224b43851d187a30ae6158445186d5a1e84496830a16148483c80370ca203cc3959686aa7717dc2fc953aad2715dcb48d33f20b95a3e3c68570ad1b17ec2fc9654ad1700e4a948414ad1311d420a4fef85d23fbab43c1172d0b4f5c3a95683a10217dc2fc8c1d1836168c6095681905608441ff567fa6d23e12b3ec5fb0bf23a242d28e8e9bff17ec2fc8dff0b4e31c2132c04504c959eeb2e905cacf34d7c08956778bee17f4b3b84d720d959de2fb85fb0bfa59dc5f38bcb094a2f5ab3bc5fb0bfa59dc25984bf1ce159de2fb85fb0bfa3abc2548e8aaceb211c264934d2843508438a567383ea182ab38c6c50dca0f7416a566f861609c212fcf251056084412f83fcaccf20ac10883fcaccb201c2f056578bf617e4b2b4f298a1614742898f291e3a597e39b9392acaf04042815655880a4d0ab28c65f288d097e12f828d1e0a3bdc14e8f009e43078c2f24f0586024c8212fd6652caa1934782965f2cba243c48c89112ca223a444688bd10c63c84b2b966704bd3c16b3296550c9a10444878919122223a444688bd10c6595cb37825f9de63c14784967104be095477b425f8cbe0abc12f567185b20c041298ef69e0b1e343c98f2910124d9c3b487290e6e1ce42858f1d1e0a03cc1a38385022d59beb2a96650c9a104448888632cae59b62fb85fb0f1a59ae0bb8570acd33c3c9e48efaaccf14bcb2c5665807200dc77b8ef32cc70c04b30c65f0dd9597eb2e96511e425964285852f082600dc779565d8bf217f4b2dc6c308b959662fb85f9101a1782b2ac5fb0bfa10ecb2a56578bf617f4aa196559e1e594e02d8430aca311ac23a8f129a9335246a285a51a85593e42087eeac9b1f740cf83cca94f0c1405d5449a94e5122b25c72f0f8a0d22b24c23507420ffab23c247048a0ad2a27c065289d181e2f785b70e96181c9da8798a623212c9885645973a1a4aad4d4ef2b51590e1d282d4ac830144138563f8ce22302ae3c07b08de571a3d3c7210dbe18cc36086bf0f4e56aab13c2ed2c4d58f6b1e811880a7014c453487181e606d42bb955109de254c438563d89de254c443563b92b623b2b18c4e10b3e58c2b1cc2ed04ad58de406962cac6b06cc97a56338fa21652b18c5950aee11bc73f562f8aee39fab16c6c505f61b9ab15c6c50dc558a63c28646ac4f06cc9768256ac4b1b0c23056238c660a1ab10c6cf08c5587e1da8252ac3b15ccb0a8851107105fe0bf816f043d586e2f081950bd558662f085eb2c2f06542ce56158ae61df42b5561386b2)))) (q (q (ReplayFast.packedGroup 6 0x7b62fb8e3a815705dc41585f70bf620d42b88fc30f79002e23a80330c9a143420a8915130226a448c8879121e254c2fc85fd09de002c0778e7302ee00f42fb85fb2d1e1d3405587e51eea598c81340f789ce186c23a8033019219342868415121e254c96086230c3e025441585f70bf6084410b88350d7a15dc48484ef001203bc07b8fcb2012400c7c4803d02ee15c43de8fc302563ea40f6829304e60edc1ac834e81ef188c273850d08ea00cc064864d082a243c4a9857709de13a409e80ef123601ec2278915130226a448c887901ee1f8e03d85f70bf200f40bb80ab0f1e1e4c7488c2f29c6058423d888f12ca1502055c74d0fc604ac0d180af0156172c17484b3018e51fa07bc62309ce143423a80330192193420a890f12a615dc27780f709d204f4077891b00f6113c48a89811352246443c80950422085c2f6803d02ee59b43a687e30256068c0f680ab0b9612cc063822d0c16261c43496631dc9416615796509f8700f40ba82a9273915f62fd85fd1f524f2482644e789ce40cc83a44e7a0b2186c27380c9210a00cc236864b0a16105448a89a90e5656bc2fb85fb2cd5139e01990852cae41d439580c90c96416403d8fc30a2211b42fd85f90bfa39f473f8e6f082a139c225857d121d28fe4158835147e069a7e1c23d04823e047e190038cbe0bdc3764ca18bf617f433386651f424f24822461b8c363fbc650457d9236114442e88af008e10742be48718bee17e42d688709fdf17dc2fd8fc782ee15aa7c2c6c50dc13286b2f80950422085c2fc8f511e8a07a47a685771f0a14346504f859e8a3d44b2f8f4d0aee11bc41896310bee17e4438c5b91d21186e04a80c90422085c28585311ea23d140f4846f00f6186c32680332d12243c48c8879117a02bc0dc8f3d10e20bec1808f331e6e24347964f55853a3cda792c64f0062095a30dc5311e8a3c944878f51012a084410b81e91eaa202416c865d0a160fac2918f4d0c363ce41db8eef9e660b7c79b461b8aee0b64af68957125e571c30d8eef257e00b4b444f259e4a3d5679e82eb1e6d3c9616c80950422085c0f48f4510e23d42777cf2d18af0ba479b49098aee57b2438c80912a6246c28583eb0a463d342bb95c72bda1af479c83b71e6515f633187b72089099639c80ff06a9044e17b8264819303240898f2510e20b642be8f5504ca3fba2bec57d02263c9401989090a16032462b90812006148c83c80f31f0a105448789191236254c43c84ef2922188c7e395c71ddd3e1648480c90afa044c62b852320f203cc8408f250a16186c30e84ef12ae24bcae3967a90e3242406496912cfe21c47c2865502263c9401989090a16315c840969d2d11315e484852d019121c648480c90a5a5a4cb4d8f550afa044c79280331212142c0648211042e17e484081e92006315c29190792d3a5a2430e965d05ee41744388fc6ad3b044cb4d908120063d547928033123221e4a4880af1f8e01ec777569b921214c4064569392120324b3f96918a623d52b3fc1131e4a242406481b52cfd5a1e1579446ac0f1954b03567f8a5a4202a48d00302263c9401980c9036a554416c82e31f0a1974824c03f257d15f648480c90a4614b483c857d2101044e48480c90bf217f4291852d20f2420408996932091044e089815520db00ec0365049a92241b42fc85fd00b6412420c8deca9232424064852d2102148c83c964b20ba15dca48564b8bf217f499f5491921203242969081200617e471c506d8bf217f48369690a11327144cb506d8192242429690812006148c83c85fb0bf215dc744501d8bee17e440385e6a00711acb3d4eefad06417261ec0510cd2108a064c0c92cba4174233906d185717f42fb84d69213044c0aa81a78bee17ec2b540c9a11203242858c2a8193032448481a7203924260898155105617dc2fd883506fe0bfe3de8570834f00e47c280331e4a20ac10882af05fe0ff2064d0890ca2105448a89a9034e1cac3a881132112069c064810d09c205543c69397121214d24bad3b50f3524262fb872b0ca2105448a89a912322234437c5f925ea1d4c0d18c3c8193069c064811302aa3d54437878d0afa5a14840486fa112069c39580c90ca2105448a89a90e9a15f47aa87e1210217dc2fc852f0bc115f62bb967a834f03248448651082a24544d4890f11d224640898eef0bf617b42fc9079080a4d0c801800d20663d52006c72d111a19444c280f10ea61d4411181892c960d241a385b30afa0f5409c897512f623d4484889b29fa0034a4840c9a112194420a891513522464446890f11d2044c77785fb0bf259fc83c84052686400c121872d2d0e42048198f55130a03c43a88223034e0d1c06485bf0ea503262fb85fb0bda17e42fe8ecb1d6604fca8580c912d221bab43d089122a26a448c888d0ca25a1c3f085210bf617e42029343200617dcb2b85e51eaa068c4c25687a11217ec2fc84052686400c3968752ad0b14bc9cb567fa112194420a872b122a26a408980cd82aa17dc2fd80cca7af5a3c3a650338a4a595a61dc05b0f6d30ae28e851118763d5251fc1790f7a4ef243ac5fb0bfa594a089d3d7147e142c43a8f252cba4174298852d1eaa420401b846b0226105432a967e822728fc9eb852320f2597482e852d210215dc2988f55006e03cc61585650a16243c48c8953111a) (q (ReplayFast.packedGroup 6 0x30f20f6c6670cca198c10d883506f23d540558f5b1f2a07b401a900283db199c3328f5b1f2a086c41a83790cc607b4801c4691fdf0a9c9ca4f5b8cc630ea0f6c6631876199c3328f3d053e186412a88bb122e3d547ad821b106a0de433386651f2a198c41b821d00b20a2c18f968303da186441585f70bf620d433f85710ad61ef4285852d194211ac20a4f5b8156086c41a83790cca199c331882b0cfe055443a8f951fea4e5414682a708d2551c28593bd0f7a597c28990409eab05dc2fb85fb1eaa14c42b54f558cfe20ac2fb85fb106a0bfa79ec5fb0bfa40349e48f909e7317ec2fe966890d7002c06485fb0bfa21ac33386652cd2032443586670cca198c45880ff00823ce479e8831042e0f34a6083671ea93ce606486670cca198c79c8f5598763e52435c8b101fe002c41b821d10d60d9c95294c10c6a05e47aa83b7063e0a2c007812b03be097a7aac8b106ce53040058831042e0f3479c825e9ea30aa49ca4f3986ce4a9431d82fd1ea921ae4588179019221ac32788b101fe0994418882b042e3d447718041025607840ef880f1eb60b6417e8f39079a0d5431d862d0dbe1c2434989a7117a09427adc8b11dc609947ad80ff106220ac10b8041025607840ef83cd101e0d547c6c63b0c5a1b9a7adc00b29ae097a792c0392b0921ae458968d04ca30f400580c91dee3e247be864b0e5621ac2348f250d8a3d5604382d5076e599a234c5fb0bfa11a2792c5f92ae63dd47af86bd0482192cb468f7d0e56010407f88ad11a23c9479ec1df25853c967af85f92ae63dd441882171eda0f34a6083671eba3d9461bc24105ba0c2c4e6486b8bf255cc7ba8831042e0c1417e8f65079a3d7ca6082410d7a0d641b38f5d0cce0a5c18588ad10d609ba132c8b1187a002c0648831042e17e46f68f251efa3bdcab98c371eea3e04326846b0a1a1034487895312123d9c132873925463cf47aa8f5b060a534a7adc8310422085ca6b83cd265e4d9a7aad2a306ce3d4641b821d06413cf64588739105608441fd865d10125642799c7b31e653ce614e82931f193c96792878d1162002c06485f904be55cc79c829d053e30dc7f585f92ae61ecc6f685f9202e40442988f3b8a1a11acb174f398072193c12a88bb116a245c43184110d2a07b461b846b19413cce0bc8f329e4b3c944584f338a624e5a792c5f70bf614c42b44ded8a56595a458cc3d001603247798f2d0fc622c432787e3007237b44888863123222f432e8f551e66243479b4ded8bf255cc7a28411082611ac2858c851ea122c67ad800b1de6032461e8f2d0c9e00e4458862d1bda3cec2094ded8a1614449c98f4c91633cb401c8f5b1e4a17e4ab98f450c9e08f405585fb20061044209846b0a1614447a88f4d2cb210149a185031e7a3ce407784471162578443183a71fdd111e2fc85fd0892111c6f650038bf255cc7a2864f047a02ac4878911115e218c35e8fef9eaa3cca7e5c64f053a57027aac64f01561b1417e8f552b3e1b8a79dc919117a3d5412a4f318bf217f404484649e4b17ec2fc872b0e5a3d34b2a8f389dc7002c12f4e6590be4c4a6d7c1772d0932761a983ce987b002c9b4825e947f148cb2f499d8a4e597a4cbc8a5133925be39587508fc721d421d8f408017597400541b189aa3d22005c00b0fc606c24b6c3d107f925261768f248fc714bc61b8a3e8f2300c432782e9053a094a3c7c52f1fdd1d3623d8c3c8d6f10546d780ae8c4b193c129453d8c9a14f230dc1e30bee17e429996788c031dd44ca457b8d8a0b5229ec41109cf10ec21f8875207911f6294965688d3199c3328f5d27923dc2229c7390a6657a220ec43b082506c60058f45083a06c404a969f00660324326846d087610444888863015617dc2fe852d1eb6114c347870909b5114e3c687931e7610f62fb85fb084b06042b841b181923d24234847b087a17f4719400b8192186c0058f450362107643a8f4083633d6c7a885170c9600ccb44890f123611bc03d80950422085c0f4842508a61aec35b86250c46113c2fd85f9087611f42738e570a2e192c0199689121e10740d8885c89cf3d6c7a8851708de17e427085351cfd06c609e85170c9600ccb448915130226a477185fb0bda17e47a6840526863ce407a81b10ee61d420d8c53f12de25a444d8997036218042e544258156145c32580332d1224544d4890f10be3b8c2fd85ed0bf215dc2bd8f4d080a4d0c79c82430e5a54c43c78791115e1adc225899912da109429e853f0876013c21144258bee17ec2fe8eaf0b4e3272055c5fb0bfa199c3328f3127923d02005c4e70c360324819864d006611d400580ab20aa4184286872b082a243c0f688af047a09047ba90031f7107b62fd85fd0cce19947cb93c9207102ae23a803301921934055847500661434ae3892b082902ae064864d206617dc2fd907d0a2e05dc43a841520822444431857101561e347ce9543052e3f9a005c4e70c3611d401980c90c9a40cc005907d0a2e10544878919122a21e44d4898110ea410421d81ed00a202ac7ce41eda06621d4820885f20aa01ec83e86250c46187c418882b0bf2217421292c501de04f422587e31efa598c407902d0fca399207bc94908fd002e30d80f720c2139c23a8033019219342868415122a26a431185f70bf605dc0058875207210ec0f685a527ad) (ReplayFast.packedGroup 6 0x3e74327823d00a602ac3428fa90afa1cac0aa8627087611a49f184130f1a243cb428953115e3e8435a8f311f2e21ac4848f8e8c4f1a147d4867f05f230f47ae864f0c4e014a342c67f05f222c461e8f5d0c9e014c7998f91053e10ec23495848afb19fc17c88b100163bec61e8f5d0c9e014c7d4857d0c4f3e4414f87932b0d15f60bc8c1702f214bc60d8fa085f3014c17f857d0c9a10ec9d682f91f521a1417f8053087619fc234864d08262444431821b106a05549cb878d0f66550c7c8837b0702369217cc68505fe014c21d867f08d2193420989151352189c7ce857d0e564eb43a8815505f11a1617f8053087619fc234864d082624544d48919111a189c7ce86851f4214b47d4872b0bee21ba342c0530876189c7ce86850fc717e42bb846b1c711a16b2e8f968c4f0bfc029867f0c9a11a421d85fb0bf210149a18f8f0afa17dc31385231f521cb49d681ed27c5189e2fd85f70ad2597c9c9878d1f521ca49f1457d8bf617e407980f11f3a59547c744e5855e01c2234c037007230f47ae44479056084402c82a906ce230431a835107fa0d9c10e857c85ff142c223965f08d2193c02985f70bf6144c2729017053e0bfa30dc4a719e113962fb85fb0f6606042b6444788d200d4327823d0a16043402980ab0bee17ec2fc85fd0a3a10ec9d48fa9080a4d0c2819393201203bc010801b0c6a1ca431d846520c2111c1a3835905120a3417fc2ff2b0d111e47688eb122e189c223841088d311a4272851d1f111396285810d0bf617e4272851d27523ea415285032a664e4a272c50b021a086c2fd88350bf214749d48fa9080a4d0c9c983790c6a3fba234c5130a16597c7be86831f39112e33095e285ff1e342b442f98f1a4e5a0f6c78d02aa15c2029c87500a630ac81e405390ea186c8118fd90e1620ac250867f106e1c9c7ca81ed00a618cc05586831ee2193c17c829d05ce3ce4798903905fe11a445842ff847a17ec2fc85fd1bda0bfc6f88e031c12094422584e52a0d186e43a8fd90e1620ac250867f106e1c9c0f680530c6617e4342800b11623ce46f6861b1e620bfc82290390aee3822342c87503da3e543418f711056128433f88370e4e3f64234c03508d115f61db89e488d31c2c05585f70bfa37c470784ab1f850be60f680530c6a19fc327800b05f200d4b13850b2cbe144c17f42f98bf617e407780f30a120bfa0f6c0530c6e15f417c887503d90be62fd85f90e561cb417f934308d107b60f68f71047a3e5402c857d0c96014c31c86370c6602ac33f86850fc6002c45890031e7200f47989039115e1af47da8087005603bc07f8fd905f211a23f1c57d105620d433f87e32b2e3cf23f1c1ed1ee215f401a864b1fb20a7412a88b9135210f43c6851d0ea11a16459864b20060d7601c825483db3e540298629054e511a029c82b106a19fc61d8f9500a611a46508f3d06ba3dc434181ec86bb014c2348ca11e7a0a7c327968d05fe30ec33f803904aa22ec48b835d1e72002c061965d20710d7601c864f187617dc2fc85fd06ba4cfc81c846709ae40f21aec05308d25a3417f8c3b1f2a016420a84110a26568c3f141a98a2a1d42061c5132d41014e61d8f9500b21a140558837043a086c2f6883504860cfc7738f3d06f20a24145828d054e3dc47ec831f0c9e5a0c81c8eeb0afa4204078803504aa22cc45d88e910ee28fc17f8731115e0d1c1a482f906ba3ce4174807b10ba111c05780ad030e06a4061805285f30cfc121808720f20be44748243115e0d2435a9642a1033e541538f710c9e3f64146833f048602ac33f800b11623ce46f6808705fe1cc483c81df05f2500283cc0871062085c81183cb05ce094445988af0d6a0bf416a4eeb9e7a20ac41a867f0e8e565a773cc3b1f2a3d447758ee71ee13bae77580f106b23e5415480590bf617e432780351fb20a7412a95f3116622ec2be88e9111641e4394873105fe597c284850b0026045c0aa807099e733f42558cf2a0070a747ec4fc38c9e0a747e583b504a93bae7ca867f1f8622c2650cc3b20051a0e153952c88d317ec2fe8ca08157199433386830156142c28e85130afa597c17f40ab8156199433384690afa1ecc775507986b20d9c7fa80f1068d3bae21e80aa88d31a0c01b86650cce02ac33185fb0bfa1a04234842f1dcf3e540c082af273d1a162fd85fd1dd64f2477346818c32188434046838cca199c05586190c4219fc61e88b108d240cc799803905fe15f428886818d024f8c209868329091a0630c86210d021a14a9b505daa6a095260dc831105617dc2fc953b183a306c40785a703be2ff2801cf95055201644604f5b806a045a7aac1e10bc532867fa93c91f1d0bfe2fd85fd1f3a4f2482041edab2e15f2055c82b0bee17ec41a867f20060bfc80181ed2d1a199443a90411eaa02ac2898f5b01e6186431085f70bf6417445988bb12a6222c48b84ef023210542d8856b0a5a328282ed68d0cca21d482e9040a0eb0a7c12a505d8a263d6c07986670cca21d47ca80590c3217dc2fd85710ad61d843af852d1942417408c81b7036a408c79c803b26e601c4234828d04a9417630c8621110e22244a9891509de10542d185af1c25400e0f6968d0cca21d48208f550156144c7ad80f30c3217dc2fe8155022e222448a841309ae139a7adcf5b006a11a27adc67f006e))) (q (ReplayFast.packedGroup 6 0x4b960cf83ce850f01941434cf399e6338a663c0612c912ade3ba92e529211cbe2528bd08d770dfc41486eb05022adc7078df128ee0e442f7822d108a031c60f8dad12d6182c66383ef02721dd44c5898711ea21a44ca94fd06c203d435d872e8c0f1dd43034cc78502383c6f88845045a12cc24094c30c152e160cf819507d52d966638b65064a2e12663c3270662331ab41c0630a9610d21dcc3b906a959fe5cd83271af959ee38384d4acf31dd409c936ea5b34b6410f566d908a59a6115860aabbb57744844cb1839a02d25b3ccb1065a0cdc5b355af808256baa9dc2b32a75599e09c9424919b2334138565f918a248498956598d0e0a02b2bc70709b159261b6828899632d641978cb0ac8b01942194d019a020cbc5b55533802254cab21d5c716d9523ea47860aac6b0ef416a472f8e5e19a41d695e0ac63078c03a562fa7ee182ab13c4190a8157ce1ee8354abe303ec09555cb8bbe02eaae3c32f1a05570667f832f16d156be0ef9603025556a60f280baab3f53bc284497592ea182aacbc27506f5564624292d6ab0f14b42b955858eea1e6aabbc05b21f54ed69da860aaabb210c3ba95498e1a1e6caa3c9c5135d55064c689b10e1954ee3dd8126aa6f021c05c5533803201b2a97d35509b5545e01d80b8aa271cb49a7550b82765092a83c05b086553feb228410a9ef03c461a54f580320b4aa6dc08f05a5536618b82d0a537091c94d54d78e6257c251fca3f2b510b1e9be82c6a9a720bca6c48a18456228213fc0d504fd2afe1978abea90308a4a4041498c820522a60c64b2b951a0601c8680818700dc06154bb8062589a303c83d0c0d52de2d294f4902b12bc40a54b1806a551a4b5c4b312d5526e3269586a92308a4a5b46b189821ac2a38c4c528e13ea63358fa89f2313147c84ee78caa3b9aa42c03504a951f601996a0921319344845447805e58d2a13c0332d1150661f89576a80f033ca5853eb831651f29f2c3d728314f8e2d6942686230fc418853738caa4dca9ebc5272a9149ee156927a84f721641ff414d829a09ea790c7891e4121c62e1887089ff1e0427f53c987aa545a9d4c5252a814e7e11994da939b089ca4d49c78482273211ec23d138d0d3601f834ca73b0bf4a6b5397821a30f295bc52b2a5d3e962fc92b685f30be47d2537380721042900c2e705b64802525c32b064e292a9a1c015002e4ee2976c58108c54b0e01e817702614a8e02d9386a52b193401c9074a4f719643d893baa10b19ac3368838a10308c4a8950098baa40221b0c77506c135fe2e88d7ea0f3021c041831ea0671824a618480a01313cc7f750038042004c0ed80b6869b0ac41a64fef832a16627f5c6370c5e1aa27dac213041a07a27d4c6bf0cae191a7d0c2b300e53e5e339843297b3017c10f4bc797b22f1c5e784af1ce92f1e26284ab178d3e567ca84c5098612dc5e84f959f2a2fc425c8bce9f2b131c25d8e9884f709ec1bd4f91897e132471e4f81855e01ca7b6c43b087e46f27b5cf6b087610e494a4f6ba4f610fc93a4f3d96d234642598d209e730ac4a034143a7220a240a193e49e671cf41aa4f31848e100433d93329e43148ca7b4f1d92fe255a782c6ff0c8d3bee30b820b041e166c41788c69dd702442c484629dcf00e4b4b4e09810e0b52701c8552c9137b611883fa935b060c10a89ac99e3089c0df4ca1844e0702621c84529e530ee1528f04986b1cb41a34c1b908a08aca5d950a921310ec9f6486b8bee17ec2fc8c91194e168c65446278b4a30d22bec2fd0171111e39c8766887b00d4976825484cb014c33f864d0876111c313843d0afa099414f886b1eda3bdc005802f03660bfc07993ea84cb0be4341857d0c4e111c029843b0cfe0994029843b0c9a0bfc01b80f30826246444688bd04aa3db44848ef68afb19fc61d886b1836189c22380530876193417f803701e6104c48c888d117a09542be4c3b8bee17ec45885311f8d306e17c8683087a0a7c313844700a610ec326867f1dee002c01782ff01e6104c48c888d0afb04642fb85f90346310c2be443d8fc610f22becef7036a3e0221ec2f90afa10f414e8fd093cb0edc1bc443d888e014c21d864d0cfe10f401c89e51e12002c17f8413123222f43c88fd093cb10f401c80530876193433f8f3311620bfcac2443d888e0be421e86831ded10f617c843d0af924260d98118887b014c21d80ab0c9a19fc005802f05fe104c48888630d2a1e3421e486b8d060be2313c44700a610ec3268a3f05f219fc78e800b005e0bfc2098919117a189c3c88fe68c4f1a0c7be444780a628fc223862705fe00dc4358fe708761934209891110c602ac2fb85fd05421a4cae1870910df1354832486b888e28fc80b87e38f6610f2313c43b0cfe0992223c053087619fc132805308764da422386271e423e02313c5f92ae61f8c7ba44478bf255cc9b48627006e014c21d864d05fe104c48c888d121e254c07982f9053a0a7c08c81a3203a3f747f58fd11212111c7e64627806e014c21d864d05fe104c4888863123222f4446890f12a602ac34a878d0bf255cc079811904aa068c7ba901d1f02189c2bb955d26cd1a1642294fe8c4f3e040db8f6c8afb1a0c7b54469854e01ba17cc0530cfe0be445890331f3a11a42be843b04c915f62888fa888d319fc17c88b100163bec61e8f5d2066) (q (ReplayFast.packedGroup 6 0x2e3499a822326aa0f44a01810f17261bec5c885552dca2e5260dc96102c220a460d8711255e4d441e88b8b173e2e3c59d8dfb1731306e70a8d8512c231340b08b3b0d461bec4178b8f18364cd636b8b9e983720f45c88b99169e08ac2dd89cd014e0f5ca0689872d0a4cd45c5893f033e043c55e8b930886167427084f318362e52a01c0a70446171ca0152e3a5c61e6270ac96116d1360e0c387c51c291a8e3518d829b2b0e44a788b889b0f1dd4a954d8592c2058437e8b7c9acf1bec26b496192c20c9c0b086fb0dfa359c6ba84a91ae5360e32e8b6a9acf258419381610dfa301c6b3822912c20c9c62681610df61bf46ba8d7b1ae6031ca6f89cb014603946b6837f291252426b3c22912c20c9c0b08c4d0d461bec37e865d0dae2dac6b38d911b2a366c05185bb01ca210444093d09acf08a419386fb0dfa359c69f8987108a17bc37e88290dd61c44957935104620f441ff83911b061dd46b7952b1b01360e6c18d8729da36126b3c84518ba35d404f96ea9a7f21143054c538142314a4b0c1610df6258468c84a91a2d34c625784bb1a7d25866018d67018a31340b086fb10521bac11489611a3234842fa94df139634441bf839f05021dd4a48888f112a1ba40728d31189e4abc9a88d131a4e20f4a95550b911e52424b0cd67018a31340b0882912c208c41ff950f0722531eb62828092c31a8c37d8c4f12c20a0442296af1a63028468b4961989e17fc314883316d6543c69887470ec208342b58d271a3634b44e685bf2a0e25844c554a38042460600d80daa17b528c0724d6782c21bf467f4d318eba2daa680cb81064a2d7a626cc4d02c21bf45a34c4d82c21bf459e4b47968e0cc41928b7c968f2d741938cc096833084b274b3d96d232cc1958cfe895b2d2c1958c4c82cb2dec1958d0e82c312b4414816128ee05920b0c161095a307a59cc3dd0dc912b669883350652197432b96a116d620a4a3b81610cbe1bac5a38b3f16721c1c6808b412d3612b459e4d3190525a84a3b8161180512b62568b829a5f31dc0878df89a5b313c0878d1a9a575704694c329066a2df2680c39104ea0ad25edc3950f791cbe3978bda9753460416f90b093cb2fc41988d668e1b31940878da48d77211ca85416182c2348cb3f86bb26aa1c1c38646bb82c2055432f86570cba20a45bf8b6b1a462ea435d83f9056a0ffca63820d13ca5a6c5d246bb82c2348cb3f8b7f0cae058432e8b6b0c921c1c94f86bb17352ea63168b7f02aa20a44198391029a0fe41ff806d041a004c1bc95f30dc92e9e885879322192e965d290a305b642f25d2c2e905be45da5c3ce0f29e236b2386c70d0dc92e0e343955c82c305845bfc15500e5058632b865d02c20a045b5c82910660e7c3de479d86520cd45c3416182c22ea2386c80d2d3d058631486570cbe2dac9bc839106fe1bac5bf870702c2131c2568b9082c31a1c421870d2a9226bc3ba8773112627140b0879d0a3a2e0c19a8ba70aaa2e925c1cd2b0aaa34b25bfc68726aa4de41bf86eb16fe1dd4aa484a1261651325bfcd0106520cd45bf4b6badc22dacb218707253e2e0c19a8d39174353c46944b83974253c45df4b6badc21e340aa94c70dd61a1c5b58d2f04ce2e0c15a870706fe541c26e929f2dce442c1748d30adc320a43758391056a0ffc13a822117065b24b21d64306520cd45c056c989865b225c1cb83066a0cbc6854b8397060ca45ba565facbe5902b59d3510dc934be26196e09753345419a8b8c96d75acc5b583351752130c11596c896d72dac69784c704525b22b77c8410b6e4f42b76c6e901c9514ea298480add7031cb5756e99026589ab73cf6d23995b9609d93152da95b8e21d9152adc308acaa056df821a14d2b6ac13b2da95b7609c8360adb70cfc1b056d98b3616540cc9388adaf2114b6956d588321dcc2a056d384565402b68c8470c155b3e4238602aa93210caa45347a68e1d4ab66c5cf0b355b2e1018480ad671a1cb5956c98d0e5502b63c03908290f0e1e1821eaa83211caa0860a9ad317043f74d31ad8e34c46b48139108e5092b63cd212d8b53c468854e9a9d215cab61c669084d065e0cf81970a0d5b064cf92c12c815afe1599378ad7b05441bd56bb84a622dc470833aad734d443b456b7a6f2137ab5ac39f05015ace4218134abab575445956b1803601b2a63c829298e54cc95694009a1b00e468656af845a182cb56c88101c959063349640ad570d4c1e556a991e20d8a1dcc10707713436a94937290e700c4ac1887304a507ce0c4941d299507165c2859a8387070c0f981c4997b00d412941659a1a32f20b0c16503ea0582b53c1fd037d25864b0855309c2147a65bc0a1196d5a961f681870f8a59e2b51ccbd1a1a5a8665e8333066e2da265eccbd19a54cd62df89cd266a0712b4fc4d9289934366918331173532f6659833516b92dde28e8ee696cf2d6c5b38cbd16ee0cac686569d8866035418d54d9850e01943838f9693cb18ac314883300b20c5ca6c89e505152e769c08b9d08195a6eb4883352d115a5e29b8570ad2715cc2b885210aa545ce150829522e536666cc832717ed5a461408b3b070a2e22b44c2811b5a0e1460f568585022e645cb8685169d32c60428cb0ac93022405c54c7aa6600ec6589533106e00ec4c894c696cb015c2a94b5b96ca0cd4194833316b5) (ReplayFast.packedGroup 6 0x14fe53f86fb0e0234ac28f853f1aea35b46b984a529e129fe3808d2b1af928a62de943a8a7f35f437c86fb0dee21140b08829106629f41c8814d07fe0fe410683dd06f229fc5be8d751ade12cc06383ed030e5bdc4508d788a3f34ac380851f06fe0e1441483f907fe08c4106816502c259fc6b688332df20de454394db07d5147e695870102ca28a429f967f1af636045be88450bde1bec41486eb18ba4abc6b687751aea35bc28f952b130d14fe514816502c259fc6bd8b47051a2df46c088450df6088c37585bf1ada2a145438d7527a204e49dc84b3018e262ca38853f2da6597c8194a2990522d345408165105228a411883ff167b0e445a34a2982ca05844148833145628a459e93b907220ffc1fc820d2dd60faa5a6cb4b034605940b0882910662d1c1c883ff07f25be410683eb06f20edc1a5934327724afc01280b517492d2eb3f8164967b2d341988c469503318c5b3823107220ffa53ecb4702c906f642281bc87671bac6b68d732dfe35c20fec6c91a4906f611585b90766043c9d993f705d626240fe889f037929de0b096f094e70e145c14a6380ae054a530c83d0446043c3a584ac943304e4b6d49ef8dfa59ea1b1c2270c12262c4c488f5113e0d8c0fe8ca087674fdc0fe83b292e717547f743b3821e4f0a0b2c1651c06059459e8d070e02058435386f90df61bdc375950f25c22dac1108a730eb2155c50c89ef14fa29bc5308a6312e604ec1d94a73873e20a41fc83d12c8e543c118820d04162dac970856b150229cc53b8a7c950320cc3ab873707d6154c9bb94f5086529de50c89ef14c2191c4b18a2694c729bc2558a6194d629a43234a4b90121db24b9ca7914ee4ee24afc4ab0832257c30549638b72043c11484c50c0a5a844c481fd19e1257ea61947882cb20a462281649133201c373489189f61d1228fc22d0966182a0b2cc030502059459e86f702c24d4437341858f32192c0c243618bea4fac3e5897282cb2984695816506c21764a26871b1a450d866958d230dee058437341858eea04e41f8883d044623c4434899529fa0d840c28e1482cb313c53093791a0e0e449aa81651a5a2cf41ee86fb07a20dfc68c8d111a262da42fa813903750596530935507d636143b48d2d00ea2cf49bc837f0e0205840b283910a3e2d2c62d8c510452226228fcf571eb21bdc41788330446258c5258b7b1a1e357469980c50272057c447889111e221a44af83610306062419f83cf1aca1d1416980930b3613842cf851e9497088c41e84ad1a21258e37c86f71502298c44cc83d095b04e43ba92e282cb29849aa83eb1b0a1da46968b3d07a24de41bf8701105e20cc1d184ad19720594111883d0b8a56849788a4b06961d14270851f12c6229444c96a694971be437b870102c227bc52593b8a5e31014200960d14f10df6417883710664ee4978824904960df2a6dc34b27714c961a583c929b60f2a541c28f2249298e5328a6327710df6b81837c95032a045418646967b34ac6914a61850234846018b69167a34ac41483f907fe088469186fb041a082c0b096c50df21bec37b83d110660de419f8a7f14c2211441786eb1a323cf4689896b1a7e110c4c3859d12064c9468f56c59e7a5b12530c34b14c12cf63808c03167a0dfc42283911a222da409c94711a29341e3808b3c94b7082c1fe4a4b9496296a0dfc5c5037d32e665c8d06ae07084c1e75701821e4b8ab7fc4b9170536166c28d26adfb010409556fb8d7e1b82b7cc24704960ddab53d6a702bd266e4e787e892e725cc4cd56f788665832b7ad1450c1a4502b79c66b0d515bc635f86e29e0b1c0c78256eb86960de2695c7011a552056a3b8572902708a4b7243b3818e106440a84810a8224fc40983b2adc320f43a58798ad5f0dfc9bc56a18b72043c30293f5a7ea0572b4fc017004a02f2970c2392a1d3fbe27b8fee8a7f271429f874729e529865308a5f0c8d382e020812c94ff092c20287430c8d286e1c88e0b04ea4b8250cca191436191a537ca6f14e2191a53eca7d14fe191a539ca7314ea191ab4dc03b00e114fe3bb813f105e20cc4b488f50a7d4fde115810f27ee4eca380c1610dfa1c043715403895e031ca0156858276538ab27cd2d180514fe29f94a509c20cfc3a2564390161da24f7c9f113de191aa14c70102c21b8a65fc8410b76180a0b0c1611052311611a9428895b12b46224cb996e20cac65c416582ca32faa03c08b05a5392672484b7095639ea724ce41094a39224a0d3eb1282501aaaec59d0426154a678c89f19e1552609f9548a8c3033ca01c13f280506fe3f49461037d552625194029bd3376c2518de8a9db1d2c667545384ce0ad2610cc21282d500e20c877728a54cd6290859c9ad315c46b48572a4a72104a1251ed889222ba70ac7c104da57826fdd25d0876494a626c0f30879306e60d8c4c9b0b1d2c68d4d6989e65832626d1cd051e47b260dc29d052e45c255ec83d0e9635a24b0c05900d907162eb945082c3058437d8961038a2e3c5c884a317191a8e5c78b91094a2e620e2cc4d02c21a8c1408d8507e2258462681610df620bc41486eb1836537c9aa83d1171e2e445c485f50eea37ec957935117162e7c3e2883d132a208c4e78945282e2af4a03859f088607145cb4dfb92c231340b08c1b13962ceca6f8b8902722e3c1bf8e15169e))))) (q (q (q (ReplayFast.packedGroup 6 0x28641e5451f86260ecc37d895f0a3e31ea4afc4bf096639ea28fc281062606141d9822b1a7e261c49f884510521bec3758833170237d46c08417018e0fc428f837f070a0fe41ff8db107b208346e28379030e4c04450960d1c09147e1158de70142523a189c281173e2d3c1d98709051a061416c833d11be217c465822b0bde20a437d8833167e261c189837f2d220fe45be8b9107a20f640678d8317150c4e37d8b7d17220c4c2528b8e8627033c1158845167e261c49f93390b7e17bc16c86eb1066480423f851f2d0a4c4ca80831317124dd41c883d51b05147e20b8845045620a437588331b2a257c1fc83ff29e22e541ec820d0a3e2e225d5c05104e50ece0c2882921020eca5a2c52f0ae50ece0c2882910660ecc1c883f907fe4de41ec83e7044208341bc833f17562d1462e832f18ed2d161408b451c2e383c6e08ac1167d2d161978d81280a2d146b74bab969e0a045c58b9f17322d169e49303167d24ee2e2893a967f20f498d43b3830a2cfc1e883d907ce2d1414093f7076636b41978d6c87670ecc63b8d7d1b82385c0c388f1113a4dc46f143b3870a0cbc1d94b4596762e245cd82812d222d3c4218b9f16fa2e2c47889c32b0a1a1c5c648f191e2240ca7e830b03210c961928190967f4d545a29405168a20a41fe822105021bac7c8884517562cfcb648c0b1802031461980a10b7a50625d5cc2729e25b246d64b45973250ec41483fd04420a043758bab168a5b2459f4baba9e22e34b648baaad431744a284d93818e03146c9567b807602da8f5c30b23d559ce41e940c86c316a41b05377a6ee2722ab7c6bf0dbd557625f84b31bb155265608db69b0f31946c38c66aa1b08b469f54db98ba4aec6b754c38e7214b43b5548f908a182ca71898d04065bb2a1dcb9b097a2e3aa12c6dd0c8d258615a803b12c15066b568608a80b35ec1978e0ea7ef301c1978c1ea7a35744b7e53c38216141a9d9cb3d0aa54dde44b8162a6e3171ca8f534780a25b0a9a1c30b2cbd318e38c8c62a64b372c6348c1114c2375a900c84120653fbe1168845098a25d27abc20b0c2d36f65c48b4f172629845cf4c279ae20cbc6de4c099146070a59fcb3f184e0cbc6044e1b802a008c05b4e15801e55ba6ded4f11c3531464149080988f311c6288add096e2bba6c2c82f106655726aec43b2b7d34ce2358475220534b618293549a5714d42b94c218b7e3082692c65d0dbd343e63a8d7b1c2637bc6d58dbf04460fc40c387c50eea17d4af54441a91e1102683c101025910de33984369a030c2cb204cf18312061c6de4cb98cb25bca650c5bd290d0536339842e829305340a44c638cae5bca62dc59d0bd1314625584a515b5311e57e8b0d09462baa5cbc5c70b663a425c0cd8128f237d24fac82f106e20a44fa4b7b8d8e11825a6c73926e1250e20c8481128624fc4b489872ce6589a380c0850106087a0c2c70103092d2e9a880ba94fb003c00880da830b061453e4b3d80be10ca0dec1bd064e34022a0c77308325b2c2a04a7783024de2364c6c905a527d69c8828a830b20a4a3b818491bb040409548d9804204b23e3d20123660b748be4607870a29820c2c18502ca181c1938b3a8c0f1c040c28c06864b4aaca0b4185830a0c941404185830a0a0228fd2ff2602154a0c2cd2b0e0205940c2967f0a3e181c1938d771ae2101c6b94607971e2e4c2038b8c8a3f176438d944c864b06149bc837f1a561c040b288290dd60c941938b3d2cfe1bec5cf8b91171220f42fa80cf0eea0df45c98a612dc22d3c4e192af2a562e2a1becb8d0df62e443758555171e55245ca4325830a4de41bf8d2b0e02059441486eb167a35f437d8325255e35bc5be8d811ada35d441e87750bea54aca8543258e0234ac0c293791afa059459e837f04db1bec5be8d811ada35d462e8a611aee15546b888131af106f65c08331198506160b2851f064e2e6453b86fb030a4d443f081650a3e0c9c38086eb0bde08ac422832506fa0f745a79691037a09b21bed35102ca0c9c5a7882907f20dfc1928845045617bc37d87e102ca0c9c37581bd06fa09b64fa8b9117162e2415c8187027209b21bec82907fa082c37d86f707e220bc1e6938d17222e2416980932632033c09c859d06962e5a192c6fb26a20594193832502c220a4375883306fa2cf41ff83f9041a0f441bc837b17222d3c5c5833f04ce033c15c8187062623641d7437d8dee20bc41483dd07f24c941c889ed06f909b63ba83f1019e506446e89c913320c4cac287990f8e1f24136864b268d061628f818502ca0c9c5cc4185830a147c695870116961bdc37d86f90c0d2d1e25594249503501430549738b7616946ef460782ca0c9c0b0882f10521bac5408b4d06fe2d1c1c88b9f108a08ac2f7832707e22d3c5c58b89172227dc4fc87c50eea04e430380cf0c8e26645c9820912e6062c5cb4b4d87fe0fe411883ea95030c9c41492af169d06160c2851e8a7f1bdc373434b8b4e06244f44185834605941938d2b0e02058441488332cfe06141bf969107f25be45a389f907d60d2c9dc41858df6211411585ef02ca0c9c0b086eb173e2d1c4fb89f9172227d42df93b9019e4f44394898b130e2714481950d17160d2c5c48775030a56121a5c82910660e441a583ff041a0de228fc7011af6147c9a887010a7e317253fc3851ad9) (ReplayFast.packedGroup 6 0x1bc442186870e2a26bc4da89690a81475691b915ca37f46fc21d91d4928f00d412a92eb022115064a38540a9b31cdc28054d7a45e146489854a58c6a1aa2534ca6914d600aa89ac635167937d66fa92390a3a44d2a47c6290c661b828eed21523ba4612a43d5470e29500e3789402a8f316ac3a593ae80bf10d402f88c699f3016c0374cf799f21a1c67b5469844a0f5c04f81f2a8c71b2c22e543b8d821b82132c265019150c635393f790a21c9a08dc6550a2603ccaa241158236001408a53f584f64fa610792de8cd719acad85257836a06e489752378876453a90fc51d058947e691b843b243d37ee86c82e323f128666fd8a190872495a358c32f0d61259e2d0896698cf078463353e18fa25b329e7c3852db94f2637a9478838b1f440e244ff8f125af2143c67b050d052e0a584fe81ef17d407b4243848657823d3c6570f4d4f0e875843b21c54eb690a843b241d2d9602d8b64a3c3478414891908ceb19d4a6c53758e5603ccae7537199ce2e5471a4f9789123e5a60ac7191829477614991dca67308ac9fa531d88ea11c4873531b8d8e11726e2cce319c212f466d4c1b98363712981c015003a01c2980c05b1f2d4a9e32b86e2a53312e467e5265887210fc932525f8ce6123ca8352358b9248864bf8912a40311ac87e516b8b6216f476051618122163c0d05143a36a14448dd51338caa00e4ada511da156119c85450b3a1360b948b55033a532144c8b44e9f807255a274cc5110a3a4472702c651006e14749f0875498bb00cca8948f198ba23c491a4dbb99e6186e6dd84bd0c3537d628c8517226d37168c692310526477a6dec6750509181642386049b7733a42588ce49b6f1a343458ec89b470204abd4d9da906581a6cac2ed05c242ca6c9c3a729ad361e23691b09b074f3cb1242c5ac0e195401c82c49b0319449f44d6f8ca2476269fd1490a22450a687c0f30a264eb2678d60729064dca638c655263931b628e851324bd219e028823f0102219a633c0410a52341a62ec51d2469310e009960298671cac3a94c2799ba12946704c19844e521a60ac66b181b195c3564c0bac1a15c2600c5730ad2051c2a94aff980212dc2618afe98032bec25c8b2c972b1a343458e9e970300dc28e934e95031d0c9e14a6194c210fc21c922094c3487421d9230945b169c73f4a29821e30ba50cc43f1bf512b61c284ac932f005401180bc92d71a1c38a495f8a224582485c6551a1923de86c879321b523c62889132915b3a642038ec490e7211ca184605a54e18123a4c2e310e51c3648589068a3f2734981819089ef13dc2f543b38ee62a021bec845276a310a189c6c7090a117203fc82928ee01fa067c22d019d09b63a585b7281501fe0c28829210201fa0ddc4fb0add01fe1d9807f0db60612067c0a1145101fe0dd83b300fe033ca6f935507a206141ec8c0717fa1bec1f88c2305021bac41e8c151826303460785f50b8e1dd43e28187132e547a0ddcb3b019f01fc1d9818529be4d544e583d906fe033c0dd828104da1bec375883d18da31942fa94911b0e223a136cc7b03770ecc37d818500fe033c1408313107a08a44e5837f26aa0f641e894df0df61c6ca26826d0b3e0fc4062837d0e1a06ec6ce8da1014250320ddc5f5027229840dd851e8e1b17d441e82290dd6043c28f81870f8a59e46cf870d102615546d3451f9b6636e440985551b750df66db8da311e2542a189c9cb06fe4d541ec94df045236046fa8dc51b620fc406285f528c5033e1d986fb00fe537c14089cb06fe2e445c48b7d1b7a033c1be418d888a43f207ac249048a0c1a03fc07f183a01fc1d986fb01ea0634104cdef095237820c6c07f18ea0ecc03f80f50df6364c7098281045220a40c286eb106606341bf838507f20ffc6f78d7b1b560f441ec820d0bea0fc4104418d876601fc07a8e130df6364c1408229030a37bc2fa883d10521bac4198d7b07e206341c883f907fe0f441ec820d041336fc1bc81870f8a0cfc98083b1120e251c10484810276105cb068e00831b35ec1f885f5105e20a43758dab0272343c1ec83fd04160f2c19f93192dba23dc4a3820908fe0624221859d1c0d03d65cc807f87661bec0c2807f1676308c07a84bf096630a207ac6fb17fa27344c588f50b7e21041168829105e1bac4198c151582031c8198c0f082e0f641fc83fd06fe0e44105820d181a0f2c19f9319294a154c60c407f87661bec18982810a3e55740c283b30df6257c1158d3f130e24fc42285ef0dd6317463683f1018a25ac240841701ea31941c2807e81eb20a4375883307220fe41ff83d9041a319c1bc952b26021dccb068c7080ff28b41158d3f1316271447a8987108a17bc6328d870eea04e4b6996dd2b0a0e944ca879910d2199c39680f50f861f043a4807f031a22b24afc22b1a7e261c49f8903108a20a40c283b30df620bc375883312be0dfc1c283f907fe0f64105820d29b60fc4062954912d61204221841714322e041bc4a19958236724afc22b1a7e261c49f8903108a20a40c283b3105e1bac419895f018e25ac2408443082e53c450c839107f20ffc1ec820b041a536c1bc83f117030cfc98093c92c1a16746dd8cf111412866375884512d6110c4178da1158211146ce8da907b2067ca34495f931623d441486fb105e2b046db83d907f20ff41c8820b1b46)) (q (ReplayFast.packedGroup 6 0x197c7c155b78c9218a42f885f30cae10fc21c904700b655842a190770a221cac2748959122a5c242f9872b0be21444274895d111a05540bb8f53006e56dab84d06d00da3c8c016847308295b2602d906caacf00ecb644f5983ae341a686c17718cd25464a88d0d087e5c22686c9511a1a17b421f843908e611c4233908720963c9c841905f0cde55dc24795610d8655cc2a4858710724bdc40186de92a334344a88f590be217cc01b847308e2119c793908320be1b0cab2907b01e6144c2758959122a104c32a93691f0d40d62fa85f32acd343681a8d0d2e13195c8434d0dae1217bc2fa89511eb200dc81a8649082224444a68d0ca94f0a7ca42503592a23d64b8480370be217bcb8590830a32103c48a89810b96068c0da81b71e4e529c81a570b92a23d64b84970b20f617d42f7970d1222253426587090be217b42f985ef1c7238ec71b85830b9e183c2a2956f10715c3e03d844eae1b25447ac97092e1641ec01b84110c9a421c2f885ed0be617bc71c8e3b1c6e160c307855b0a8a4bdca85570b806e144c20794152e095c264a88f59006e10fc21c9087209619bc02d95610a8641ec289970512b2245420a86490caa3e1c158803f0d5e157c0384f1d836a5c1478e85caae0f06d42e557058be217cc07984ea9a1b132c3858ff0899b17d42f784cc92a325447c385f50bde3fc46868f2708e60384b8284cda6e6244c2665705807a5c12686cff1007a3434b82c43920965c0e0bb94a89a1b25447c386550bea17bcb819373254624444a684cd066a0cdc6865703807a11c4233908320be0784b64c089016d4a8e2fa85ef2d9125462fa85f10be617bc122804512a23c9cb8192a32e0a421c3268ff10e16132c4a5894d10be246c4a989110822000c00292c7089e412c82f840100b60224015810101fe41ec803873109e15c164a88f27265b0c0c1a6495192a24a8e21f8439210e412c15892a292a300cc23980450bea17bc7f880e1099a25444a682b112224cb48434951806611cc2fa85ef099a254443c825d05b20bdcac18fc8ae07011423884672106417c18181e128795bf63988346adf3213c1fc56018caa5802b7bc3e72be6061439e56d3807e11a602c84688d471a8c5db8e3b096638cab53c5cf289958863ab875d1e0957d63bf8838a8e71b4ca3954318dfa50c2a06c0932c414a7603296f68d371a8434d8646a18f1df43de4f3b82c24aca5d4cba905d20b6c8634813802657d213fd29d051505be42c86fd26f25be4a3b83912dfa05bc84092af283609fa1b6c63d0c5e1b9a13fcf512a6615ec18e416f8dfa2164b5387270c1a4d5442c86fd2d4e1c9ca5396fd26f25be4a3b839f04fe134c1b68f3b02de0f441bf8281281a204c1f582fb05520c72409d6d31bca4d4ca0d843310265bfc8ebcc7316d2029c5a74c738142028c6274813a3ae31cc40956ffa22610ec87c540d9822375c6e38b8d18d208a441e85c7014207cca068dcf26a636ca629c0a318a55bf69aa83dd07ce4de4b7c86d105525b2ab7cd36d26f15bde33d8432a99f0efca6756cb8dfa4b7cb65831caddb18cc31586aeadd70a241b78838adbb375cad48dcaaa73194ca9c56db8e42513296cd2d925bd5b4e4098de681ab0c7418f80d505115b3600c80d105124b7aad4c74b0501204e40982811bba1d2c2aa8ddaa447028c5a74c738b8e16bc63951d79c1a379c2d88c7a90270a046098dc71bb2204c5c751d38e7e1cec41c51d18f0220e439f8552a393145c28891d0a23f145c28e911e9e7721642fb86fd2d5a4d549bc87b326cd30ee18295a886db589496b80d1063d05be9bc935510b25a9c37e87271876134c9118309047217dc384860d02de58940c08073051a0aa41c8839f063a09fc17d857b20da01b41ee9353077e00b4b1688390c521924316878b0aaa15141b6935b23ae472479d91d2a6b70ba4b5d436da20a445479d911082df1bf400c802101a20c7c96f92d7011e0b3410f816f06da054c2a3854d0b2e20e43fc935b2c5930ee37e8c3b0cbe4b7c18e86c52c5a0f7417b96cb81a20b52b64d3731226132ab62d0fb0cde2cf403292dead8706047d056bd821e304a955c83d0f8a06444a7d2ab0fd1244e4a78912a4474de437e92232c060c72b56c7350e6620e2b01c18124730aa4039522390b21bf4b53872709a64d5417d92d72c06197491d922b2446371c235846d247256a486d522388764c1c91156038d8a4d5417d962d07ba580c16a85632a655a9e9aa93790dfa195c390944d0f765a14b1b831cad0b0aac9dd5603a6aa20349a8960326f24d5440490db10da48e489b81b51bea11d46475603a6aa0f9c05d55e18cc21db2ae7c6870e2a20743cd55b58cae1aa2ad8c77b0ef2191aa12c6d5284955ee42893d30ef21d5c3de4df384ea37cc17b82b487370e6ca2f556984321272aaec4d30df6552642b8726aa8f08a40b1532b908e551a46bc459093d0c463448843018a4cac46b8310aa8f08b4264860a8f9f212c3e788390fa24ca2a8dc55100c610d28f0c74b1bad4776200805b00d24cf267bd1dd23c20a7c14c916c99bf33dc66f414d885e0534a89c6771071542e84286a8aa03216c84054db82f24de2a43d44f06421c1c0a652ebaa4e00ac9e680590641479e147829b23cd48de1238322935f131c25a8dc892d71a1c37994872a351c56421896a8a83) (q (ReplayFast.packedGroup 6 0xdc48983031dfe1c2c265894b129a217c4889035081a1444b8d49138c9617d42f78f631dea1c2c265894d1222103495185112aca3dea3e7c9510c9617d42f797110822243c488885f129a40d4265870b0be63f5c7f285431c6d1cee32585f50bde119c39d830305fa1f3c208890f1222246c4a6971709961c2c7d547cf88ce17d42f885ef000600e42278f63125a1c2c4a684ca8e77192c23384d10bea17c439d841125f210340018511089e3c6c49692fd123a40d239dc5f50bde24444a684cb0e163bfa268c0332bfe24ac20842c58c960b147888473006613444898410858b0b6418182c51ee611c4376c5171dcd13462688fda858b0b64325809506063dcc01c9711058a147468641fd92a2192c04c85ed09423e94239847108ce07f439d90570f9e18ec36086bf0d8a30ec812895b0dda29bc829850b0a3a200c7a188390a8a4e3a537c63b0c96256c82986ed0a1614747a181e118ce4e3c2ae85ea8ddb192c4ad905314de1bb4209890f0a42217c28290350a8640da537c3d11f6e3fdc07e83a70a4238924add7110ddb00e401b8f730dda3d0a3e7c64b0bda1b8c373884b0fc2203481287cf0e5229bc8e9895b20a529be37e939d1fb65c647db47cf8dc617d43e786fd0df61be49ce8a6f1fb60b747db47cf8dce1b8c425867f0e4d1cee32585ed08061b0cab993310dc61b9c37d884b2c920054016804300825c443e797150e7655948e98f7f0c8e19dc97d473b8be617bc8398f4b0b9e174c28e8ebe83fb17b47888f1f0d861b8c373884b0fc220343fb8f0b274a364c39d88390dfa07f477f8efd2e330b740b2473b8e521cec78d895b8a225c2c3a9895b13794e9642585ed0be617bc37c88390cee1e149d2849d011a118c97685cf0ba63c6c2888ebea74b17d42f985ef08ba173c7574d9388064e943238efd0046091412592ed1dea3c0c78d803905c2364a7d2c09912a217d42f784a12e325c7426587090dc61ad431d86c32e3e02ec9bd8fa4ae3f17c42f782a3038a3a427d2c64b0bea17c4788844d125a246c48e890f1f495c7632585f50be2252c4a6885f1236244481a841125f2103401680030066145c288844f1a1a5924b8dcf1b25fb4bf478686352ac53436788905720a634347a1571992a2192c04c85f50be217bc37386e50d6a18ec36187090996252c4a6885f1236244481a844d25f2103481b8f430a224ea482944d18bea17bc38580e109a15c5e2fa85f101021af422a57158dc61b9c37d884b0fa220e43c09628ae27016cad1570f8c661b8ab86c72b2e16254c4dc94c0ab6f0604272c03f09c947262a190469f87150c8394b3d803604b2266c491167902664a88099099a56dc316862b0c92128432f91c908e611c42338f7f20ae3c7c01c93312e2241cc97d93a91e9e14743408fc31fd14bee01c904323e640d49ce89231f8222f44868fe8a393197cadb86492546243c42f903523914a8e9b9840d0a2e3dfa8e4c65f2b6e47247b792a30e163f5a8e4c6492b6e197c97d970d23923decb85941508195c3601c92a32e221c2c7f252fb8a8617cc71b44cd81322544adb862d0c92133497d847300665c44208890f10be246c81a95ff0cbe3dec7b78f730b02150c2908500a5f713344a895b70c924bcc97d85112e225c2c01b8959122a1034233865f1e563dccb84c1e12acd4bee4a895b701321334979862d0c5619242fa85f10cbe3decab28f7308ce148497d8f6f206a247c42f892f121e113c0018410a5f717cc9d485431e56147473e52f38cbe3bd27d2d03525f2103428892fc899b02644a895b7099a3e9436e82d92e12119c32480392e2218b431596071d3e22cc285851d10be40d497e939b03c217ac30880410bda02dcae88083010a4bec0964fa5ae12119c32480392e2218ac7d286e50e125c3405d81a303c24e6c01c85f503f6081410385ef0a3a104c340891912223f0c44688bd129a26d4a5384d125e6038ab86c64900725c44316862b1e363c449768581004214842834fa5ae12119c406864900725c443168fa51e22414c05d88130bae177c2834fa58c9200e4b88862d0c563e9478d8f0b0b022084a068ef11dfa0b8428e8e9e9f4b55949948fa501755c2625092a30e121c2cb8486490072104448c88bd05b2581ab84c6e5129202ec77f49498be217bc2eb82a31d21133632495b700725c44316847308221334951890f12320384384891b117a2524aff8fdb2e12203437282d9047a3f943878f34ae1317c481585811c7157fe2fa85f12e1d4e6e7a195651e954bf678d8ef127523c324dac51d02290d16396834481332544adb8098910717c472648218a524e6a3b7c5112e151c3e29495fe81331924b8480392e225c3426692a30cae5c249b9890f10be246445e888d123617d42f980991ea61c3c023805b0842411a387c64900725c4483b8101007a4dcc48a8981121e246c318862f0bea17c42f685ef2e2600ac83f8077089e416c048808d0a2e172c97e81a311b9026641085f50be207ec1038817047a0b6419a870f136a220c071876f05c6026417689851f8a113c8189001076e4e1482d57138c6218bc31685f50be200f42948101273600ac2c08077089e416ab86c4712e195c462889710ae13195cb84570d88e6119cb86571188265054b85570d8c56195c791907f20b6559483b570b8be217cc39584e8ae13) (ReplayFast.packedGroup 6 0x144471c907708724722751c14d12a2319e238851108e6119c28e90571e223d0c633905295c3256c2ad895115c22f7e5ef95a91d45393624b88c70a8610a410a8a990b392f7e3a58de695c32b84203895a95c325442ad85552db92b7e2a48838940f361424b495b8aaa053404c85f50be217b42508bbb0c1e281c7218e4d15be2b842e7895b092e15242148f9e940f15546ed85551776183c0a68de9013217c425084b90976281c37d895b0b9e3b0a503c5550be217b424b84010a9210a45ef8a071f3f20e454cc7d50fb2191a4adc0990f9f1becab744fd8df6231a0a6c4a1029a51340a681fd0bde13f483f84711bc113f66c98471029a5514201809912a219442398f1f0d8655cc99884fd0f9e15649b48f7f00725c4421c9043085641b227ed5730d862544328814d2a8a02642f684a120e63f0c2a2858d09fa410c97b804108721b8c7a7851d12b51f3e2f685ef0a225c2c58b895d2e2a22f4182830305fa40bc7bf8fc10072270227ec6c3266255cc20185ef0a8613f427d91f30f9e4e741238a991f823e7c1858fe8aa8b4b6c0a68bbb89425132429c50b0be217cc25093db0ade214c30b8233080e395c5dd8c8308b202842e18f1f28da3d3a9edc4a1046e159c30b8e5b10ae12e476b4bd78bea17cc7388e450be617d425d8bd6a74b10e4823539b8a2e41fa97ec3871d3d1dbe3289710829b1dbc2f885f325b60534951d2a31d114b6e2f985ef17cf2f9c745414d8ede17d42f985cd25b6053475292e7880e39120a6c76f029a16042e6809925ce25442c3860f0b9e4b6c22b92fd0df61b7a97ec5ed0be620e43d28bdd25f612ec72e874b1cb54bee5f5874b17d12f7672584bb17b94b9e0fe89510be641dc82385110872392a96dc5f31bb905363b785f10be617bc96d8e8b029a3a2296dc76f0be617bc96d814d17cf396425d8be6829b16242c3876f0bda1844307814d0922123c9739683043d4b9e2f69512829b17b40a652db8ede17c42f992a39cae3e9625d8be49ef7397c7acce9109762fb2753ce5f1d2212e476c49498d863caa3b7c76f0d863a9c4a48f2b8122118a753c5ef0ede18442f88e069d3f207c0fd8205102e4b9a686c833091e154a4a4c9490a8e1b0c2f6821f011a4bb24a4c76f0d8625442f885ed129214bc994845d1a1a144473f84731c9a10e45e38f0c9a1b17c42f68f1b178e11cc81f84391c712f1e2a58491043d25264a8876f0d862522578c5f50be217bc75985551d4d25262f885ef2652118c04689491e963c6c28e84731d22155473f49498ca21444b858959122a252423980330829252632885ed1de200dc10f97110a9610e4786476f8d8607f44a885810b0e16245e3845912921554308860f0b9e15742ad85d10ede41dc288970b12b224549518403013217b47d2803d029e087c24884930aa64744b14476f880602642f6876f1f4a3894a8586fb10711dbe4a88651080602642f68af108e61dbc686851d006e104c25d950b0df620e45038e249a1b17b4795950a8edf243c4a98d0d0ede3d2a686c919117a243c4a9851d2e163c6c37382d9060608f47bd4af1880602644a885ed1a1a147497c8e3515e2243c21c8e2512a65c2c81f848f107134362f68f4b0a22542c57886fb1c4a20e24a4cbc701321b0c2c384030bda17bc4a4852f0baa174c7ac92db1a1a3cac57d8e251d3d3cae2f684731de24bdc70d8e249a1b1b0c4a88bc7129215642e9850b1a1a5c2c4ac89151eb217543288587006e4be4b88847308723cacab88f0c9e57152479552db92a225242858d0d2e16256448a85d50a5e07f4951cf5325f211ccab38f229eb3026436f4d0d9292155c2ac8bc70b0e1604361840303fa026425090771eb24a8c35496f30cde3432951c4031e563d662f785491c4a40fc21c8ae892932f1c22c8951013207f436185870b024a8c28e85111e9641dc20185ed0bde12847ac8f1b08e62bec71292f70dbe200c4a48839091e154c0a393da9eb317b42f781e1008217aca1e86db15fe3d62951cbc712a202640fe86c30b02100c2f685ef1d022c5c23992a31e4641dcb85971512ba0b6418188bd2c0e3e0a951c4030d86161c04c85ef162e389474085ed25ee3fde76284b91c9d2f1e4a8809903fa1b0c2c38581080617d42f685ef08c24cc45e3802308e63c8c78d8e250a224bdc36f85d30b9e3aa27d2c015004e04b246cc01111b12bfe57f8ae89eb3100c712814f0aa619bc24792db0d513cae2f68e9f8df6216441c4e258cda1e043234d938bde3782686d5692d252f1e2fa85ef1cea15542e7855b1cde39ec3a58e7895c72f1c3514a6f8a8614842c092ed0c7614024a5c0ef2a89244e4959716910726042e547cf9e0a125c24e808901ae00aa39dc6c10d861652162c6c30c8d07f621f89510c9607f439d82c50f9e11cc2388883060602244a5895b0a3a1cec16283030112252c3619331080629bc9cd8041122529be2f984a120e63d3c7bf804102024bec02d854315c600aa4adc30305b2256c74f8f7e92b70c0c36182d92aca3a7c7bd494b8c965c440168039006e3dfc795891383c202da441c73b058a1b0c3258f1f11063c6c28897112e1600b401b89551de2247481a97031e19220e2c092ed0022008404680910bda148444185030a3a151c778821f02e63d623e7c9510e760b14361864b0bea17bc3e780390066)))) (q (q (ReplayFast.packedGroup 6 0x2b7a25cce9f092b02645dd852d0be6009c5ee8bbb013214b45dd80990c22156cb2183fc804f1254250802709721e34285866b0c2e08dc2b7466b8cd6201c04c4b27821e24ec97183d106fe4d5a57fc5f3192119ae24a878d0cd5214e0cf87dd079512e60138e9e892b009c24a8e9e893317b4b564495804e142c04c85ed0be6128424a939f10a6126457f856f1d1a4f6c25c8ed70df64cdcb5686590b9e1d9257fc027013217cc25085670f6230b425c9337187d126601380990a1617b40aa856f0f421ec459195610c5218d438184990ed9214e04c8747103608040fd88170be638dc72d8c830ace1ecc612810f15fe2f5c72e85cf10a52bfe49d83d126ad25463379560892b009c2f885f31d9e395c2f880270be6128404c87b1266e3b3425c8e88804f17bc2f88495004e397c24a80270be217bc7ac4027804e083c2ae89511f420ffa4a8c4a1092a4cdc4a84495804e083c2858099094212542ad86170b9e1da224ac027092a1f3c2a28495004e1f3c3be882d0bda0264b5682150a16566c2cc47cf843217b425088390f9e100421480990bde2fac32e8a988f9f154c2c68496892b009c10c80990bde20cc24a8553080a1cdc57f855b0f621f3c5918e3a95ff20cc0138219092a154c04c8737080a124c10a850b15fe4f845a1876495ff1bec2f78f951c761f3e37d85ef16863c1459684c1141d12663e88838804f2c9c01384a115ee2bfc3e7849917ce127257fcb2709422bdc28580990ae6051c57f87cf093212746868bbd8e6e0b123e7c099004e1f3c25085430a922ef4247880719f52ef63e885ed10712bfe01387cf0fa22c9c2f685ef09422bfc37d8adf95be12723e7cb27004e128457b80990f9e115c5de87b117ce1974b3b4be788ae100c04c85ef0df62bfc9544bbd8132142c5de86fb2b492ef628580990bda1974b5687648f9f12844638b430f9d2c9e2ad850b01322c9c3b4493b8b8a386449d4b27804e1284b53466b8a1603ee3b48098804f128457b85f10cd6009c46384990dfe1bec200854301f6156c5938bbd1cc52c9e04c855b197215742f88be917ce2d0c25c8b270c8d2fa62f88dce97cf17c45f386871d252f9e04c8747103e17c40fd8205102e1e5c83b89c90a26225c0ae8c2e81f71bec2f885ef1d4d009e201866b0942142c04c85f101f6141c2a18027093a3c1432c8b231b9d03ee2f880fb1b9d2f1e32c876495ef1c0c214849c81f72bdc07d80990df6123c65c8b23887e4e9207dcb230aba142c3358af7013217b4250849d087e553483b85130a1a3d4c83f803d0c222f1c07d81cb02592c8e2858af70ae6026433585ef0be22c8c25081471a1a127421482c495ef17c42f78be68cd717c42f7866b15ee2f9e2ad8e0695ef17c404c8dcf0bda2bdcb5685f10df62ef676e84b91d292bde04c87370bda2bdc0a38b339a1a5ab257bc5f10132373c39c8b330be22bdc1bf838525fe36a257bc0990e8e207c0fd8205102e4ddc3cc466b8be2128424d88c70df6373c04c862d0cd610fc04c87370e721ca457b85f10be6416c800907701f213c44ab892f2e2e57fc7e2939d1e450b16201865d05892d0e32e8098833306640154ab7870a2ada599cc2f09762d0a4a8c5f112a22ccc71c84c117792cce2f884b9098e2f324a8c5f11cc23a4c25d8bee813325442f885ef01323dea27dc497093220cc0fec2190aa5053610a859c81332fb40a6895103fa2ccc37d8405013217bc96d8aff09f52cce2f985ef0942125c2a18be683fb2fa45f68951029a02642f784a11d46281c20081fd118e393410a8b33115b1f442ce41fd97da25442f786fb03fa399c71d84c1177d07f60fe84b912a2364a0fecbed0df625440fe850b0bde22b2751c4a10be617bc76a8e590fa2167474582150972231c37d8ed09d3f17cc2f78e009c23125c24c882f1c2133ee2ca8597105e507a633c19f28f52fb64a8895b8bde17d46f741fd92a205342fa85f30bde319c5f681fd1d5e3aa475d84f30ba658ca0fec95b17da25440a680990bde33ec2ac855703f933ee2508b171c9e2c6472686fb15c107f62508099029a25445f68c670bde15cca7481fd118e125c10a84010b2e39342e98b3283fb2fb44a894e90ae6319c0a681fd013217b42f78829105e1bec2ca950b0ba62bdc74e4bed92a205340fe80990bea17c42f685f30bde12847658eb31d82126c2ac85571cbe310476d92fd17da33ec4638829105e1bec03f950b1fd9319e4a885f10bde2fa47034bed8bde17c41078bed098e3b6474f837f04f52fa64a885f50bde37bc2508099029a25444ad85ef17d2125c2008e4d17d72ba450784bb15f52fa604c87e10f9d2b8676284b91d0113ee27d8f0492b717cc2f78be712a317cc4ad8ae10ac225445eecbdd1cf92f5e2508bd70be6397474784bb17d5254657089510ace256c0a685f318ce37725ebc84d1ead2bde233905a95c3256c4a885f315c22bdc2e785cd17ae2f745f489510e963a8a5f4c5f31cb612ec5f44ea392a217cc72e84bb25f52f5e7468e8f0e9639f257bc5f10be6395c74485f30be23e92570c95b0be217cc951814d09422b84a1a8efa95c32f5c4adc95b0ab615740a6809909422b844268ea31d86318c57b8f578b9e3d5c9f04af78bea17c42f68af91ce62bdc24b854908524ccc41c4ec38aba256c5708ea303fa25442f8939b0b9e) (q (ReplayFast.packedGroup 6 0x3e7c4928927120626341d796cf0b6e2eca24ac495066e2f845d78bb91f3e1c341d74495892a3b145f18ec91ca208b4a5a54bba97601ca5f7d35509bd29de53b805b00de00fc039828717de52ea67ec4832c492fbe03996c3046a2fba53bc0731c060a040398a7716ce33be42c8c4499c7474c2834cd9970a0f049ae4cc399de1c9a53bc05b00de00fc01e803b002201cc11a8a7707ca554c0f34b6396c633f253bc073198629dc6684cc396ba33bc20b8cd9198613146714cd980b601bc0398875198a1c5c66c8a7d891629f2677c66f2789338e1168cc30882334a661cce3065e330a66cc84526ee08d442c86ef07fe0f441ec816b043e060c624822d019e33bc6108cd8aaa7064cad655458a1615caa94c6770f125582a76c7f928354ede1c993b683eb1dd40fa54eb830e16f41e980a7013111064238687088152ee0c09068a96b1a3422054b38b7e089ca16549990921ef43af856aa2e70244232516f8cee1df4ab05069a0d245cc8b7547b8b061f7a85cd0b925470a3c95150b9a1720a7484d54658b1a14d2662c6fb26012d8e5b1832f1989518635f86c11071495e92b83fca88718a4ad353db8caa4f6a1b3c84f06ce5bdc1fc51398dfa44e2a20c65d0e6e1db21e1c82707fd0dc61b883c2a84352ac5bd9420a86b18acac75315a99e0fd441c47778eee04ec98a9464a8434b5c18e445b81a6116a3aec7570eba191aa0fc3e527054f6e01c93daa83b083c18f53df9c1e12fc5cd53dbaa52104a9d5d4ab25ad4e9640595e0a73711cc0198410a6ef0f9ca4c533790a203ea97ec2df25f94cae0b096faa5fb00cc97e530f8a6658c27fbc6c51fed4bf60709582a5f70beca6a52e380f602b296dc305261d4a8e14b90aea4af083c1905237806e1042910c03323cf193433394fea2df41a48b78297235547260c286e72273212c3935069853a479a82ec6fd00fd411617580aea003209c41987269fef15ec168808b0641116e22d88c69b3b44cc9b983331b393c9632a8f249f874c6490544378df610da7d2c06d007e0ad2704c6c505fa38227cfc4c329d53dee9d581148fb71f6c1e74c5398a62db2767c5271d9d3d660be95329dbb118c76e96229eaf1b2c2c384629df7120c94e46a18d4256c276ed40d1b86117a76cc08d090e117a76bc6350c5a1aa2768c58728c516262c481cb0bc53b3e39b85810a0d0e6e3bf839a9d9b0e74a8c4abf844a028455f41c1830e0f540e041f38b6607ca761c6fb0856127275dc62b0c761db275bc6570e421b7a75ac517284d3ab62c092b69d4f0f9c1fe4ea38bf652ca74fc6350c5a1aba74ac3e70ddd25de28580751be9251631686de88ff197437142cf888a1f2c0c593eb059e25dc0fb894508fd281e1188a069d1b1cac07995529cc7194cb1c4e618a1a1954a134e5d8cba5a62076c0f329761874b1e40e781ce07dc076457f87de04e444d4495892a15fc26284c317c515fe5dc84c91ca10b3e30482cf0afd396e26b87169caf0c9c06280e89c9b21641fc40cf897e033a722c3e72df13866a4793c09c2318a431a876c9b530cbc379884726561324a104d3f8b061402636cc6d1a7d2f7ea768cd694472f7c6ed4a21944628840154d93954e0a0455696d5156135be07c96fc9a1b11cc23691c499f71b0c2314cb98c7e18c43734c9f905a154a648c64d1add1aae31c86310d55320e31f86310dbd30fe31e862f0dbd30e6319862b0d5130ce124923690c3063c0f3427190c209c2612c4832aed02be01781b3015d270e3d8944092eb1bd4a3041f5908a1a341c182692b0a25d44e181f52d512fbe70183ff10b2049a5f6d257211a06dc8664beb991e3a1c2df8e8090bb0bdc12e4241848201e442e4be98e421b92351cc2b0bee17f483486a30bfa41a42738439019255dc8224be78a2251f49ef8c3297bb194c82e8c32968321045a04bd781e61454277c72b09dd2eee5dd913b0a2244e25ddc51d0a26492a5a1c4d702de1362466c8cd057d2cceaea8252964f0a1c06c929c96470f9c2ac876895ef16fc113940a93bf065411985d103d5256e2d589de903f0314a5a419d8ec21d6432340fba7721c9a04cc2272885009e25085f3102e08140fd82010be217d440d881f01321d1c013895b01f63ab4578855d0ab630e475a819d193e5c041bf944d164e4d5c4058eb6833b17d407d80270be2256c2f98ead0ab6155404c84a103392b86337842e833b0a8c3b440fb81f61284a26895a81f7256c01380990bea17cc07d855b0f623914b298b2281f7256c2e785cd01f506660ce819895bf1abca9286a892b7009c4ad4a0787ca1bba3e7d2210b9512e6a0e87e8892b2b8472740278132009c3d684950cba1ff43b344998cba1d9224ac027013212543d687fd01f5125604c875b0c762164692449383fa1272013c099092614b404c84b9092a009c2f78e8109321bec7fb44b9892612e424a8027013217bc2508adf140e14b458b8b431e0a393422b86470f0a1f3c57b4a07880a100c2008a0695bf124c24a8027013217c42f7866b8a5a3b02249c5f10bde125470384b90942124c67d85431c21124e25c84950cd6085424987cf105a15142cc466b8972125404c85ef09422bdc335873517d60b1404c466b8bda026425c8adf09422bdc24a80270bde0b143358b1695bf1cdc2cc8213166519ae25c85ed094213cc2cc82131a1a) (ReplayFast.packedGroup 6 0x27e409f8319129e28c45568abb0de2285c52983371c6254048408ab510aa59d43448280942f27e455d82310b3e18bc31e93512a1e2b1414087750dc220fc5fa8aad0de217d46f29501154a2ad4a9589872699253e518862f0c7a4d447cf4319827e0c644a78a31142e3b7a512c36f0511285e5508393143d253e18c884f26a2285c5198235129d0c6618c93511461276e118950e863318bc18c89f917ea18f4200840514622ab455082312c1a286c5588a5313b60a041ca827b0dc1276e11483872dca2a9a18cc9f917ea19040148401080a37941aa8aa12c1a286c53b8a31158a2ab45588a530502540409d8387156a12cc929413f918227e418c836d1bca04fc4ed8aa10c8200a41aa8bf508021014b068a1b14ee08945568aa51562294c14085f5018e0fb40c3813b070e522a4edc13f06da37944fc8bf5158a2a9409c83ef044a167c0c383d5155a17d40638869113a547c555413f93f22fd409f80c7155904fe1b68de513f2167c09f8a1f0c8200a41aa8aa1028b08d41c9814507860de209fcbf513b6379409f81871549276e2f785f30bea2c34512855d160d04fe6f2813f143e380c5528ac513b60a0444dc83d17ed04fe1f78225113604dc09f8a57003e005c0374a57943e10042029477104e154c55849ad880610140c4818714f6319c53347fb880610145678c6715cd18260d185e68633230430481a3063238c2322c84f101a0fe218cc0250c7a0c6413d8e4d041e0f7416a93f08633213c3208029004a18f418c8a1b06a6296c16a93f1101a4fe218cc84f004a18f420184050c8a0ff41ee87fb05aa0c640a693f08c8b1bf41078211135a4b7c41c836f0c89182636d81a3004a005c05b860911812286566960d163d182642783e707fa082c9bb8de5265e1f844fc859f17ea100c20284db11423b7405090fd21a61fdc2ce8ad116222b4c58683370c12295a568c0a1044a031c2228b29164a211ca0c48a1844a00a400f8025002e10042028b0115de2bf45688a21108e12c42fa80c7269a0fb40c388a113262bd42bf9387ac1a2b1a997c16f1c624aae1f39354966f11145824b27841e1bba4fdc9fb2c1a282a460c9f9164e2302598d2ab1662211c59b52ab908621145974f9f940e1b9a76fc23107ee08c413d862f0c7a0f943704ec584620fa49c54b27964e4d441b64b27a6a2281c61f48c1804a005c05b88c08c13061c2f78a1b044a2fd459383d11d9a3b14304899315422ab450f80c70afd3b1641d88452d6a0fe2593c187288a2aec36d8ac4948b28ccb068a3c935b009431e882f0fa60b5418f48c1964e2fd4317863d08062aac4d68ad711821b8c1f3935509b63b7452280a121fa11ac88448c1909e007c31b86db1d8a0c641ee8a5b1c9a1bbc46093e8863300a400f80250c7a18dcb6582d503420a249f8820f043a08641ff836f06313b1636d80250c7a1f4c3fc82d519433b143774ad788061014b1949ad8c5e18f43738c3f1bca1bf40b78ad707a226b45184ad790b21bf46f28641003e18f431b86ef1c9a082c107821129724b7c3ef96ea935b08945fa8edd135a2b6456b94b719422b540c194b89dbb12fc2548b0c935b2fd44d68b0d16262cd63e294b2935b061c05082250806328459a85c703821f14880889d088a240c59289ad29713286050822519412c9e5938a1b17ea1904014862f004a18f437186e706a6296c16a96cb27e2083c13d82ab1d932d0c89c4685955628c455a8ab3050231cc3424ec5841e4fc2593cec5164e3b2417d8c3f27e24c2410782a904f53b2661f86ef1c9a083ca4f4b2797ea100c42783e71d4e4d5410594b90db62cbc5948b11164e2c02762cbf51d8a1c2461f8709109e0f9c75393550416136ca5c8a451556100c26080a121fa2ab42228ab2948b100c51c8a37148a54545204ec58e1238c6317863d0dc5296e42783dd14b64e320e0c0a10381389e26b872697f317445d94bf787aa505a5fac7070802100c06c849e97e3100420186fb093d2f9e37d849697c720b46004be1955e2ec451a8407146d2f1600f801700d92f0e3d8954c97670654a5c4bb184661bba5d7c5c10b522caa5d6c0d925a92c9e26d9514964719445f34a77872a1dfc1bc820d265d266e3e193e3107a1d2c4b8899a91f308ac59f88f9279d19d611794dc86cf19d4958836700e608d442c894f87260ffa33aca7706ce249c33a8cc5295601cc42c8cc30aba135a493d44f2956594a1b3c367124b049c386ce0300e519d62af807286cf29dc3458367082e19d4a5580731c06311442d929f0e1a3342483c013002207440d0467580b601bc0088073289e4ac453b929d0cea2c9c2ae8dc309be231c76e8907270a08d40cf92c8920f0e4c17d95188e1b2d746698ccb050208b4220468b807e33e224ac8390b1a338a1d7c8030fee20e21b3c36700e50dc61ea832486cf29dca5d929d1b860adca2792b102a254a4593887500b6105c9c3818102fa150c9e3821f06e2060c083833f0ab215742af8181188a54641b3883b07a21254345870d075e3b7c4f28e671dc21d2c591868d20650ebe1168925075e241c4c796ef2a2239aa492c22d1c62389c26294b48e1b2fc45fb8bb117f20ebc3e2874b0b6e253a345c33f06660cdc3868b75177e2fcc5fa8b230d161d2c819470d87a21c345b68bc3175a2f141f2874b0b6e4aac5a8470d8986))) (q (ReplayFast.packedGroup 6 0x4dc252853b017d207e0c6856e8d0b210c9fc460582720e149ff94908a7728dc26c83e917610b3e09b84a509422acc3e585f1017e0fb41408401080a2bbc5fa8a17151e2c0456d8a010de60cbc4218687059e4b4209bc4a50a7604dc26c8bf509420a040c68685080e2824549860516351a165768a8d13fe18164218abe826f00941d280290a76068c0d08ab30b621294250818b0be202fc2fb83ed003e285c0b7823901b63a5410f81370c0a4fac4a0897b13e6297445283d32a3d18165028a9114e208940508327103d14ee559818d0a7616a4557453b894a128455987cb0be202fc1f68281027e4d445228a2b128228e450b89eb148e28d4421832f0d0e1bcc96844fb880e28d2252c0bf289a02fc4069354870714ec88342cf8ee61dd49c38af4817f0a0416780bf164a0e0c36d8a7a87072be450681f58c0204fc54b40bf894a0a040c682cf108a04fc27d8967004a1b6c00b80b90c0a1a1405f838303e91a16425818d0c8218bc20084050e2254942f183fd0ed608344078c9f0ad918161e883e90d0a27e20fac029003e009400b8a6d14ba27c49788a4d097e29940fa8a6887074f2c01283a50c7a0b5c200840507062a3c57a8a55057258343028ac687074f2c01283a50c7a0b5c4118a8913e6293c3ba83831519208e15c860113da27ec302c26923b636548594601897e08b4a8680a3131a1ba472b44fb8db62bcc53a94eb26a228ea252c18d16322bf41b0c40715d50b3e59883ed050206342008405059e2bcc57e8b01163e2be450089670bde16843e5934d06c22bd2167c281031a10042018405059e225c2528b1b165e2ca44b38b2109be13ea252c2cf112e2fd459883ed050212942f887cb0c02228454d93c71422208c19784c113621c5457546018f9617c45fa8b3107da0a0420084030b4612f4301898f0c02266437584df092d18063b987751512279c4fd44a5831a2c545928a97141a16d425e832f0de61802167cb31031a04fc25286f1094e0b3c58a8b25152e28342da832f0c0308b430244a5965e2ca454e84a514a50d86b0689870c022b1a167c3610b461294167436187da0a040c688a106c22c6244bcb3107da0a040c68b05161a2c445848aef0bde259c25e85a10f962b243018775131e2664379813f152122565f187c3880610142ce961b0b2914ee288910c831b0a045e285590a762ad40c687c315ca225c44a8a0b045a54344c686e9027e2a541c9896b1d8a29e45678a3c912b063429d8ab5178a156457287c315962b7c44a8b070eea2b9444b8a0b045a54341c180c7131a296437480eb271a2c84425905d1c4d225644a8897898a282a44acbf5152a07d452c884f28ed1a364a9953e87071a341c18fee8bbf08acb17453b8ac62f120c6c8950ac62ad40c6853b098a12dc500453b908a06344fc9511131a1ba429d822d1556028c72b90bc8a7714ec4e489f08a7706343e188950ac61f8401280170a76177c29680b7112e212c40693d8912f100420184051fd6137c7b5818114322e9c3c9928116464a3a29dc845031a1f0c44a8563112e18bc012863d002e272453d8a6d0dc651142d18a7117ea2fc452e80c1042a0fc405c8401080a50dc51380a1135a27a4887853b21f127263e19377112925ae11a884f07ce0fea0c6c8950f8625ac4ff950d131a1ba4116889715ce158c012801708062b6c9bb8a6b0172028c72b8a8d17ea135c0c68adc92d727fc25f8ada912b225450f48978ba62b5a44ac895002e00a409588972d2e1f0c20285d90a6a1d1c55389f927d22ab45fa8a17150e2aec197896a912f1f0c2508897156a1764a2648958f86287c552889509420a8c55a889793f212fc555489582761f0c2ef853718162ad444a954713f12256553888f112a225c4b289b11392364c5fa8a17150e2aec4fc8843065e573a605c13b080a2114115837d2c5e1d1cb6f4aa586fe3b124b5c84312d51f0e3e18ac495432e948f847c385022a8485e8563156a3e7c41e8559156217cc55387c321fa007c00b8aab096e32fc4c389950de62aeca92806e95431f0c1408f9f107a0db4320862f0ece10042028a1f027e2a1ca4f8aa5070a302c550549f943e43f40148017080a155455885f3027654040958a310a6a088ca4f85cd155a2acc0c486f4a93f285c61f4aa5943e0a0455a8aa50ae11f0e20184050f8a1f0a552c83d08021014b068aa1154e04e4a3889f88f871f0c5528c6715653e7e20084050ee61dd47cf51f1a3e2461417190ca95bf18bc31b8adea88b10042018479088a106426b92709143100420287730eea2282a0bc87b01c94fe63438ab6a7d308a4b5796e4959310042028ac92c1a2c1a4fdc401080a27ea544c401080a2a24b068a94948b100420287730eea291237ac6f52bd53a9e4278ea6a7c71f143e18ad4a78f1bc43798b0d17ea2a6a9c6c32f027e2a52997c4c1157d494e32a947ca1fb0fc485ec13f150d41a610b88389f3f2a84b068ab086bb19541ae4edf8efe0dda76ec0390a222f72718c6552d1533de25f822d21790d2e420834a97ef21541fc4bab8e421b8a58fc6f30de22a3c5fa8aee95a319a45d54acf813e395a566d06919ed295e1f783f11511294e2d18940915b100c20288ac946710042018be6942f100420186fb09a6125a4a7c393028a0edc1fb48c1814e11da18cc5cf15ad04fe5fa88c10b3e) (q (ReplayFast.packedGroup 6 0x137a014c72b007200a200bc0171c062f1209bc8510d4e1ef2099c0392a7104b6863856a81d3526c8c640bf813e0ae485d40bd91fa22d2014c5112a71007e1ed8dec802f2aac05f8403080a04b400f84a11466005c2ba8c6715a6128c3fd4017802e063409b812d003e19043178765059e04cc01485e910ae102a014c4670051005e096801f094228cc00b8c46804b11cc0744017802e007c09b818d0c82100c202802508e602f487f959b01d3144488240bd817a005a012c467003d005e074801f0942009400b840308e604cc15180b7027f119c8804133803e04b42508a33188d03a609b859f0b6a16a40fa8ad71649007e09b818d027e04cc09f80e9026e0634320862f003e1d9427d8028803f04b436d813701d218bc320818d0ed600a416b8407003d0b5e16c8403080a0c34943851d22ae0b5c87f880d244e0bac933430d85b2100c288851322b20b5c882880d24560bac93440298806101494285112515007e014801f004a005c53442d783c25a7a09fc0e9026e0634320862f03ea0b5c3b5813e85af100c20282d70c1a144494242d788061014288927c827f100c941860d251503a609b80bf05020634320862f004a005c201840501d207d409f8c6706322fe43b28ad90e9602dc186413f81d207d40968a17026e0a040c686410c5e04fc3b282d70e960c3431780250c7a005c3738305176202da186c3cf0c1a11b41e142d796561114589413f817e04b40748a1705ae04dc0c68641027e177405e83290db6566c2228a41061a29ea05ec5dd025a009400b86db01790ca60968a170bba28e409b818d0c821b6cacd8a71061b029c30683c285af2b542228ad2827f04b40fa8137004a005c16b80b7065204fc40484b8827f04b43e98857027e203a16bc3e3176107d60968137017e06342cf85a90b860b3c5f08ad715aa0f8c52040e9826e063407481338b3e129456b82ce81d304dc05f80e90aea04ca074c137017e03a4099c4070ff503a609b83610be204b40fa8bf1042a03042008bf5026e02fc140818d0c8218bc012863d002e10144228603130e263437481330eca178460085690ee220b4b068a5706da14ec04a80b707be2b649f189fd05ae2a2c3a58995045a03a4186920687bf190401483df2d5514ee19484b98a220f3e2369114826704b45f8821508022fd40c686410052009431e840509721f4c36d82d3079e04cc1a944b9825a2fd405f828113fa2a2c30086db14cd07d629d8aad0972111414088450c0626343748a0d03ea29ec063822d017e2b5409685ad1482028407245ad845e0f7c377453b964a111458644b9831a15ca096c12d15750f0e2028382859f0f0c2e082cf14910f8692c90e88653100c202928508da443a099d60d0ad104b6096862f0c7a04fc36f8137080a23c40c68029002e4d44099413f831a1904317876a825b30fc09f84050ee20634200812d180104fe1408843026e02fc201840507c230fc25c84bd027e0ca42da86030aea319c4c58a67138a14ec05f828110861e6c34387fa8a770dfc7224329987e0f8425c84bd0502210c09b84a50c06262c4e28281031a18bc31e8401080a213c9a885e30dc60f9c722937707fa0dfc2b6820d0f32154c3a3882d101d04fe1948335027e27ca25cc13f15360cbc50844a58b6a16a45924409a70602da1f0cc3f025b02fc096813f15164d5419483e714cd04b69aa862f0c7a0f8437140bf826e2aac25c86410c5e063405f8765074a0a04014801f004a18f431b8401080610143a585c1094a0d5c09f82d7051610240c6812d017e13ee2f087c3104a17ac205c62f0c7a4204373412d817e04b427d8a3088134a2c94b9279249a481c8f7873101f2102420586690d7a219a27dc62f0c7a540437344a5894a2aac096853b17f213ea29dc401080a58340c68568894b1004202960d09720a043a58aab107a2ac455985c10f8a256c4b889cf0fcd0b3e2cf8bb3175d09b62fa86f4825b068c320862f031a02fc3b282810052005c20283c3059e17a425c87c507aa129457c8af304da51e44cd812d0aba2bd2252c4b907aa1f1405f81a3031a0b3c2f483c30c8218bc3b28281004a005c2528b150a7616b405b8403187e440450b8b368b5b0284504453b89720f54140883d031a2c641138c20894b20f420184050e964a2c94b87e908da144c60489d8859f0b3c3e284b887870f0c2e385c316390f0e58185c515e50b3e1678403080a14ec1e1882d094a165229dc403080a2094307859487870b3c1e184a5297112e605f8ac4894b068c320862f031a02fc3b28281004a005c2008403016e129461f8a170972282450a8a050e9618344d5846d08e64a0a25cc0bf187e285c30680a10b3e061c320862f031a02fc3b282810c2225b4a8f88a313b212e444d8b1c8973100c2008405157a2c4c25489ab0a22441a252c59f030e1904317818d017e1d941408029003e009400b8401080a2c0c5798a01107a0f543a587e9044a275449d84b9037e2714510810d0aba23c457a860d01c21dcc93a8adb08761e5a1e1c401080a084c2a98c45103d0b3e05f818d0802101444a426d8502063457e8b0315e6089c13640bf817e22b41058319031a10042028573180206041e14137831a2aba05fc0bf1566129409b82cf0a76063457985ad0802101456d8bc50aba2bd427184190c1a49da29dc2cf08f2) (ReplayFast.packedGroup 6 0x6dcabc41ad8b3e084410b81eb0c6211ec0d646318c0617dc2fc85fd1ce639d42d38c8c835b17dc2fe81b10b3e084410b81eb035a14e630185f70bf23a4464a8577036e40b20d6c67f0bee17f443786030bf217f42bb8e93192639cc37881ad2a810eae4188217079a167c10881eb0c0617dc2f685fd1dda3d148138fb920aa40e40db886b18fa325462a8c8d192e14e41d5884705ba12c437892d08c0759742358602803b00747094603985611c482845af801e574a2d4c5f70bf216bc6518c950b5232aa2d7c5f70bf221c44118e8089db1dec3bc8a26868b17dc42687d30ce50aee114888484d7161ca3242698db203ec34e8a26849b2104a38406b80220064047817f00d508ee01d8c78838321648e940bf9f4a01ca05ac0f30a2613b2011c9731bc216bc703401d972e31d200ac63f0c62008c3738603051a007400a80b5153e1fbc03540b593ee03d41f28a2f07b22a8c0118ac3016a22740e08aa8816b03d41ec8aa30c06091c15189f7065609a47c583e5145e061c11280c5051a0fc44348139143a380c4f589f28047008c07a83e9145d008e52a8603054627dc19581a301ea092c12280230476091c1248015016a297c359809f017e202412690bb216a432486d82bb04d209ac39695df0689180e4fb860301ea008c1248015103e294452f8ac307ba0fa440e8a2f016a027c85d4a518c062954561481f85460cbc1938a5f15721b6c561460393ee29443f08cb9103e5494301481f95522ae440f82a30d6228ba0e0c2250b8e070252bc6310c7e1b8a52ac3e701e9292e32e8a4a94a719643b6406380c62f62527c5b328d1293650781e89493063c0f442d381261b3c1694a4781ae00aa059c0b30162053a2bec0870af90946329829f298254d41284a458002002408b4a41906620a43de4885818e04ec24094168e2b08a444287148d3319c415686ac8d2f1a6430c86968ce719cca894a3f8cd20144185842725a6590200bc017266d1d7600b875c947b005ca124a3b802e52f2350c0170d41067600b819c9473005c54c4a37802e38920ccc0170331218600b886081f7005c07d4a35802e4baa0c7c017031d28ce00b957a9463005cad84a2b802e588234dc0170d35289e00b94729443005c7824a1f802e3ea250bc0172a390b1e00b82c6942b005ca46411f802e047a509c01726f9284600b94d2941f005c66a4a0d802e4f4a505c0172771282600b937e940b005c94d49dd802e2772501c0172691280600b92a893ff005c99e41f1802e07c24fec017266527ee00b92b8829f005c0a7402b802e00aa323c0170c8d1e763ce8d9893f327e416d90c293f345f416f90aa93e709141238acd03020a3498149f18e5a54e2121c0f10e5a090a4f6c82f0e4d27ae31886390d5d228611388a0929f08d44a749e988e64bf2268c46d09a1279e32790748c8700e4b0041498c860522127c039049d276639f8d3e93ab035c76149c98062398a4d8c6511d6926b632a8c909357193ca53445b8dfe116a4cdc0271e8d26660138fe0932f009c835498f804e419a4bdc0271f3125c60138ffa92db009c8094967804e3eea4adc0271eed250e0138f169283009c827493b804e418a47ec02720dd22b6013903a914b005c18482a3279900362f8800c91470fbcb3c44ab8956250a450c841184105263c1814891370b74ae648978e6e28fa44ac84529f5219e26294809047170c8b5481f87ca03d240ec2a315460ae452f47e9a1760b8484f40f58fd24d4407a47998c6218e435643d3846e185a07ac0f514be092c12487e9277e0f4c4cb87989023009c81447ed806655423f4cac30fd21c2464147e995721c443f68a2f14be0f5c3f447fb873e2fda3f7c24b048e4eda3f6c859210203d23f4c2d90046005438880b50f311f9e11a938a87a7297c55183d3145d1aae18d8829096b083c1ff42a3896a2a143f382a30d56136a25ac4b514a22a14a93882928ee180a355c24704924c2225aca85048e09249848a850fce1aac3f484b5142612cc58747e98c6218e41468245048e1ab460d46ab950a0a341518245048e092400a8b2d096a306c9f78e030d5512d61518a850fce12d43f48a0e896b0a8c54287e7099212d458547e98962280a3f3c0d90e0e30ca151c249048e2a1418d9527041e20a498494ab299a0a8c2ec8c8285472a1412394ab04924c24a9388290636083ca6682a30b9e320a151ca85048e52ac12493092a4e20a418d820f0546533470d85e9048a18c431f82490dc6203418342a389b20a8c6414799848a09243cc879b0f87429416f91788f370b6c17490be8f33091412491868deb1f44407464187421da231ec2330bb607a231bc7ef10221fb2317c227167d120620c893f12ca120440e96268c07005400e806c8c030e841cf80728bbb1c1c5bd45c58ce20ab49ca45ad8a86513a29dc0370ca24daa27dc7a10f5a20e225cc71b0e465ab2252d44f094754a4a2f44458caa19348c8440b8ef619f2202c5650bc1100e42887bb0e4d1006200847108ce48a2200d22508d648ba1f1cbed24310f7e37d93f6879f43bc93581b522950f0e11385bd097e0284a0c40f59c3603d21b6c59d0b2e1f442f540ed836603b20a8c1510f125a4a1b0c6570dbd0ca600b87590ec20b1a18cc65108250c361d08ec485af0e7c72242cf873e1a9c15a41f5818a0c9c075418d8ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f421c843f0436594c06483b30af2403482686510a3a4be42bb8919122a3fd444689a92caa4104079872b019a045a0f5c0710bf617f41ae88bb122e07ac21c843f2ca6032410d857925f2413210dc5fd0bf6594c03884390bf2119cb2d903883d717f42fc815f0d46596c0388f252266142c28e8467190a4182038c78f089201c40f58f4880e3086c224807105b20d347bc83b3202a0a6c7f141eb82be1a8c0f5852108924194079850b006e086c03882d9069a3de42bc907117ba1f8428044498ef6086a0f5c21b0ef607aa10dc4e1019230ac27340718f1e17f42fd84e12ca6057c35185f70bf21dec81e8f490af200dc83886510a3a07ac29090650e5603cc10d85710f1a54e43a88f79137226f401f865b0562254c48b807129ca02d427784151f36106c11f88af08be1124828421b8ef61e3c7a4815f0d4607ac290906501e615e4838872b0a3a194401b85f90bfa05542b289d3052e045c7bc8887007e196c158895300e25bb435784ef1f361174331823f23da41420f5c78f1e920ecc2bc90710a3a194401b9015043617dc2fd88350ad64ef40aa878d1d1a4194b468ffd06f207ac9a585c506b63e6a280c65502be1a8c2fb85f90c1210f2270c15f0d4617dc2fd84e1185615a42b881770a1614b429081550d65138634781550d7605dc28084e11046144c61586b28a031a3c35d81770aca05543c685fb0bf21edc28087290f96208e6158f488f972e0461590708f6f057c35185f70bf241f47a686511c0a00dc28e87e10f963dea35dc68f02aa1ec4064864d02ee22c461587b68d1f5a041bf878d02be1a8c2fb85fb0ad61eec285852f019222c4055864d006e104c48888630d1e17dc2fd8dcd1ba21aec608481fa022592c784481d80b20ab4a2b478f82be1e3c35147ef8c6a18b435647cb834617923dbc15f0d46343c832899d2d1a41c43b98ffc8ef717dc2fe872109a91de66ce8331099d11f60af86a31efa11f479647738ca24f72359cf4920e23604832463f8e5a0d6ca7b92cd298118c631a876a8c5f2b043174627ad1a3eba301d5dd15a10aae155963e8187193406145df8a5a1db22d4c52d0bc1169600794948af3057c2bc86a28b4314bc96145798a5a07da038c059055a4eec2b280708aef4be448788e901e21cb4a7b865125f20a5c48a83852b3115061ad8d6e8957595482043edad2a11921e6c03702324d7c20743b3830217dc2fd87bb0ae10c36395872d061a3df21d5c5fb0bf23fe4b2a905486fb5b1ca41835c861b5a347b342bb8c9a00dc20a4297a5f200dcb074217852e0a4c7b2421186ba1954a4196c683f33fe47fe847b1fe907de3d893bc83d71ca4395872d27263ffa0d6c5b70b4235920d3d33b2da1057e0af882b04220ff484083e70b51057e30185f71bc20f340d6815f06fe084413d415f861a180c2cf8211042e17e42fe81a72cfa07dc0f585a51cf63924720815f021a07a404a82bb17a907ae0d385f90c060c340fb967d027617f47398e971c7221045a3415f9cf608ac09d815f111e25947248e412dd207e20d3c30d0b3e20c44158211042e0fa440781eb0a62069a186c5f90c060eac1e6837d061a17dc2fd856907570f342cf8211042e04940f583e90aed0c8e01d80b90363006403741ad835a068c1e641ad836217dc3018de1035a0434301859f106220ac2fd85f90bfa0eac1d98847064639c47398c290b4a16841158e7b1cde0fa4762880f12f20dfc3a395a11cf10ece30185f70bf24d447504323908e12c419143ab835a180c2cf8831105617e4092837d07d20c3415c880f0cba1daa1bec37d0b6e168474b437d9d0e169473f4323835a20ac10883ff06fe17e430193512cfa04340fc817903ed07e609d85de83ef189c61741b1835a0434301882b0bee17e4318832310d6325462a8c97075606c45ff8565193207dc1999477189507de64b854118fd06c630185f7192a211c435813b0d66177a0d6c6030b3e084410b85f9035a07a4318863f075606c462a8c970de207dc5ff822b10e60cd45a941f7906216a4415859f0c621bc442381f9101e17e43018c931bfe0c8c2f681f707ba31f41f687cb0aca0ecc64c41f78c0637fc191863103ee0df42b28c9886fb1dcc2558c7e83f317e43018c931bfe16a419185ed0e8e1d7c64c87730d6622541be94f30af207e484446b390560844a1941b18b3e085c10881ad03d218fc2fc86030c620eac0d885f70bfa06d426a8f188c7f180c2fb8de08b53180c2fb85f90b4e3a7474885b31929169e2d38c9b0b4a324a0d8c59f042e08440d681e90c62180c2fb85f90bfa06c40d68ef31162180c2fb8d450cae1b8c3628eee83630eac0d845a78b4e16fc74b45778c0617dc2fc85398046379a1e6c6030bee17e4b3241ad8b3e20c441586e5035a203c1f48323035a167c62185f90bf60ae4a5f43ab8962325c2d38e928647180c2fc85a9064616e451643239926168464742b98c7618b437141ad8dca17e42fe933f0c06167c41b8831043a17ec10882170cba202437181eb0c6618ec3628c4329c20f3428487b7035a22c4132826706460eac8138fb9036e0ae21d5c3ab1062085c1e686030a7215dc2d38fbf057331f462a82b918c10eae4188217079a180c2fc8c931a8638ac6c781b705723ec20d6c59f0422085c0f585f90bfa4cfc301867f075606b47a090232082) (ReplayFast.packedGroup 6 0x182633885c50e3e2844323878301990ef61de808f0af517f604780c88bf71dfc5ed45f98f8a0f5457b45f78462064c1ed81e68bdb194c01a953126d626fc45e94848b4f195c4ee943a8af30e7c72645418eca070439987350e3a1c9406641c1a94a1d92005c00b0381018e00580628a7b002c63c423b801608ea29dc00b0ce501ae005806a8a03002c52644b9801612e227dc00b09f513be0059460892b002c24a44e78016338a270c00b0ce90ebe00583ae8997002c98a417f801605fa255c00b23a1126e0058f3288fb002ca85445f80164b62224c00b0e01103e00591d2879b002cb56427f801609fa1d9c00b28550eae00595f48287002c0a1430d8016421217fc00b26210be600587a68557002cb0e426580161cf212fc00b29dd087e0058a0e843b002c464421b801622aa10bc00b272107e60058a0483ef002c50141ed80161e7a0f5c00b25ed0786005932282bf002c96e40cd801620e2064c00b043d02be00591d32b3d02ae00581c72be101c624d89e280a7002c0318432809f32b42d3400d8d8a0bec16882d326a5002e006805300161e3c796400b801a013c79c800a80a717f4006804f001655dc0388473006619543c78f410872104448c88bd18ae581a027c00d0bee17ec027850b00a63f1c7794053801a01c42fe964b00a655dc0648f451e82119c21c847b015e44cc9b98919122222f44a680ab2c0d02be00680ae8193057c35185f90bee142c7aa40538a1600340af86a30bee17e47aa88b0809f013cb2580530f1e195400680710bfa22c47a2957708ce3d041be8ee72d8e10e423d8911129a02ae3bc8f3680a70034029864d0ca2032405580afa65a3cb2055c15f0d460784996815f0d4640747c44053ac96003403884a102be1a8c0f580c9116230f4273845f1eea1034487891510be246c4d480ab00a6099423d8f89015e03343a840ab80e212840f580c909ce003461e845f081a243c42f964b1eea1d3405541eb80e217f4abb81eb087207da0f5c5fd2aee592c01d800d00e220dc0f585c5103a0d640f6845f1ee23dd4796847d081a11ec48788e9123635bc6d18f671ebe03fc0438a3483db20741568837043a4d0418f41eb8bfa55dc0f681eb03ef4cb47b841eda65a3d720f5d64b1e7201c422f8f75081a4c343a6404f801a3bcc0278ef71e724e5a066c78d1b5d013e00680710bf217f432a965b1dc63c4cabb84671e1e0df477396c7087211ec488894d0ef23c02006c1eb009e110c006821a809f00342fe804f2aee033403881eb20c24134233847b1c6507ae2bc804e815f188c31081f6801b01c40f580af08ce597400683aa83d7194406685f70bf61cac68781ed170102be32880cd006e14742098911129a246445e890f1236217c2fe804f2aee07ac1468071094217e412f800d1fea596c32b83ab042e07e43a680af1f1e092436286710c8e3f343948b810f1a4ec479c87091ece133c1989606801b194406680370a3a104c48a89a91232223448788e9009e19fc0f585f70bf617e4396877301e214ec61a898506922e043a983ef2bf6088c41e800d25d22284765425f90be17f4027957703d6033403885fb0bf20cfcb2a90412cb60eac3a68f9d00b20aac80b8fe705363ce47be421780e212842fd85f90756368c0fc847b095507de2288007084502be3138fbe809f597402740ab90ea3dc2027c071094200dc06481f70a7a246443c81eb051a0be402793a12642097c16c830100f602bc05680e11fa9013e1d980c903d6085c7728071094200dc06481f70a7a24444a689151352243c48d885f0c9a02ac0f580cd00a6099417f847b1f12108c18680070012013c0258b810ea6113c1e686890696132a1d9c071094200dc06481f70a7a24444318919111a243c48d885f015607ac066829f1f960a4c02982ff08f6108c0038009009e012c522844f079a088c0c485ed1dd2522a17cc071094200dc06481f70a7a246443c81eb051a0ecc17c8f74876701c401f93a110ba3f7412f89e91f710be60648071094200dc0fb853d1222218c05580cd05f107de064864d015607ac14680cd006e01c4239846703ee104c48888632cba3c4c9d0845f05f33f2c7ee421b8bf217f4b2d906083ef01c4233847303d60bfc28e8f290532592c40f87e320c107ae066803700e212840af86a30bee17e417c81eb0192193429e939b0826119c794850b0a3a1784b25880720c107ae17c81eb019a00dc1d9840f25f2142c10d81f71f110be622482f88767117c15883b288bf01c423385f90bfa596c7ba444980e217dc2fe8bb6876701c42fb85fd184d0be606683b305f2086c22f42f988920ecc4888863121e23a40f580cd00e20324055864d0d261c2c7b2807101921c2c3c6815f0d46138415782a71fe63f4417c8807133a2d347f385411f9913862fe85f70c3601c2224c91110c6033422480c901564e02224c3b30892117c1588cec88bf07ac2bc8f8888930ecc0f584490f623e22224c0cd04350ece06684490436112443a83b3121e03340f5885f00e217e42fe965b1eea11ec3a68f5d055a3392224c0cd03d6244443188750766194403880c90156570c9c087931eca243c48d803f00e217e42fe965b1fba3f4423d82af1b4621747d643b38ca2244443181eb019a01c47b8821b019202ac349870b1fb1086e1588cda819b00dc03885fb0bf2)) (q (ReplayFast.packedGroup 6 0x249c7cb8549066a52ac7fb93071152136219ad0af01ea580c8518bef0f8e1c8c85890c72b29069618b82e701860bac85782dd0d8a1e6c18482d90c9a0694a55909b217254bc33387092d961a4c4cf92c12c82429c983950709ae0d1437341a585ce030c17590af062e193416e86c501ea0b6419a90a717de1c2439184cf2b7e267c4d2885f122e1f1c858872f08f24b1c0d295bd21151cbe17380c305d60b6407a82dd0d8a0c5c19a8bef0f8e42c438490af0c9a429c39184cf2b7e269448b95bd2a46422c88f8908899f0a344b9433586ce0aa472680c305d60b9c1b382a921461e6c13a892710463b341fc833510aa5a4218bc2e701860bac85790ab087e0b9c06182eb110a429c85790ab0f360c243268317213642e4b2088bf2b850c5e17382dd0f360c5c06182eb215e221485391f32156133c38b872e899f193414695c3133e269442f8917106e133a397c70b26aa33cc16c93550e160cc439789e4910b0b9c06182eb21561e6c07a82d9110a52aca83889d115d22163cd82e705ba030c175892706ce42bc855870b062e0aa438b882381860bac17390a30cf60b743cd83170d8a03d416c96f907f224a49c18e6b10aa208c1eb8c88899f4b5c85440c3899e030c3cd94ab110a1c84a974885899e1e6c06194ab05ce46cc45786fd0e3e495a267c2e701861e6ca5584cf2a5e1bf43919256899f52ac8d988af0dfa1c9c42b8ae281870b9c16e879b01ea0b6418b80c30c120cce32b86c512bd030e19982e72372030c21d91ae81870b9c8dc84cf00ca19eca27853705ce0b7436280f5110a191c394956b23624294ad19563223646d406194150169221617382dd2ad6429432e91bb1b0e568cab1911b236a3a649ba92f8899f0ccc173843f23650cce1998657099e1e763908698899f0ccc156836705ce0b7407a879b062e0b648d991f30c1222ba199c2e723720b743cd8317062a429436282d90066133c8d98333113246bc332879d093e024ca06888505b22ed4053847516a246dc2ea887525da450c5dc479d806654bc384879d25ae361a44cc0330c9a1b1407a956b0cf60d9c94e944f2362361c154847900f610448d1890f1222246c43184510c3e1e7434a87090f2646ec32e8928910b0cd4051879c86670a341988333178201cc42c93d8899f193438580e108e64e6c4888863129a133c23c88852b7e4a748d7488588f20a341b392d71109054e0a980c890eb197444c47c78cba20ac37342e785b221d417345a7845e4b22173c79b0b4e0b9c59392de85cf169c3e386c501ea0b6417386570ce2191c37389dd03d61e0c2e246098e3e195c36286710c8e099439085c5055a182435782d527465392173c2e705d243cc14e879b0b4e1bf43e386c501ea25943f0884b227220ac87a897904f228342078edd21e120ae36b884b09721fc441549798b4e212c4b9496585ce0ba487989650f36169c39182e705d20b643e386c512e609dc13c864f053a0aa48708979087643b4ad19563289e42448788537290a1b9c459865d12a61a8c87a497980720a7438486e70cba43d43c989e7076a1a5a4b9d3d900e525963cd85a70dfa1c5a4afc6e1062e19c4464c6a903ef28c40fb45a785b221d42d344e1807641b4a0089fb09c1169e17382e90f36169ca5588af2a5e43ba2d3c7c705d20b9c3cd82d9062e232487986570b4e19c40af48c985d20b9c9aa88c909be43ba494c6e11e62191c4278ea291930a7421f870b1782399c25f913291631ff41e647c78f3632843cd8dc309b21f1c457d355253d22ae1b5870091530bfc373489d8c5218cc31a8017239122168d8847b235d1f0e2a584308f3b1934a7f42dd8f860b74175909c8f3722543cd879d05b222743cd879d05b2429416f888522f1227616e82eb213a221644294d48f371e6c44ac2d910e91e6e17382d90f365354442879c910f506ca834885830254ca43ac0bb0e225aca439c711017521c632b962a8f3b0b643ce94d50116023c40f483582da05f4064479d90e21e748bc82df106a4292438c79d106a1e6a437c6c102bd21aeb8786a890bb085c1454839889202e241bc64d08ce11ec96384108f3b0bac16e82e70f3a427441ac2d9270602ea418c2d90dc920ae10b86468f3b39343ce481f9eb254cc0b680c88f3b1b149ce82eb05ce207c16c83f92df22154370879d1047195c32e90af0f2642c240fc81f05ce0b741759177273a428a0c7c18f0191207e8d182db05d247fc9ce90e08fc70a0453f8c068fb3053c2a947cb833216623dbc7f906191e9e8c690d305da485a3cfc1a101911e3e32994848207040c064477b80624b8a3bcd18923ea0b8c8674773a34e484414791e48ea7380c093473d852a0a6c8b84733a8de02544fc918d05c647da380c26506a516462c89068864b1f440d041718ace049a0b3c04102ce05c42248325016e071c10d46bb88d611c428b92828d674c04530414d88ae1f640a6849e883b532c4949412864b00542248041142a02da120c6552d8d0186030805d01910696325851d0839012e21c84730ca200cc39680f10a3a4be43b98673121e2454111934f034a23a44d494f706921d4c09c87c5107a1fac19289bb0482012c45446a38e5602d2347c64b257919d632893ec8ce714744c2935f0631196e0e380c88c4f189c286851722c9189e4af91668c370a1caba839925fd) (q (ReplayFast.packedGroup 6 0xb6430082cf2a1e4b8445480590efe083c32e88308b171f5c44a858b0e2e1f5c04c80c305b21bdc66282e929aa0ef444c458b912a026406182d9113e0ba41e0c0c30fae22a404c805b2a4a01b453e95a305b2227c38d87230942506c20d96832ac2558c26985490ae613bc06686e70f7e197429a85fb07e603241e0858b120d17ee3eb809901860f442fd827b044208c44a683271b22365ca2c8d9a91531c8c00a8601059e45bc3de867b09de12e40ce8a4a913f53541de86c51133501c40f48318dce135c361849e8faf02641d5477fa7aa1ef43bf828a8f8332c4a99906d1322086a3b8c7dd25c90ba6270843b03490b6e27787de834b069416d82e9218119e67b696e70872470231bc65d09721db2035d4d50d8a501c035423b807632c411d4627879a53422fdcba909c21e4c55045bf971a0c9c6b8459b8a7610d43c08a0c8a7f103c9c444e192e60b6c17490c488ef216438b8f3b0a7d106e3c394ed08650f0e41289ec875734a4b3f43a5873e208a1c0c8550bf50dbe031843486cb018414142df8c525c3a068c21704fd02660688dc305be3b2404c82d901a20b7c42780c30ff20d94a14833085bf03446e188310dfa0b7a1b2c84f01a2030c16c87f9101217ec0c2831d063e0334107836f07fd0d8e3c180cc81ab030c16c80d5109e1fe4198c31d063e017414440d5a91e4cac06a42cd80320b320b0c063086105162f585e70a42319a0a1c6352711034604c80c305b21b141de80d1100a1fe4406880907ba4d449c2857b0b36004400c802106ca0ae4b1595f302c203347fb82890cf229dc0a2878926f204ac28488ae81a30b6406183bd01321b94a0d86fd10b21c5c06883eb06620efc4a78235028652ac5a140d18dfa0ef411883db04f615ec7fb8cc701a10cc616c86e50dfa1c5c25086c50dce197c42c816f0186506c1f583bf019a1dc41d2833107860eac5cf833105b202ec06183d1171e2e6459d8b4f171216ec42080a707024a8c1b143c381320f0c3c4857087870e8c9ca8acc874b0b64372809902de030c1e88cd716ba33446248ccd10820df61e180ce81a30344064436586120a8c37e86d706ca5b2a144c21705110d9606682170f060a2216fc16f1cb5069685382df22f502660d286fd01321c5c0b78dc309ad0cd628c8626862b189c28e93ae85e31b040ffc7d70c8d02660d280c305b202641ee81fe859b003c19a4099834a549416c81ff013222a401f949283ff1b1450d96cb0af609e47a88f5904f502660d286fd0e2e05bc04c889883873a8c3c286468133069442c86fd01860efc06686c502de549418482a304f2026451889790c8d02660d2952504ee286c13c8f510dfa1c5cad1827b04420b6418482a3059a0c54270826702de030c1df82ab0a1621640668771076e0f6c1d284a1056e0a341e886490cba2d0c04c837d0f1a155c8b7896525aa110c0ff81c3183a37847008dab18ea2e64051813b0b8e11dc49b893d1272224c47a88d513ae05741b282f10bda18da0e1c8410c16262449a88c1038616ec121c5bf18d5070e420860b131224d444f898b11ea25a45a0942d256a1f046d08ddd18d6304c09c946b06ca027c0e1841b048523065c78b4f0b7623020ffcde7173e384c63d80a30b7a30640ff8cf686fb142c2b885450a9214d496a89e30b3e110cb48828114220df460e83851b550df641e80c307a254444c48935256a0df45018c6b01ba283a508cdb1070a308a04cc0c307a2375c5c68dd118d2371c42080a70b8e02641e1c1ff0785283e04f82f1285e0392502c83d149d280e853843b215d25964f18964825b04b42b949f9ac2a14d42a285708a9b15bc30a854d019127de2078534912328e44484043808654da225c523089522a601f82a711524afa370c5130a3a444216ec40f04be4e22152d0990a22425a0d2c2d9034a197c18482a301864afc00886e11062201415282dd283a0ffa152c2a5073e061418e46e18dc20f742bd47878a7610ca3c1c7870f06191a4f9c7f5019927ae51c81990b3527a636580cc93cb4ce4b34499d8f461ebc06648af8a6a15b20d2c0c305b227940d288af28ed06969bc82d906120a8c16e81a5133a030ca99967093cb030c16c82a9073e061459c89be93c7277417493c293bb46ac21d91a493a700ec2be49bf9fee0c724ddc6c50c8d069616c81a4933b370c94f84dd13f125e6751857092e745fc16f90ae92cb3c948d690a318ba46524afc54d0ae125365fd8bf329662d5a494c7f9100a033245fc7a90f720332457c8050dc922a60b08320913b197c37346098c1256d244cd4ab09ad030e061889585b226da442c543085d18264378608906f4994936843b24c51f3637387cd0c8d208e51887bc8f8f029c0518b5082d305a40b980c88f372e9c873475d87ee0fe410794ae8e5f13bc1d786e68e0b0244b1242dd8e0a0b72370c65f1f0919e633c8a248c1307dc370437384ca0dcc2778646899f179c2f58a3926690db61b685e2866b006c51a43338aae513a18bd6f10639030e44a80c285d720b441287bc85cf076c0e780c885bb20cc4148161030a1afcb7d875d0f79069683c951681870b9c16e86c505b2069432b8bab05ce030c17590ab034a0b743cd80f505b20c5c37e871f0c12495a18bc0f5066652ac45741a5862e0b9c06182eb215e0b74362879b05b2069421d90a700b6) (ReplayFast.packedGroup 6 0xcc8464a778f6629d6a1a8d2494e34a0c236910c89674cec5e884b31ced129e53884c1094e2e42538cb9b095237c2536c8091a4929ae150829b239929a621c915094cf05941d74a658c9e587a516ca2d2501297e75d8d2494bb4634919921f2261241e48391a694b32154840432d865a334c5ae832f19810cb6196832b066e35f2196cb9b065a2df23d7cde3171e13246f0419d8f5e067252ac6dd104529462de8c8a949f1ab41b04a4d9c8e1a8a522c849104528ee107849e946b49ac88481b322b528bea108a0c945b11b48854a2590864cba50ecf57019915de28e857686af56cc1ab4a159b864e145d646ad8c6618ac35647c180661f02272c05b09c92846898851b2465283e02d8f96941b5034429957c941318340a849f79d022f242648e8293db4b3caa149e399b638fc3448e3c837b19743fe81bc810333c404049d78ce6460a4a2c63b128927460359448933b193c14e8964932331ac6f094b31bcd1e8e3d1846b08da42b23d1d0a908ea471a0cec7a309de06724c4cc4f1a4e0f54689440d82ee1032194c0150651218607a88608ce700dc33946ffaa4e28ea163c015058d0cf600a8a0885df01ac177433980d60ce219dc06b06790bd6035833a85d3210c174404385ea010a0a6c6ff029925e601c95048c8701ac32143bd85f60ef24b9c6d70da200543234271845e477211fc23f04e10096233802484db0fc413649698a2a3a324b2c06b2d752536018935a8883130c22040ed806a03b249ec5232ab50b8e88b912705c642320b2c06b02c924e636c8015144e282c33e48a19bce36d46f088a118d5026604c922508da434a040d189231645b48c6808122e924de42c93a68e4b00ec05b81b1802206c238ec71d0e4a41a22fdd5ed2c7635ba1bac5fb048e0dd249ac13f24fe11b4884413f88e204fa483c29d24b9066e010819b1939235642887bc8e8b28e43a248af8bfe539c45748c184be139a457cbeb0b6e16e464d413f88e604fa454c571113f1b5c4258a0d13fa3a8a415c6a7113e591c4158772913f212c44f87269057212c36b86d11056208a44fc6f9148228cc40480f48ee726dc15a41c38386033239ec3d511411af660194c71a41126e3b9873d0d790bc61788726877703341dd849a85b7065416d488f8b06178216dd06903260b6a240c13b02c6120444748998f0619f224ac21705090786319863b0f1607821b7c53b06dd0f060668495081e09ac1e045ab8b56358a0fbc1f72789225629b968e90e309acab9486b83323caa418c46722051fa6420940e8faf19743eb401790a2400400b865d0f791f5e06a899c82a7086c0a947c3879a1d923e0c03721151e163c2867c8f6f343488e47a7a63a496c23990e88def436c366d19305c647ea365c18115991af68c691df052248420a8c1510ae1012e4e8804a88bf18a431a876481031af4040847b2b761d321e0c6cb0fbd0eae36682d0872b018c3e180c886f3436421d90ce864f4bb4478431780d6463417091f685db01ac3d342e580d60c5c19382ed05ca45d2193c06b0fd10c5e035918684771b4436b89fd06c503563fc86c10dcd030e2008dc6813311cc23390d0809f0de42fd882710664aca00ec04f003901ae16c80c300d6195c04c831716b60f0411d8327072a5bc406a432784760c5c04c82d9018601ac1e08b5b10aa0ffc1078c15063d0c5e03582d901320c9c156865704760c5a1a6cf8507ba512a193c099075508ee03582d910e2026622f80730476026403582d9069a1a9c15982ad26f22e949fa857109fe0c9a270c69d0e321c8432b80150c8e2b8c36188c688bf01ac16c95250e3e380c270409980d6195c06182d901321edc1de83f308be022c37b857a81331edc362806b0e321c7c32b801504f6083410792df0ce2191c13280990bf71e0c1bc40998f6e09ec11a806b05b2030c00a820f25be19c410686570d8a191c04c86f70bf5026603592df0ce205bc38c871f002a0b643538099095615c23dbc2d9018601ac32b944b0def0f74b1640998e321c7c39086572d8a0364a4b8099290d1b2632b86e6847733bc16c80c300d608eca9295af0e4230eca2686a72a4a15cc34e87190e3e195c00a800b0c8e13bc9b389f88017002c1e68534847700ec9ac823a811f023cb1a45fb85aa5b2c33896cc8477264411d42978a3a0a5a2dfc3cd13ed162e118827a864f5a4419387e289ef153c06643c19c3220141e044cb8d92132a1e0c3c11c31138617880c288ef13dc2f343c18f6e4f02178c6572dda1abc3db86e685d3211441e8ee0859f19641e6876683ff022424f41bd89de1b8a0c2c65710d5029606681e103fd02661788ea280d7030c16c80a500d600ec0398cb1046a0eca035c0a506ce026416c8b6700e606f442c823507fe4c8403582e8814b030c16c80a5030a00ec6588835010602e20c2c03b0f8102963eb80a5002a026406182d90ff2225444f82cf030a0f0417485be881b1694ad143c180b60692167c7d7014a1b5c36880c31012212c00a83a4834b212c2cd80cc814b1f5c16c858b08ee0b640618099113e26dc05283c10349029616c80c30132227c3eb89b7059e1384326871b10b21c2414695bf133e269496089170bf60aa43138ba92dba142c20684130072029484e8d01213517eea9282b5139601642b9806d0a1600b420942cf8fae1c6c04c88590186)))) (q (q (ReplayFast.packedGroup 6 0x28f61bf84bd07222d541408dd11b3e0ba4b334a17897a2972432cbfd18ea599c632483396aa0a044198b5b170d20ce5cc86ddacce2e22344c05b030201b401e80730552052ca2184df165e558c21a860d0aaa156cad28315078b54041e245dd965a17722b6ce510d12394a27ad573060d052e0c092ab147a01cc154856d1f02137c7ca860110660a34a9980150dba1f8416c85730ae2142c54f8a610cf201fc5098a170e5213d40a58f6b135a2d94015802d10ca094a54fc0150fc2016c92f8b8b15f2150c83690d3245a48945919232947b4aac3008073055254cc00a86d50ae615c45c08785147a1e0427a814b16ca00ac01e83af0ec614d22b6c6010ad9278e9a895708adb2a7c4f192ab0302005403988330dba0b6426f84bd0ae615c42b6807f142613d42a9820d1d4d2c7e07a81c2953f4aac4f181810ae201cc1548785030215c42b986d5002a28f43b1878109ea0ebc5b294c90a6915b60c0807305520abc14691df243a463458f824f0a1622cc54f856c8baf175cab949e38c024aac5c8805b05b2137c25e92311702497c592806f13c600ec04c4b25851a0abc5928099080241b4403817514b92c7e14682af163d2e46955836705522e045c5c367260252ac03f4b81802a016c0c085730ae201b42a48543007a0ebc29a8af98ffa2be25b3c54b0ae12d8619e957496b70cbc3428d6c96ab307c59d832f180d2d4e2fa94f8867b370c19e929d0c525a725a8c555297d071e0e981c6969f2e645cf8b4f0e7a2e2a1b0cc3906c12d260db81b921292d1e3f887fd08f92cd61c88281264a367a303cb3b17122d3c5cf8607172522966248cd119ae2cd466447af914a0c6a260cdd118220a04b6b8d9e897b1ebc95084c1097a2efa59fc0991b8d2cf65c78de3065e35ca59cd09508da455259bd2d7060d2cce306831496631834a2444f7881e13da597d4ab09b12cb696b931696571214a2445b9965638ec2dc8c7e9657170c2da8c869653075c5814b01928a510c32e82c52ade127a19ecdc3253a0cf489a831a95ab14d4a248b0115a92c96485918c95eb2bd452e4b21964250fc9174b2188ea11c486941e7842a083c0f34b1fa7b6463258ec08d2c490da6b26960508c50d5662480a116b90a0e1b4836b06aa41a4064405d850e0a0c6de805d093d291e0698a4691432bf44504b1b80ba127258cca2116212c5624e80d319f52c4e6c1965a962310a43c24b0f842e28f2012c47308ce0092586d24508da437a0ebc1d70396032257acdd3171a13046e3473f8fee1cfca3d4a818cda0eba27bc8210b0613dc1e44025804a43fa512c66716650f161408c6f172635dc6fc8a251bb50d5606483c506a90f26207938e878f209c57a4197ac9a2a041e483c70e7e065a585d11308da4a22584d28d0a224a4a583c0231c252c160ca85969607003c59e431193ee0c42317ce0f18ee385c3178dc0960304248b04ae1973631dc70b8dc1044a2b82358cc69171a375c6e986b11ae12bf66f38c6b07aa36d257cc75b0fe214ec51e4af7806642aa57ac82d1066070a188cd8d179238747428e830622339a579cdfd1aee31bc6fc8b930d62376a55dc7af15764f7a577d625027d0c9614282170fa60a141418365042e006400d832495db40cc28e851122c51b8651c859c803f007c49a42a58dc20a92575c21506dd2b9e2a280cc957f2dd40508c588f2f2f3c04f8c94859721149da88450f2d087610e82cb157d1fd63fa89c280a7018c064805301a600aa2fec54900bd022e04585fc957f087455f47c78f8e4dea0f9c22903e52b962a48abc95c30284b394adf885e10c4319960895bb156c21847c78f8e314a56dcae1086a006406b8cfb118d2b6688385132129147e296851e95af15ac3c3855295ab121c064424d8272093255cc8c71572035c21a4ac19582312c04f8b608d8f1b1c99441ff810607fa569d133213d28be1828e4c8127024c5174acf811a0322565c8b10fe214ec4b941c78242071c031802a8ec71d6c3b186469593112405b451f879a2f1a165c2cb0c8d0e3e6688cd71892147c664405f80be2b8205ec38f017a0952563cac7014e028c5aa4ac7991e027c5e4410382060d4a1fdc23510b20fea562c435290e53d2561c0c52811230646080c88f070c34323437b8f060dea560c0a701462d2225fcb5f097e338255fd4a10c8d2af6066853b0f151d563c183768e9f1d5430e874e94a70f34529435582060d5255dc4c1097a2e6255cca21092d2ad629685ea955b086c06d4aa9a48210ec9234935955a10d209fc13f155224d2559c46708e61b848494ab189de0d8229ec03d03ae072c29e483188e620c2557c847107e3b1a556d35d0a752aae3fe87f106c52aa623a920083e720f40f94aa783ba07440644aa5896e4a62551c6c31dd52a860cc859c8feb1fd418641cd83b207340644a9f8a6e399254ec62927cd2a6e05b941f01712a660358cb2837b06f43724a979e4a461254ad12f243619cc90443358df219f218ac33506292a4e3f8821714012a4623a96f4951f238419c4a8d9bae36cc28f8c6887c349641f0846b21c92a2e1f281ee951301ac14e93da918316444604103820e040a4f1c9e3172a33ac3438cec950f1b1c231479f87e60f643cf4a858a26084253fc8490f7927a640496f88d8f1b1c4f44a7b9b8a33ac2618ce88a0716042814a79806e) (q (ReplayFast.packedGroup 6 0x8b40fa42839b8e028c5c641038506040a3e1c8070f851e0e42586590fe21b4438c88b10f052e1e01f82b119f103a641580e897071c849534b81840651fa5bec39f0dd5131e06286f3065e131a240c0c7090111fe361847e8a4b1494a9e44d58ac213525add35116ab00b437247c180721f025a4c51d04211f663be87d8966f19a40288a8e919b19a446641c18cb20702596c88101cd232632b88c8953b2a74ada4b1b8062094a2a0c7b10a812c46aba8b1b05151a2679e8688961f004c00d806e96171b6c01640db80aa036a3c2c5430f092c1e02d8b3481a32eb424f8215041e086464f80d08d631ac444f4af58d6228e2579c73b00390b26164885319f525d64ba8dc695d735643438d5a951f59bc1858a8f11852b9e2aa8a3c92eb36846ec8ddd12ea35ca570c46b04212b560e18570959f16f427b4a778c1a37d2527d3550ae523361858051119908fe1858051047d09ce33382728f331ec453b46ad824e1ab43cc8657182a293c55eca31075d2ab60c0941e954b1eccb5c47cb904a1f2a53dc53b086929de76b954c942f285c53d47b98f5a1e842778a0114be1c0c3f884fa8f5334cc58546f5900e1bd22c9c7b90f52127c45f80910b2515b666f8db70ad929cead48d2694d71fc43fe8abc94cf1ffc3f9906894bb584497746318c5218c22c9c593150d29563e896d8945b0f1c2a94243848617062e08a2c8487379c1218de087db04241f64a3d9a2a346468e8d1112ea33fa1f6c0910b1e0fb251ac5592ca528b663d85bd1c2513de6b184f71a89285e5528dc4942317540f740af815e528c28448999bf64642074d23101d2487221bc851086d076e05d81db107108ee36b86d1113208ea4ebc275295504c6409813090cb3c9443291929377160c57349af91e2299c18a49498cba3e343b34437886e1c9a486c6c115ca13ba483c6c325ae1174b1287dd03351f0e32e87c290cb3c944eb9116906f082c2674831906228b2346c5370d19008e0118b06906717bc2f985f51d5d20ae4158a6b120d20ae918918d053e48422d1c32b1ae514e645e890c8263010409841f983f24f42011c5390046168c7064745a6622cda2e0c5bb0b8e31d22dbc0cd0cfa28e20fcc12103f111de2f384770e89092e13e824a8b6b16d46fb8e130b8237822dac5b51bb616dc6f345b58b6a16ec6fe4829946223523f1c80714bd1e7e327843c825f2364683812f19f51cfe1ea8e288e2b1d6c3f887fd161d1bd636a880314a90b8e03582e286730a6419c46eb8db620aa358c70316211a3e360873e8c5f14ccb2144e5830213922cdc249137507de60a81f68a9b1534b0a43a5904e166a025c027009508ee425823a80172164005437390aa0e921a6c2fb0699092e12583728a8319642a040ab841602aa263c4c70e29181e1fc83f7105253120a5c14b1469173e03595c11a4514a63f19689065e5a4227bc5b118b112f60508b7087e73c9484f43cf90061fdc57283ae862f0c5c90b43c5909a173c37a436b813e345a1a8d3ab05a50d3e4a48acf19f50ce63c9868e8637167c09f42e98a5213da166c20f15d50b0e1a8836b09dd01769588bad00b9087e508922e83ab291c51088c683931a1c63b41a1a4661f94917414b96920f3a016d6c326da052c53b81c9005a0abc1e2814b05b218041ce8391118254cc0ea83f507b20fcc1f28b65043e29847b5807f142e513416185550b9a298c67d81a10f3e125c55642c396aa0a043038b5b1c2e56a46fc421f83ce2bd20eac391073a18040e4802d078a052c1bf935503aa29847ca883283ab4d541ce81c9005a0abc16c82c304620754a9988c1002a00f459a821f00aa02acaa942c3a6aa0abc5b281d5897a079c52e41c983920e740ea83910c0200b40a5957105860b345f783d907e60a0426f860d1bea230426c8af30aaa298c56a8de318262e3c3428da0859b0b0c1ce83910c021284016814b17de0f641408b55059a2d6c6f18c771c2e171c57042cd97362df45398b88858700b40a586b11b8d079e5c68dd3065e35c20eac8c1007a04ac0e4d50109bd03060ea81c9043500b615789ad05520a341e2814b05b20dfc18494ab03ce0bec18e831b0dd620a40608055166a0b343009081073a0e446f288c100da0d3c01682c314c219e47b5825312ca0a0445988b711d2238419c89af23aa2aa45c194f685870b0c63442cd8552079c17d965706390b0e1408b8d1b92375c6d98c111b3e20f411285f52d49079e15481e700760bf43d781811181079e15482af078a052c18382c3165a0ba462882cd166a079a174c39f055252ac5b2837f073a0e449aa929f050218bc1748a3d10ca20dc8ea86870366442a5b2c1750b4a2cd601e817500d92cb615494ab2a5d2c9697c8a69a3aa10fc53448c180265ac22a3c5470a8a2302539c6f314e51776a5585dc964719345ce41e7863a0c8417e81e695f3291c24e4aeda7b6464254fc093060d29365e48e83098e38d251ecdd11b3e4a7cb338c10942f0ff41ec828116aa2d3c5ad862e8d1338c48c643c58c02016c0a59443086a060403982a9086652acab189450d1201b401e95b729a214dc16c8a170aaa28f447883c4947b28f49aa944d2a020f642cf8af305022cf4576868715c128f61bf95011669285e1468a3d142e3e549199131231a48b4526824e947b0dfc51e8f95072220ce14082e91065) (ReplayFast.packedGroup 6 0x1ae649483ea815b00543b180ac8d6f5b6c353871f1029087634e86570e321c8438f80150da609a410e82b1038612ac51c84f5118e43ecb6280191c2a56b227ad40d09e919b651c9069264d186e34e8657002a191c4b98af2857b5b0c15e42cf8e3e51da15ec61b03d61efc92d922f00d61c6438f870907f24de41ff83d10ff208c416792930cda0c0418282fb1322472c88492050536194c15e894d055a47aa336cc4f1a4252cc693461b8e3e186ca3b922f0f4a19b43c489cb0ae119b603587a50cae00549bc8571078e1b4c35e461b8cda1e949e242cf8f620b3a032c65d00ca19ec21a85490866091c3d684ef0c8e1cd439c8ea30e0e186a350c53102f22a9403a45ab824a02ea0a7c14f1459049602080b9024a54ca012d133004a3c920d6c1ad0b5635aa33ac0330d6d17168368059171515f632e8783168d108e0bb88c120da15cc705805700aa08cc32d43cb90ae4fea1d4cd151a322da46888d23280634721bbce1127a90d7e928926d0f2649ba081c265020506660cc8506857f212436f42bd96ba028c0508cb3140e3122149c827115506a639581a88523201c29688751f1a506c35f959b0cba027427d4271a89e47cc588417595b62c54b2d40ad813a203c373409d8d821f3204dc71f0cae00540f5830d0d421aba006c51d0ce90006056924f001a492421f80ad013600048d08271006a00c489d90df02ea0ad404e42718136478c056924f0cce00048d08293001a09c4924428faa520dda138d20d027b01ac5328fca815b02b404d91e30002468409e827126e6246445e8643241909c601e800d249210e4b819242827b0034924847108ce11cc92692452e12437a056c00d2492026c8f18001234244ec056865517765b0caed923d24860a44a42866900a210e45c688b3226612a4ae240ada41a02b400692490136478c00091a100d60a3c718846708e6491486f805b12a255dc1b384910112559c836801504e102b600091a1001a492404d91e324864834035828f08724f6a006d20d015a00048d0809b23c6190c45992c111960034147806b007615f48fe830b2c82271c9218c25248902b600091a10136478c32188b325820034147803b02ea15f415a91fd06ce0c2cb209242801b003486f809b23c600048d0828f0caa190c5868475116a4934431860d2a46137c24187090e42490c6ae924e801b00048d090df0062026c8f1828f00d6003432a86430e9222ec8fe8877015a04f403b809328424bea006c0012342026c8f186431176245c147806b1c62142c006924b177639840bb95a3249a025e02a80571651003600091a10136478c32188bb10ee1954147806b012e1fb4a5688b123fa01dc92286c519f6508404992ed0019025e00091a10136478c32188bb10ee0a3c0358e310a16068c04b828722761464822924d247e2034aa74287807a05dc46e421b89be00b49bc41afad6602ea055c287196a0bf419e409b8156026c927920d0002468402c829d0c9e01ac127890b117610ec48b92430cf6568c10d40ab80b2091c055924d08ea11ac23890df248a492401d959d0d8621ac24382bc815701640d790df0156021404182bd906a41b2055c03b0136493c9068001234202ac96d8408835f00048d0920d00d6026c927829d049e22d443188b310be02542398b0d24923bec55195230c1a490c23c84870cca550c21d8835112a107a09ed0df000246849228b0d0ef5026e33882ad01364f1207bc05901bb00ec037409d82ce01ca04dc5c5274601ca000c00100930c044db4001800205d491f920d00d60fdc1fc93832df2082c41283cb13110006000936921bd000616c923f02ea401404a8f39249e0004b28828d054e48348f180e101be037433392490092027404d82f708da2c3423a91fd249a0c2c0d780a924865904028965f119a08fc46288c3027a1ae449088cf08460af41d480f6835f10ecaec924280930004b288175054e478c1468f39249e012421d92430153016c76680be80933ce4927920d0066193420891e7121e0cbc960964105ee490c19e8d7080033ce49278175247a0004150920c80033ce4927800101520a9c90691e30cce2a3c02440a99e72493c01f806f00b6490c21d8cca80930bdc8fe4001808e3ce492780010876490c9068367007e3b340364001a41a0bdc00080071e72493c16c923f02ea48f4803900523fa594415391e311360c2c333804d0092237c47288e711964b0443b89a7057e0af413780a927021f2435c83a906be06bc3ca936e9753513c97f8b60960f1604a06421ba2760aec91b8bbb0876558c92141758302086a055c64f043605d489d806b053a02ac1da8cbc84373e040398fa123420aa492780ab241a478c4d388bd0c8502ae055960323c502ae90686670156492421f8fca815748343338267053a193c03580ab0d261c2401684d916da52acae340ab849e22ec48b864f0876490c02d8b07030241b489d953321be33f49228b0d11625af4929400f8b4a015400780ab03a6086a5d3c091103d2e960e18a7a849b344468a8d271a422da41268c02973f1f141ea94b2973b00dc019909893c3033427d89e103e12a4e29892c292c30c0c4b0484990922a4c5224b9b8cde30021b7c54906dd2e5e6fa8864972b17cc2f88e8897231f0420a4b8b856a01ca5c4c3e90e2122c6018956d163512f625e8d4083eb))) (q (ReplayFast.packedGroup 6 0x54518875f026d009600e80250dae1b4442586db0016005437580fb23921d6c5908e3f11ee2e243e340259096002c0128a19198a1c9a012c7a70db634d403590cb00474d443e3401d8db62d2a005c00b003a008c01286db2b95009600e800b18761a7432b87190e421c7c00a80250da6420470a8053041608341078611099e087499884350939014e61d86ee804b002c00e8c3b10e5008e00e800b18761a9c1678a4e803b002c00e852f0d4e195c38c87210e3e0054011826501fe09a439787010f1205dc2b740238e3e002c00e852f0d3a195c3908015004609a4323859b12e61b0c012804b03c60faa012c0fd0ee24c12011c6a70e3e002c00e852f004651dc2b74023802a1a74353800b003a1c6438f840f0f02227c29787c30cae008c029802526a9014e2978b450bca30040a3811d024605cc0e58052804b002c00e880d03c601f429793790bd5008e3c08890803b01dc38f871900be009400582b104ca005439086570d3a007401186a728ee4d54726857106fe5a141c8889f153e093203bc02500161a9c34e86570e321c7c00a947726aa22a4025405f802a1c7c32b869d001600944b986470d86012e9569355106e0ff2012c0150e3e1c8432b869d00161a9cb1b880d004a09a432386c30096017c3ed83eb2d86162a02fc71f0016195c01280150d3a191c02f81dd0bee0b0c1ff405f8e3e1a9c00586572c6e203438c80250e420054134869d0c8e0274361804b0e5e133c308836f092e0fac9bc94df02de0a4c081819b2301012e0e883eb028a067c2f4855529be0782012c71f004a082c02f40258016203438c871f081e1a9c28f8657002a1c8434e82b1003a008c025802500ee5b0ca8384b5118d01de255820d00bf5b0c1ff40258d3a017c24b828d0d3a005437086a7004a133cb619378804b00940aa856f0c7a15c2012c1a30f6e01dc2ed96071176222c0498ab31bd20092049ca71136a2ce203bc7b70bc22b8c28596071176222c08a8b388097195c406804b02ea51dc2b785cd0ae1012e13283cd081e1e04751889128c63d5c24980110042034cb418053154e184423b402385b201ac04e80990d86191c37381c304ca203404982e4803b002c158828d002a007401182d900d60a44846909f1692436a011c04b003a0ac438c871f051a008c20783cd04ca0a94718908b214242c42bb96c32145012e00e800b05621a9c32b8721009601dc8559095014a2ddc9b2910c803b002c15886a70cae1c64390871f0cfe005400e804b00ee0294406811f0da609a41328b8f0502379c41e96c3055a1d546d08ab728ee304a08fc6570096345a052c3071a2d01de390865700160ac4025859f0d4e1a7438c871f0b3658dc1e682650502371c68b86db1bce20f403b8ddd014a024c24b8dd9083249d48de8b77229d024e0498a0d25ae09d413840a580be513c04940778db6379c15b80150f0202946da8371210231aa025c7332c6e0bb200ec00b05621a7432b87190e421c7c146801500960b64035809d0e5e0a4400e86470b361b0c17186cd25f2243c48c891b117a1e3c8c591751b4611ec2fe9188803b01ac16c863b081e09947c68ea311e2203400e82e5059a2b12025c2b10d3a1c6438f828d0046103c1e68265171e038463888f117223b9c00e890f231e460c34695608047002c34e86570e321c8438f801504d2191c3978b6f1a6a1b0c6988ab90a922f9a00ec2111ec2427c8c491172326460c21c86730366012a005c00b2db61c64390801d15c6034c5d388c6803b005438f87190d3a1a9cb6d80230e4209a436d8657057a0f34132801d0b7e16d200ec01502ee15c43c0889121020072011c00b0022195c158801900ee5b6c353869d0e421c7c146801500460af408f86470b3625cc361845b13d643ec00e812109de04940948733062e020c3bd81cc825306b4344412580d63522090c6c30d6a1004035828d08d6480c93888cd055a47a208fc719002a1a747c6871f2db61a9c44f87488047005432b869d013a002c008802100325b6c38c872115c6138457c81a51f19002eb6d869d0cae1c64390871f002a047c011809d05621adc090863b1f1a02b40058463024a2b8c39a88c717ce0f1c16641259f1a02ec38c87210e3e0af4092873304ca296c2bd4125989e13dc567826080171c7c32b869d024218ec35b96db0d4e1c6400a866d00150486011811f002a195c34e809d2db61a9c390871f12e6138415e801d0c3651dca744023823e5b6c353869d0cae1c64390871f002a02740908569113e070c75184e10d860af4a28802282430ac400a86570d3a047cb6d87210ec6191c2cd86c303d604940948121027e075457187331a2d07ae34e876312e6195c00a811f013a5b6c35381eb0f0608bc3ca4783adb6005432b869d023e02743b181eb12e61a9c3bd87830f2b4ff44fc4783802a01a4033883914911dee0b6895e89c307ac00a869d0cae191c36187210e3e13845718215041e0dbc5f34763823e4d447c6411f8e3e420435b87210e3e00541348719023e51b42df411f8e421c7c00a82690da61c6436d96db0d4e1a7432b85bf0cda00742318763057a017c57189d5023d19b633683c72cd51d8e36987210e321b6c00e8463057a125c571411f8e421c6436d80150cae191c38f811f0ae228dc052866d08c604fc4504749a8ee15c239ac7191251) (q (ReplayFast.packedGroup 6 0x384011802d025245a4090915f02be10ec8a98367056a16b40b981471c6105ce094916902be10ec8a9812122be02ac011802d015244dc1b382b51df64564235958122cd057e090915f025245a405580230152448401c8655226e01ac0708253116a218c45d89171166217c4bc815f22a619940b98537083e11e426c4173aa861e34285802d26f215a20afc0a9224200e432a913700d6038412988bb122e25e4090915f025202ac011802d06ce0ad42d68147ab020c52090c12922d202ac89b81ad0e16374a011c129004504764fe815e804702ac08e81af0046426208ec11d0152048415a80ab22d244dc0b2806b0876454ca2785ad0a921b9453f83af135e14d45754121a2d2038489b806b06ce5b8c65a411d81c244dc54c828d015604748af81af2132008c090913700d602ac5b78d47065e34141548b2e824302ac0d79099226e01ac23a84070dca137c8b385d91a3504760549121226e01ac0d6811d1215008e01186e4823b02ac239846708e21b9484c915922ce175c05d40ab8156016c08e40ab815604760e59152815702ac07080a9224204a48b48121213200ec08e843f20da33e48af818102fa05b489b82b500d64a742d68e310916051c18a411d8152448408e890a824302a4890812922d204848af81ad033644da090c0e1024233140549121025245a400a8723226e01ac3c88e31116a142c43181730cf60aa4a27929d0b5a227c86384d309160c542b9961b106905ce2858cc501c204a48b480a92242193c3849125056a199c0c086910f1a15cc2b784d308661e14599412186ce44da070c12922d202a40b991208157072c0559153051a016c6628cf901c2067a055c12922d202a4890864f0396454c02d8cc501c2426401d906d0242459c055843f22be548c0be816d0916051e1738ac881c3005407040ab998a016c00a80ab21320386239915f0e460382055c0a9224200e4094916900b60054384803b20da04848b389b3116a218c3498663086610d40a381db0156457c0be848b089227fc56441cb8152448409491690e1244dc0a4c0390c9e01ac14e8625076a357209ec089002a00ecab3802513f60b9a070c47508da459c8ac960b0d86120c7688ba4815706b4055909908e603845da40ab8da61b6416c801506060bf48908039226e06b4094803b22d20a7409e890b0cc6199433384670c8e454c892915901562d8404482a9029106b621f812922d1066e32787911176245c9cd4173853a44da054c12922d244dc05481732da610ec8a984e506ce016ca9280be82eb016c05f4173815204a48b4843f02e60abcb5b915e82e702a489b812922d20d9cb7140a9936e44dcb2882af02e60a34153912506020bdc895830b0606426403c812922d2199c01f80a9173a454c11f8b3701de02843d7941f18bd05ce09491690c9a44dc17b8301060644ac8a68b9d0822243c46596d3224a0c2c61b8d8922b2177418e412982e605d48af819b025211cc23884672132459c8ac86c32ae6161c04d86ac825344dc08e8129033605d48af836722a647cc21c881d1506242a070c0e1226d067e01d9098825305d48af957722a610e4094915908ce44dc0358cf0825344dc0ba915f2aee454c21c819f053604a20cfc06b121611ccace9098833705d48af828d055a44dc89286431166217c960819b2aee454c21c80510cd21d34b37915925ae44aa0cdd137055a449432188b32582232c035828d002a52ac005819b21324e74895830b2c82271c8a9915924be19bc361819e833744dc0ba915f01c211cc5c741758e4205d414682b1055a0acc8909137224a452432188b32582066c4609533035a454c02886692c822b44b37830906b20d6c895800106ae0edc5fb8528835b066c0ba82b1224244dc15691250c8622cc48d8721002a016c5078c252aee19bc836915908f2426403d846d08a21ad40cfc65711921b7a0cdc1750562448489b82ad224a190c45992c105660a34390817d031a195cad586630cde454c02896412cde0c24895834d07ed05d63908127031a01ca0b9cf39224104a6b619148824b00ecb24412188e211ac8af9159023f120cace411d80d644da081c6c30b024bb418980210a0e139c31688030e46555a07fcd852c2e127c41681fc815b02b42e385bb190d02b65288e68814b226421d877880fb2bd40e140778cae318c3548a812885014e005839f0e2e1bec82e86b2804b41b4ab8805500ae0b9a00ec025101a393401285d30bb21fdc00e86d70da2212c36d800b002a0e7ca3b80530e362b52029c72723921bec98d805f167d00960298b890049014e4259476804b002c425828d0db6007401280530e4e01dc26b807d013b0054358407d8016212c14686db003a009402980770dae1b4403e8acb002a0dcc2b8407d8db6002c146801d004a014c03b86d70da2005403e8093946215c203bc00b10960a3436d801d004a014c39384a1002a134c03b806b0aaa594c11d816f147901f636b86d110961b6c17f86b90cfa02b203bc00b10960a3436d801d004a014c39384d30ac654ccb12944910961c9c26984a1002a1554b29823b02de25d2029c7090e361bec0b286b31642014ca268ae280a7434c918922123bd009615480250e361b4436b805310960054a3b8e4d13961fe456a40258da21b5c029884b0db6002c8e4802500bf1c9c37d86b280a7) (ReplayFast.packedGroup 6 0x121c242884d174e23242558cfa803f540400f93510316134c372418b803e33bc26c401f8926060400f822f02da00ec41c83e526ad007e0c0856319de007ca6d855d0ace4d441ca87690912288c7b5944d0bee4d5c71c8e3d1c6a38dc7208e230b3e0f4427181ad03161072244c16d045e0d3c3078c44872b33bc2b3935106c105063c9958913cd007e117855d0282007c30793510ba2018c95789348283007c2ae85d126a2183c0c984f6803f1574117944d003e08542458160803f1574a2684510c26158c9a8822f0a0603241ca806302fe0504244853f0b2e007a281d44d0c2615749a88193032a13de02d89348767002c03b434f869e04fa0e7c03b039e0eca0c7c01500d2019c0c744e7802a122c02d818e84070dfc2c541638452262c4c688930dd2058c101837289c341740f04289907e5422030c0610511133e40480f50af912f630a8394896702acab08be6896320d455184fc8953390c5dc84a91c6907063d88523038112ae3e8830c875714641d5447b80d6340c5b6832f1a7510161408b691a2a348c688868518050fa610c93b286e708a4075433fac3e1a4218fc56708090b1e1f480ba84db0e446d0839d18260e7c1408de3067e2e3a09ac13506e5067e3278a24826f005427686a710a21bf43de83cd144e09e4984819f056904d618f81371bca09b409a83e507ce304c5c7847b2a1e0e7c10782c7092f0bec9f8447b84da04dc50d8da1050222840b78de3067f1a146e3431f84da0e7419f413584da3b3460981351bc64d5413687fb026e286c37e885903c2495c25082671b423784b6b8280834f1bf40944135a6aa378413687fb026e379450d85ef045604d4a5581a7130e0c7c9a88c6b171e36846da8dd9030e0fbca08431f8456069c4c388470bde0a046d08db51bb2379c3ba94f8826b09b43fd828104da1c24133813714361fec9aa81352dae368209ac847026e12cc5e984c90e1652ac09a8ba2858f01ac163941f1a2d0b1e19f82c710aa0c7a163c33f058e0c7e609937904da04dc50d82811bc2368455d94f0858f0cfc6098c6b026e09b450d8da126f237845c78f9106e6391409b83ff041e09b418f86a5128a0b1a18fc13906e6391409b8de5171e0ffc10783f915fa4de41368dc712c611ec1948b6b05f60c7a23dc47b1d062abc4f2434ba0da0c1a0c7c22f031d0cfe19f952504d90cfe09b806b067e379468b433f80d6345ca0f826d28ee213ca3a8de7157637846da8b9f18d509b66669423171e0cdc6f1413780d6345c59e86db1bce2cf4677885900d604dc19f8b8f1a2e35cc6098de1140e08a4970935529be31ac03f828107b236840f0883d1b6a1dd409c84d30f8a061c1368dd8826f04dc19fcb8f0b46333209bcb3d067e04dc2bc8280826f0cfc59e801500d60a044ed839f1a2e31ac27683d9026e36d43a385f8867f2cf442c806b0f1a01fc0f084a1067e2e3c68b8a0707b231ac95d8db4867f2cf442c878d00fe07842508cef1c9a1c441c88b8f18d635cc6098da1018a0fc495d88f9027236d419f834b10a6377a249c85b273d11ee0878dda826b099c09a445b845218121ccc56b073213fc032960c88a3120c56f444b8a86225a21bc28d00e61094365442d86b24c62212c28d2ca110661178860879f0a349b643b58e6e112a0bcc1790a490eae28b802286e701ac68b4371906a01b21b7d6c104c104ee09d93ff28a90db656384bd189d0da691892112b2a48ca1abcd6709bd0d363c98022864f019c034802a862f147431f43138e6e4ea217fc52d05fe558431a95e885ff548c24584892bb2183429685430a96152421482ff06da0c4cac38aa709f603d43f985e10cba1b82189c52d0c1a57642a195230912152417f836d0916169a17fca672c350636306852d0ad215aca91818d0df613ea176c7f30ffe085a173c65d141613ea167c5432b710b0e2a182c2859b204481795d920490b0e2908503004229ba15ec5370e6202d2149c51d05250a960798a5c85271944078872d2bf90a465af84a919b909c61938df484d306040124265896259b20f2c60d03ca09920b3c08d148e1182007c167001d09964058ab4801f003ca6442618c9a3572123c2470e29034e06988d6847f1b64016423b83a6196a10ed61515ad071e02081c683fb320c58041f790021fd20f5c1e1198503f607e836883c3002c39341dd999635c41958b8c83b72a346e841d59bae2e346348d15140a373a0e8c6fb15c507365608c4f196e2d620e5c2fb1b862d0a0d6c843107e39b20a3c14715a5067e17b89b683371524493417384224632049c3c70125057e36282490cae1b6c005871903ee026c33887d3137e0eaa094c00b0e2d038631a86292bc502ae05586330c5204a4371802d28861c0c463820f092e10a433b866f0c720384a4c8a7f0aca1ee2094c0ab0e06125c214842d0cde10da090c6550c9a4732055c703092e10a409084250156048438188c70432083c10a8497085219bc33d82b50c6618a433d863906f615a41d9803d161e18e431a86330c521b9c1e79439025252fa0a3cb8d013e31a2055c703092e19bc0a380ab00e61c5c4b59442828f1c0c24b842902421092094caab14d5048638188c7041e125c33b866f01c25524a2140e1909a0ebc30b40ab8cf619bc15a40a9aaca160431d8ed90a0e400c12f4023815644dc03580a92242))))) (q (q (q (ReplayFast.packedGroup 6 0x22f44e3824f06163bd477c82a706cd086e069808705b201140af8f071e4601e4150821b0f26092478686290cbe3bd4128872b2ac63c6a10dc21b02be391436f421b810e3c8c0af8f0700f20a84069879304923c3402286d90da61c6c3918015026a208c1558f1f08d6086c78842ab8be217cc2f7860d2a463b6c0688ed2849310ec4f69034843717d4241845109ae1554755415f808a01e4043823f005a04d4384815f03261c8410d8f1f1e4611ac78896871dea05241ca8f0c843704d423a846d20fe415c0cb8a892d0e3dfa0cbc43b072a410a0c9c94308ea263a0afc02d0da601e409a8045010e034c0af894308da00cc4a081930b0e160449d970b0ede257445e8197132e07ae005809a832f10ec3c888ad09ca256a0c9c01508ba118c37d801100422be4201885903d5057e01686d3161608fc022815f0e421c8c38d860d002a064c26b40d1838601f42c38a390b0603420c9c5f30bde37dc700807d0ab248e20afc60d140e179a068c67b01a1011603c8087008a034a0a7c65305362c6a022c0450a2e144483981930a16040496140458a22142c16c804512863c6c3068103026a3c44203814f1dfa5c5c499892d11a224744e3830b1df216b478690351e46195c3ce414f8be217cc2f782490d8a065a022c5110a3a142c022814f02be04d4203846d04363ef40818fb6843703d436282f704363d2c829874509ea3bacac8860d090e161c26f81690555086e36285f10be617bc306819789be0d5c72f8e590db21c8c2c181c282bf259c49d813508da2c1c4a0414f85f6057c4b340458a2214742858045029e057c4cd893b03c60a1a0afc80d026a11b40b3810302be3d2a0b3c80d1e86057e0f1954e829f20448158103026a11b48124045856e144428e83d1060e0f4407a82b7029e266c49d8045020204d423689410d863bac9768167103d053e32f80f50a1617c42f985ef026a101c236815f0d86040c7a580450c1a548caec8e5f1cb211640a7415f81ea17cc2f790530c1a065c26f83571cb21a3c3698723038501e616c808701a600540af82f706023bfc4cc8fab1fa601e428585170a3a14447f48f351fca1834a9180450202040c26f8357148e1c8c174849e80f300cc32880791332086c7ed82f91fd21834aec84df1fae1c847f6836188760c64195d30d20690be60dc84750ce9086e489947c82bf021c0698eff1ec6057c10d84751fd1086e4cc82d91dfe057c2368fdb2c0e0be43908fed0e1222d4431865304363f3c3c9829f0d2e1a44203868085f356044cc421b8d8600542fa85f30bde08fc0168b0b05f21c6c391821b038638042698dea843717c42f78ed10b0e5574703415f8ca600c416c86ed1fd2581c4cc88b31176246c48b95ff082a3f6c285851102063f92043c15f0606086c7b180d3060a26644e98fab05b2021c19584df1fda581c32b88b312365c5c7ed9573078a555a10dc15f060a0c0c16c808713a617bc016821b12ce256c4b69607053622cc48d9717128256746e18d2d16c63b343fd8e4506c225820d7c5f10bde11ac2e441938a2e14747a7415f835e021e4e980d3010e1c840af8fab1fda064c195c303060a3d8c7e98039138222cc42f891b2e2e3f6c08f8fd7064710ec81a419382be034c05d87110176077c79a8c3b1fd2064c9b48f628327146c1918125051a2b847ed415f8bde01ac0af8d2113a6021c0af84d7026a1c8c390871b012a07ec40b85f30bde0c1436c86d30db6064cb26832b1c5e3b54a848a0719510cae00a81c3078e01f451c867b052b07fc3778a07041a083cae8946d0aa60f0424f41938be217bc703415f80d634b404384d32b3a034c2fa85f10be602ec6a78d4d038a15542ad8d551a961d2c6a9408793a6259c4cc806b02be215c0c98165010e0784393894127425c5c4ad893311a222f44e38643061220744bd41939a5a057e4cc89d312ce034c0af8303060a256c4088039138222cc48d97171282567437d81292b3a1becab980890da60c1438b8cef140e393404d946d080609ac2b9415f80d617d42f781651aa22dd46e18d0b065604a465d4087aae635fc05d407185fa01c4b59949c80e301ac9ce8e0905fa17d42f8807101761c8c04384d32b3a0a546a740878326059403585f50be217cc2f78d511abe358c06c85a70fba4c7c804877d0a9901c617e939d00d6021c2fa85ef02be354406c812500e1057e17e81650d8a4e7442b83cb2566057c37342958fba5a820dec5210205034e0de88fd01a60f9484383ab20be0a547c3803913a63f24b8b8ff10a7224ca0decf270756417c23681bc87cb19bc390895109be156cada43ab81a60e5447e429581a6016c47e8245007e0eac82f86c319fa120c435808d097a135a069d04b01a63e1c32f9687203e0eac82f96d31fe217d42f98fa7052a28fc7e482f706a10eae7f8813508da4da479340d3a09623f42fa85f301a6421c32b87210d323e9c0288669084e248c45e86431fe1034e825843b206a247c42f892f121e4dcc4bc80d320be0f94b8b8f2713a63f22069c0d3210611d41d5800f1e4d034e47e850b0be217cc2f78aa32a4618340818485090e396472f8ae920f620d406985130ae6008c01e87d887cb1954268439599fa0dce0468ba6837b04d47f840d1ac1a03420aec373291205720d6c6e5037a29fa0c5c7210cae1b0caab84d909be) (q (ReplayFast.packedGroup 6 0x53c78f85f30a32023415d890f12a65c1478d85431cf902364a185f50bde11ac7888cfd0906023404884bd1d51053e0a785131e36250c00181bd8c1a1cdc4038a5f2b36223c38d84fa829f250c001814f1e1a201c2a08f23035f10ec195890882cf1b040f6414f9286040e17f800281a704d477f407b80ae015411d40798be617bc74540638bea17cc9a340458a86120c218883307da185403140318a7a4e62017c52f081e0f244dd8820800700c40698651000611b410d8517005e04d47f4402f81a61944018800304361444268846d005e01142f985ef00f2266c7a5860d15f63a2c08e85431ea610ec79f40798bea17c4018800308da01ec227893310f2034c328821b0a2200cc03c893b133201ac081955e810f04d44cc407981a61944018800304361444268846d008a17bc306814f15f604d408e95810e363fb47f282e908763f5a001c08701a60114018802f1de2000c28b8f1f0a223c6c08085a08007250c2f780031e3e18342978d5700d63bfa001c5f50be217cc2f7846b0006243c48a885f1236254c4c0844f089a5c2c2e480070c3e3c6c3f0842700f23c32001c46b0ca217d42f88241082a3bd40019663089e3c2c49887e5130206ba0a7c72310061b92018c02f00623d0c0a79713206d053e018894101a601140438f11005e3d0c0a790570bde1834297816701ea047482d843b1c7634e40518bbe823b195c3908be905be5bc408e414f8be217bc4d884750a2e243c48a895313025c2c2e590530207068c14340799f1a4ea2017c031008a021c06985f10bde06f41508079005e040c28e8361206e053c82b89b108ea09420a7c59f021a18340a782cd036608f40358fda847b17c42f78d631aae2844627414faa46122c30685ef101a506c7ed968300d604d45538abe8207034c043804500620a84325810300f1042e2f885ef08de5c1a03cc2a1037a3c4403c88b912625c5c77e86c51dfe01ac0af823d25e501e628e803706c23c342f885f30bde25645eb8f1b02161c6c3918eff00d604d403c846b1e3e160c066853b0a9e053c217410b8be225645eb8f1b130223ac44489a90a3a00dc1b08f0d0dca0ae43f081af1e3e4c2c78582931e06042c290854327110a860de82a105563c8a150c51d05420aac82d425184a22452155c7210cae2e0c16f96f110dd0a86328821a84a306d444141bd9286250432881038a3a086a018c045010e034c01889430d8606f44cb82a10fc2040c4c787f71006203407a881104a21444155893b0572160420786fb08b9094601986c306c222b412888b91392256c32f925f00b62e92150c0330d860a844c786e71f1a197c4ad82ab06c222b44cc825111721e42155c51d0a22266c387893a84a32564b858250854317c42f789b108ea145c0818919122a1f9445e89811022172c0da899b2cc6256c3c88998837b1b0c36486c30fc2040c4c787f703d64a9a018c6c3008a021c0698b83037a0a8432f960b0061040e2f885ef136211d428b923480633bfc7f68f631fae00c421d83610ede142c28b8fe502063fa2150c6c317061b8c3738fed002a1c8c38d86c30be617bc1b98cfb2c4a33f43e884d31fae070c21d8e58837b1b0c0de837308c506f602286c302be582c0b2806b0be606f437287d10542184c30683c5019a0aac1608b731ac20cbc68483dd14290b060b287d10c260334035855b0aba1e2420242ab8bea17cc6a6854516250a86022806b0bde34820dec04500d617bc69086c309a60dcc230415f82ca01ac2fa85f30bde1b8c3738723002a01e43e881c31a9a053e2698d5e80f317d42f885ef1a9e134c6b1404580f20b6404380d3008a057c0de894312da194410d89410542265c09a8193055624ecb85872b12ba254c44688bd1372053c4ad83011022511c3a8899b0f1a0eccae442ab810e1b0c0c9837325d90a860de8045010e250c069865104362504019815f12da01e41b088ad026a064cb868251858624ea10dc46d2bfe24aca3e41bd82be011403c80d304360be40198251026a11b41d881bd20b6403c3c98361206e5c3482982ab0b5a0ad41b342498ca20c649a789110c4226820dec3b1043601e4069804504a204d4236847500660be40af8249037a40c41b082cd2041092680d8361058106f61d880d3008a086c32882f9049206f483b970b0e5625744a9888d1372511c3a88f530f1a5552124c3b101a6011403c82a10f260924aec970d037a40fa1d8c21b00f2034c0228251026a11b423a80f505f2057c043907f2032415c15087930d860924821956b09060c1c32f83b1148a20a436f43b18bea17cc2f78eb11d56155475c425186020be410d815f008a01e409a847508da094480c8f69201e406c544843b058357648054251843601e409a846d08ea0c0417c804505b2034c128907f20b63e0c0a788b312a65c2c0de907684a3086c03c813508da11d417d830107a2011416c80d305421e4c12482511ee63dfcaec8f6e84a30a843c98249026a11b423a80331036080440b814f04a227c445988b90c461cac46589a90e9e1fac4e7890307620b047e08fbd1f6e0b0c7d942ab8cbe03d4a9195810df61b4c391882905550eae32b880d00ee1b7c3d287b509dd086e10d82f982be0bde9bc872109bd086e043815f1e0e01e416c80d31e460a843c982491e1a086c36186c51e223bf4b8b893311a2) (ReplayFast.packedGroup 6 0x101c22b848505421974651818d1a4a091c03e40d5805e009c04680d5025e04d47f481b51e6904be046800308ea057c817845714d9048e0da8fe881ff04d40138f3481ab009c04681b303723d3a069c02701a607bc00185f10bde197440480ff0dce03543619451058503fe0138a8b01a7000c40385a90006197401780f90baa0aac3f1872309721bec16680150476034203cc0030be217bc7488e5f080e19aa017c4d701f1009e07c812f09ae064c09780d3004e057c00188072c3617ac11980f90556078c07a865d037a1b8421480fe804f01e4119812f01a603e4017802728720d5c10a85f50bde39d400187372752127a013c12f0bde08cc069802f26a638b40c98e81021a000c3a3881b040207ec40b8e9d050e000c03c8737032604d409785ef15f617d473a8101271e08cc086802703f608141038195024630c40ae8bce805f04bc2f78afb0bea39d400180790e6e064c9c7823301a603e42c1802f0bd605a40eb85510cba07f4505849e82d3123427d93628247169c0918a46805f01e41198585025e17bc2fa8e750006064c06980f90ffe0714017848d02d201d203cc193046604bc069810d01f2000c2fa85ef00f239d4740830d06321fcc2ce821505fe361424f4319821a034c09782330bde064c740830d0bea39d403c80f9000617ac17f80fe861b319c2f78e2d00061d1c40d820103f6205cb198b051d3a0a1e1438c94846704bc06980030be217bc11985330587057c74842338be217bc0978ec11cbe06fe2038e90825f000c298823301f204bc00f80d300060b0c306855d2b1a58cc08680030e8e206c10081fb102e17ccac68e7d15fe3a3c633873f037d0b0e07c80d30c1a057a119c12f003e02342ae8232825f000c298812e82bf0234236847520ad04be06980f9011a04bc23684750c1a415a097c10d025e034c00185f30586057c61642c3821a04bc09a802703f60814103815d0be62f2c069800302bf01d40e2855b0ed104be09a80270be207ec1028207185e05745e640d3800614c400180f90d86063432e80d302be1cdc9c792b7058616342c780f5038612145058b7b163a55bc008816926a204ba0afc00301f21b0c0af818d8cba1ff439186de82bf03e400180d3061a12140af82ab0d8619740c688090fe22c7a155c5f30bde0aac72c418d81f2000c361865d03190c36361865d1626063631b86de82bf1b0c07c80030cba134c6928015109a1fc40f880cc81a703e430680f9000614cc2c4830d090e12140c6810d02d20c64361815f080e034a18cc0030e8e17c40fd88170bde3a446188e1f0b0e12b427d8e9a861b03e426b82e98c1a03e2143c3d5037d06360018ead0a6603e40c682872bb25832143c5f50be63a949738e70831b000c756853301f217c42f984832c1a0a1c0c68b95080e3af2155c5f30bde3a2c2038ebe831b3ab4241960d0b0e0632143c0031d5a03e4241960d0be617bc3068e58832714c400141138cba000a07cc11301f224ea089c2ab03260c3407a8003100e19744cd85330e6e4adc174955b0b060a1c4cb40f98556064c18688110006266c22989710a6617c42f980f90e6213c44ae88ef117a552c00187b10f66265c4b68349252a0e9c089430d8006201c4cd85330e8e206c10081fb102e17cc2f783d1261e18bc0f1855f0ace3b5465481bf1d7d044e4b3811312b50b0e29587371495064e0c9808685570c344cb80030cba0b0c49d82ab099e24f2186c2c3127602342f885ef0c9a0ba40c9898f0a3206d43e7942685d31934001865d011a201c293955b05d22504268843b115a1eb417cc05b0a86276453d42e98d864bb40108ece8587023400185132e0a256448a865d0586201c043846d1282555c3618015059a265c48488ad06e6497c02d96251eae12445d284fb0962183cac342cd900e14b438f871914a50b0e289970512ae25fc04685f10bde064cb83898e858317c42f790571e863c7482942ab8f62000a150c6590d8608f4aab87ab14021fc41864287943e07b2128c50f2e0908ee36088070a5a13ec24c42338be217cc6538b9501422f920a7c5d1032a08cc0f440d3800617c42f78e5f168a161c27d408d81a6000c0468ef10a62250c0a7863714bd053e0a780030cba02347788531100e1fc440487fd1e3e03d4235850d1e223c6c3618bbd2b1a4adc0e187030b1e2c74230816926a223620a7c0030cba053c11d808d1de2000cac685431e1a14c44a185ef0a82556c791855b0876393a11dc14f011a3bc49a88286829f034c001865d011a3bc42988943029e3c44361815f04761fc440487fd162603d424289e08477000c32e808d1de214c44a186372aad057e001865d0bea17cc2f787e30c1a201c38d87210e462c5c2f08ea901a23afa0a7c0030cba02347788531128617d42f985ef088611ac78f87e30c1a201cb0c871b0e421c8c58b85e11d523afc36080d0811b02342858003029e2564b8285231e35053e45c823b1dfe19540a78f110d86000c32e808d128601ac0af8643197a3be414e82471d6e3c8a11dc08d0a16000c2918f1b2e0a257444680f3029e3c44361865d04763c7c01b89431dea3bfc0af83011e1606dc08c423d8d86133c75b423b811a14b4001414f811a000c0a7852d1e3d053e23580d2811b250c001808d1e4602462a087b1099d02360a78f1f011a3c3428c81ae811b))) (q (ReplayFast.packedGroup 6 0x1be402f959d0096030a012c305004a4d5426b402580e20c14593871b09a61b643698851002a1c844118a31019a0c1436d8593093e05fc363931f0b6e009414a856a804b07e44384005802a1b641828b0b10a24fdc1ef86f92b3a012c00a86d910a203ec39483df2b3a4fdc37c813506061e34384806b289a0744002929323964a4401c81492a7249cc4428b08800b1aec235928302664712001c025000a000c32c866f0f621aa400589c2800b0094002802f1159009e29182ce804b0114041807b00060094013806312761ecc0c085230a8615ba013c025004e00ec0028003115a3dbc81f87b3079e060401c852326da580c03685730ade3e4c02380550c2a184c7eb854700d601fc184819e804b0014013800300f23dbc0c09603004a1a847c990431e7e3f5c042825080f3009c001805b00c6256c0c0969b0d420aa44cd899912f601e4042ce470c85018e01396c902f605ac224806280f70014013807b12da01c4805407b804e00ec0418045000a000c03d88ad12b6016cad1899b135622cc4a980791276148cab18543059e594c08480ab09220dc203dc005004e000c042808d1e7e14c4ad1817700f62c0a046c083008a00140428f6f004e010c00189ab116622ec4a9888b00f240fc291808d0a3206f4821408d808a009c01d80b7034604540aa85c4810b01c40134083808a00140139047132e3e0c081805b0076195467c907f2b4601b400a8043051a3d4c0aa802b0a32252a038c04300c70054b64803b13f659ec00f84e709ad01169b48026800f001c404804501ea287a003cc832886001a022c4cf0fe207b2003ca1f0cb256d40b38646800b01140178003008a00142918007037a018c21d905b1fda41fc2358134800b001c0228005087600bc83b4007808a001401380071fca018c8298071005e3ef483b971725960c8a031c027008a000cab395e50d86063495640078006148c02280270076010ca8b80b705b2001c9a885408087020c042881e800f034c022802701ba010c7c180030a4617d42f885f3049e4f6c459885f1236018c210841f011a001c30f851908aa02a2021c0270be65b4c0218fa31f8a4d0c7f640d38646217c4cf86650cfe044c00185230e6e011420b80270076037400a826127021c243c684d92ab64d4451081ff016d02a6013905b015241fa043c8350ae50116001865d000a24ec022843b01a6265a022c04510be267c013803b0006001449d8523082e17cc2f7808701a6265c33280dd27021e34aad80d51c96393c2ae89e281bb0a3407b843681ab000c2918737004e556cacd8809131e03d423585191282266c04496250202288457c40d38006148caf740458006018c19180448123270c32c87b10067002c3544005800a14342898027000600cc4cd8f4f03ca560413483fb004900ce0bb88c101a50016002890f10be254cb828090800b17c42f980332e0a13ac274800501de1874209843b01a6266c0178f5281a72a4c001403392aa247401980918646018c0138003011a1ec493d8f2f0a62108a046cf532b7a3e8a019c1af12aa24740318003006601164bd927b132d00ce0d78955123a018c4ae88bd004e00bc7d196d300b23e0c06e8655051a5212017c0ff0005009e07c802f0c1a011404880f9011a000c2f885ef01a611d40198027036a172c4c0891505760e5406a9046804f03e40488027072a3cfa019c08d08ea024401380f90006042c0198f5301ab1ec411e4033811a11d401985f50be217cc2f781b50b9625f44c1898110be223448a94270c32109c004811881a70114048802701f23d3c0699043035e41fc00a818a81a703e401786130122000c241805b1f2e594c9838add0f0e0f342aa8af10fa21d92022c0d50a32144c83980452086034c83f843b206a248c45e808d02463dfc3c88fe88247035428c851320e6000c01783b526f1034e06a85190a2641cc069800281ab009c0468f4f08ea14347a580451e7e042c06a8f52808b024402280f882171934046803308760cac20840d58006009c7a7850d1e96034e39b850b17850246069815f004e03e404680030be217bc04890571e8606d428c82c10b96260448a82bb20b61ec439084cf03810246069815f01f2023400195ff1262260404880d501ff1ec439084cf15390356046821b0c9a009c83f810b1ea5024607c802f0c2a0234069815f2bfe246c48780270006142c06a8f4f0a1a3d2c0488f530c9a134421d80ff1e7d024607c80910005035628580d302be00bc07c80030be214642899073024641fc2a080d526a253642ae8a291925048e07c802f0c2a034c0af80030c9a48dc21d904301ff150cb29848b0895035639b86130cb215043d893e10fa2295423e85450e39034e174802e80f3144cb82402f8be217bc0178e5f037e17c42f7802f1d8217c42f7802f1cbe0234748847500f203e42f885ef0bea00bc7598483000614b42f885ef0be63b2c0018f211c42410c21d907f0aae15647d08edb18820e1480c40798be217bc0178e9100f2057a017c02f01a6000c4038ab4805f034c07c808d0bde00bc09180d5192a03fc643412381f202342f78bcf177e03fe23a815f032e1c8483f40d5811a028409a8123011a028407f402f805e0b6406a85ef011a034c3cb40d5800611fc0af402f81a603e400185f30bde00bc06a8c951952321c5218c4f02be) (q (ReplayFast.packedGroup 6 0x22e44d4865503521e3401940e992a2576c29b806f8d4648b2009c013231a0d7445c89a900de48cc08680e90f1a044c28594d70a2648b439b959a82270d7445989530caa08447928a612ac65584916853701e6313427581a30b6215d4917852d26f2178a074d18d06ba22e44d4923100de48cc45a88631166254c32a810d01d2558cab0922d0a6e03cc289815d09d602d421e86210b621a4491781118e12035629687e280df48c4908918d0caa1e4c0d480e92ac648b2009d231242246341ae88b91352195401b8663002648cc3c981410a3a1d3c38487e12885004e8c680d500b619ec15a8b8b00de0554009811b004e48b206ad231231a0d7445d891701d248743c689090a1618c2065d18d24160dfc086828d008e0d748ef88bb055a245c91880cb0cf603a490e878d0f262424919850b29ae0bb422f40cba46246341ae88b510c622cc4a9837f01aa03a490e879304c248cc38480ca81ab558ca2782bd2459032e918918d06ba22ec48b810d243a242428587e329ad011e905826706fe0a3402382b5231a01361ad835d11664b044748ad11ade4874aed922c808f0ac4918920b008e0c5c91940478cfe0dfc13382b5008e044c905835b051a14b4301921d051e3692023c66102260a9c8ef82af24220ac4146803f0a16144c9168737274a55fc90b803724621934905835b0cce3f7c0268155008e267c0eb8694808f4b04139804700d901361ad80f10cce0e3447d890111fe4b04474888b134609cc137834302221a4402680cb0de6061c1d381ab01aa236c1874113821a535c1579211056248c415391df2416044c330922f06b609148248e45022e3b7c6d28db10ac236ac2dd8da0822f477c908920b06b603c4a1a87670eaa1ca439b8db1068e48b447685fb111616ccaeb4113821a48cc10f863e820f0ac491882af007e041c0f081131c060da2089d22f0cc21ce40f784470ed64d4400e8809242e06dc14081c918d1041e15882af03ca045c0f187390cc20a9c1cd83530042041c2ef88350fe6044c27d41178f1a0a9c1589231055e48cc3258197245a03cc28a81a9137a222c0f18155006e045a0f0c2b1055e00fc0f681e103df39743fd41ed86d227a45a641e385620abc0f181e586d21984a6141e385620abc1538197245a144c12281e10cc21ce429685df0fe613ec51586b31b9507861589231006e1e34146803f2466147412481d7a95229820cbc521032d04963f881248067195c01941c598d6488c62741c197ee1d742944113802a284c0894007800e3b5c3ab8944837f0ab403941bd8446089459d41b98c6618ac019418b80d6173c0478d231806286c3428d1082e30f0c2ca8599042a4d843824169a45a48cc8c68169226100ce01986ae827b0a74327833e813715942af9388811344b40448165011e026c32b82ad0316002cb15831d08f5026e8968135011204f404d9140827b451c89681350112023c14681c10e1204f4153912302e2423c2368475227e45141a895d9225244f4185836e82e30224012413da28e07043848089225a04d40479119056a052489e8efb227e11b4012908e824b1ff4066409b88e6119c8478125227d02260e2808901364502044c1b908e6119c847913f060a00ec0448408813706e4039813d013612840de89611522423a09ec01501361b6436981c52a6601cc8968961026a423c239847508da45048a2913f0e461c6cb128f5709a6024c066409b81360a340398cef02e206f204dc09b0016070204dc2d905ee450409e8cdb097e0a44b28809a831744b400a806b03ae0a34005813d228204d426f96f5031611ac89f413d837e10e4233847108e644f489f9145211e19bc266813c83af44b40398367227a10e48a087210ea5071667781c1a6f206f20dfc43f0872451c89e866f170e576c048911918da38c20dec4df157645020dcc1352259008e03a8022811f508cb51405d811e4ac402e8a14811f023c9a8832480c30a34386405d80ba0f740308dc3011f0a141b28cd909290186367808f077e01820dacdd3066e2e320d7caa70a69067e9ce82d30131011651986d10dae18d40228a44832f141427f9318812f05dc04b41958536548204dc0730ace049c2ae823728b65bb40d884b31eae026a0c9c6c5129e0b520c7cb2d2a1906360058174830b033451c8a8682ff128425d84b709c2215c5cc417b9012111a0b4c03502d105ae2b783d30ad105a63c788bb111622cc4a98bdd17ae16cc97a412b807a568c060812a82cf0b64012415f81824e0a0aed18d150a44c209dc85909c104ce42b81e0825f4de426b412380161ec432c8e9f0ece5b0c03981f70fcd04665b48d2119fe08b4561950c822b0cdc2648845070e2e04a7141139442036a085d45f171504261c88072820719e44a391d482030c241518a1281ff0ad402c885c8007000c22d40f9800604ea07bc0030afd037600188a281ab000c45340d3800621a2061c003132902a640089f2811b01a40b58838810b56f415a4083845e07a47da8215031d01ee005818480f30b7c32b860880c701ac37b404b80961bec1b98b7a80971b5c36d86c3002a24a451881e105e100be00e8568800b0054002802f0eae01163f882e6805f00bc002865d10a21e8427786e6805f28bc3d98005800a00960219516800b0c147268025002a1b6418286db10a21eec201800507be) (ReplayFast.packedGroup 6 0x15b40c2807282f3059c67a41318b7a312207ace45011d02ce846851d21b50106059804102ee2d6c002856e816716ac058ca070059010602085ab008205dc0984041808205e40ef80f5016602c40e981772a0229641fe8573104e071c2a941b9805609dc37f4109873a04220c9c793239d050e31c8192820b04140a1419580d606520a3c06b028d06de31a8476815f103c05741b18c7624320d5c82d074906a6035889881fb0b2407e41938c522c620afc54705b90506060840d02be568a060c177166a169406093510e222d52085c1a92642023c9b6807319de4de4a8c8e03188a201470c8827291e06c40a081ab021651740c98dc28357023c039937919de05047019395159a52ac5ae8281198232cc6688ccb098a543444081f4835301cc0c0817d04f60ffca81812710b6137c55d81a912d6507c1fb882b07a20f6445241a986020fda078c6d30db203c441441a18816157c218417182e21cec692414b82960d3c635418d86ce003a091c6c306e6118c00a818d03d6002c38f812300e61c84ae4882d0faa3d5c2c68a3904d61a6c1e98b9a831b1b0c1b984630dce1bec00a8937118201cc15a818d2aba096457c80930e4616da0a1c5510286546a0cbc3cd058906160c2937883170dac5c740a798e62de40538b56830b4d541ce8cef199a061404783d907ce0d540c54185830a4d541ce83a121b207341f3816705021da45ef923a83172d7466b8c4919a633241128288830b34b405d41678ac601ca0add53b247505164209510821f21ac41a40e3a6f22aea070d37919de137a051c13526a220241f18c6a812b2e6404a80e10146378204ac09502ce03865cc8cef10b201cc005814500d633bc5cc8073001643641468c1d04522164073887f112623d44e280e318ea080c9a880e127e64ab41ed89db1c2636ac1578dbf050204e43ba93cf213e5b840ad83410f3d038e0358cef0346038c0878e1281c72e64677807300162164071814589421c9c37d820881c701ac0c28d7b19de0b643f081a307ae43341f580e3082e33bc039800b06f23742071c00f1732031460e822901c621ec49f90cf279237bc2418243028a435a0c2c06b19de1c245cc807300164364146885905b24fec0c284a11c260f5c4db80e7213e21f41ae88d3116a0bbc43182b704c24c246e1929d219d06165cc8cef00d60b649a88c75013e02ec087cc75183a01cc00e8df700ea043c8464173830e000a07bc0f7132505a6aab813e828313740a0415d95c6003a0a0d29f001d045e55d811389be003a086c2b7071d0426048847a820f12140c240f180161c32074c13f0269035e01c8af68157035c24880ab0869012e36186e70dc620140254023ac9e008a070c3910b15032e047806b073e0e7468a8091850201ac0c58b68809b01ac68a404798ee370439e8e16807b29cc68d4035826a003a009c06b001d002647492c106b60a6461a800904e5003e007801303020f3cb61807324620abc8c6864f006a011c3d9803d245a564c8c69131245e08446268b21080206dcaf29216807b003c00983cf2d86060403982af231a00d402385230079011e9189131246601bc5308f24807b004c1e796c32462003c898818100e60abc8c680351e4a2984ab1806f01c248ca01ac0130302003c898850b0a3a48cc3d9856f00260f3c0c08073055e46340079131006a5b0c91889b31166217c289922d2c06477c29b8543243a29849894013a422003c898804d002648c401f803d2416011c919831708d2477a023d211001e44c401e804d0026198401f82630d06011a01ec00f22620134009803d2466041ca96403d801e44c402692310122004a007c177007a01b40bb958b00b2477c02d921d0cd2025c0bb8073051a142c2989233001e032c15882af2462298490887931645032e039828d02e5003e0078b20812f14bc04b4013802605dc5c580592991004e4158013226102469089595020e1c32023c04723bd01beb01851d006e19fc3288437012201bc06584e52319032e4d988b9135254c40d480ca80df024433f84370a3a00dc02d84170ca21d1c3c684e5030246340b989b300de3c9445988bb1172485c34388e9111626a4149920b01d206cc83690d281d3485c0868c4d087a48b407795630e86150caac93890ae2594c28485212aba0d144ef81a1195d01be01c89b31176222c28e865100de31344c280cb9f8648b2037c1a300de2c84200803b060a50f2037c51d1e4a1a1c01c89b31166254c33f81a303020dfc1fa805f183e34bc6d682230a421ddc03740918cfe10dc048801303020422048c67f086e477c28e83590c064874272805b0cfe13fc25280be809b00dcb61804d245a001c919865101961e344b4815500e60a3434f82b10121032e026922d000e48cc28980f3006e06e40658073036205540be82a5052e15d423184010132073c39240cba45a144c086828d00160ac40b48077245d001e0918006809b013409185230f31013679c92330a3a1944b619211006e0134146936b093601cc587920b0ce203a2026d18d2d864844aed921d06ba024445986712582477c0268ad1085a482a048d18d06ba22ec445809124661474089922d019605547ad80ef01e2482c074c743013600ca065d18d24220244919835d1166254c074921d022648b496081bf00e623048ef80cb15a21d0cb09411386ba)))) (q (q (ReplayFast.packedGroup 6 0xe7c9aa9365073a08e41c883cb20020a34a9988c12602132c06d808102a61554b6e8063004502065c291730132051c040405d84fe2e1402e407783e2049201dcb0b0ed100b6016803b00ed01e631a827d028500ee01d8b550cba012a01dd355005a00ec372804b961601e49a880bb002a213c9b6839d07220e7c9aa880d0ff25134041826d05720b7c26c808b12521e2c2aa886d0095022e0b28b2a809715bc26c82b907ba1fe4406884f12522b942a28a15062a305c6bb836d0096348c69b8d5b098e2dc2041c01d0e361b4436b81c30add01e69b6839f16160e7403b801d0ae501de55d84df0196003a02ec1d50501013e02d8a7a80970b6405d806b002a047486c81410c9a29e4846804b0c2a183430990d7289214641ca837306f233ecb1284130aea134c2428487121e11fc0af895321b62f5c86a404b802a137c1ab804b21ae5124027839506f1012e39184d72a9e178c36b86d1009603442b4404f8b72393c2de8c8080971b5c3688abc803f38d45e4804f003e012ca3a8c12809701746bb804b1d06013c11c801f098e543c742405d809e08e442d804b1d06007c50d950f28ee387474286851825013e0258e83026a3a0426181128097007ca928bc9182608a400f800b026a012c74089cb29be55741bf8e1d1cde524425794892689012e5e48c13045204d4262800f009626340b186e906fe03ac0738e4d009e03140e58d76809f080c1b6404b9792131400f950d028a3a145be8e86803f1c34a118a4d00e6017409a9371009e007c9ec804b1d0e4ddc163836d024e436202ec135001e339c741807709b6013c11a93d900960ffc743839326ee0c4402e94aa809f2164027804b109e3a1a03bce811d0a304c08a8bc8809f216442d89f680971c3409a800f0fc24dc426f93790ed2288c0ad403d90ae0572011c03d0045010e005802a8077202437386bf10121f5c4a440378cae5bc403c402b82165afc0158abb09be003c01b8073011e2ab4392403780760acc0dc402b924a010c35284df056600ac5fb83ab006d010e26f8925056600ac32b8077006f05a409f8e4500965be2015cabb026a044a00bc59f06360dcc5774011821600ac7018017005621543c6828d0116286404b8a6113b601ac2068a69009e00dc33c8121056a095c02c88bb1172245c47f838b06b2010c7b5877f030a2c948f980110751010e015878d051a022c50c809717ee276c2068a69009e19e40908a6100d600dc12b88b911fe0e2c1ac82b500b2543c107801710aa1e8402180a9093a0f34af3850b0aae03a41d44043aa1e083c106937910aa20bc0b289f51c8a47cc19494410439005e0158855011600549bc94310252005c1e180b716d61cdc3ac839901fd00ae077884f01164de453080e3008600aca0f938307b60f44035809116d234846938d1302ee020c11687c50b3e1fa2015c0ef10762984035808b26f2038c1468a19012e10345348281009e19e40ca88b911fe03c40aa8ecd00560e241e88d23189e2da469087750d0e08941be8b77059503c62b980910a16004410840ef809e022c9bc8c450ae6142c53080e30cf20244074c06b051a004471840e390b21384530408ba6da0e7c045409786fe025c9bc80b983a21c5a05bca611c9a1c5c1808164812f0dfc071408b81d22982021c043026a2982021c043007602e40088a60809f298401f87130057004409a4021812e568a008c02100225b4c05b802d0602197c50c802b26f2507c722951903822fdc6b485e6805700b472281688043004436c83012d0e3932008c0b705b2005433c81bf14320a6c00883c30da6042c0a082b50f8200ac0278f6b01e226b4010825302fe20c488588b323aa33ec23a89530aea4a445eb92ed251d013e02c810b0db61b6450c804f127a4d8c09f817119f5013e36986db0786005427d82e707be04dc4fa87590e721cdcb12804f027e080c1098c5a80571b6c1b99533027e20c401093630a5a4f5c2b396188043286400a8f6b01e25652008c1bf143202dc00a810b056a0164015801100420dcca99813f106205b40be80d501163dac1838793101a0a044a2831f05d6026c550402b837e042c15a8059016e05043e0867914320a6c16c801502123dac4d68253117223fc0a8815500d200ac077810323e6380c9bb838900fe510c1ac8b108207055450c80152c4a129c09f8831020656540d185670aca1bd42f54151816e050433c81bf1432042c15a81091ed623040a891f31be65894253813f106247543228793128a0d4c55484070bd905467b5805914324de4a0f8e4515761704a21828b070256540a892908213042c05b80150cba035409f81690d86118412387f10ffa0afc8f9807f13c102de05b9369021206fe30080e88373010c54d40b78076010c05b8aad20d9042602c82b5021503a6074802d019503a608491f3002a0604039960320ba40041e5833525be4c244609533037215cc2b8821907d21b1401d969309e611940744109830201cc03f8129030201cc01681088333002c085418b80be12a2095c8c10255061642a90c682f3032412f819882cf07148eb818a826304c49a8813102ce007c039416799ae16ec6684131989204c42e38cd6826304c46688c49109a16c42e1801502f21f44b53816726f21b5c368871b06c633bc45f83a282cf059c62485c3030a159c0394185824e) (q (ReplayFast.packedGroup 6 0x543c11089db00de17fc94f81e705ae0f646e48b8d1b6631a450d8dd7018e061c6cf80f7139901be0358d1500ee01bc03ed2e11ba101be03b81e71b860adca5582671baa275c02f80791ba2367c6088db3050231a495594fd1bae01bc4794079aa02374203bc1e71b860adca5582671baa275c02f85ff1576130452c82d7151901be482819080bf01ac68a805f28ee213c7669475073a507c1ec81e71b860adc55d81da80bf51dca3a8ecd1c06013402f81e680c7399c5df832f1b15017e94f839d283e213c1ec82811076286c6348dd11bae089c6cf860b130e1dd46e48dd316a636ca02bc073161e026a02ad1d90876470a029d19f0876465a025c6390c6a04140bc402f87c2012c3d396b70f4e134c39187210e120f843618483090a0054085837308c6014c32f96d30b6e01f40918a31005d014e02984752146432c871814921d5014e90991a924aa0524930404b86e65892020ccd319822d746d48cd0807b05ecb7c844680771aac18e402da6f21af200dc01f1bee006c3fd870c80372e4c016801b07b2346c6fc802d17260f447018c1700360f741ec803b108e01ac9f2809f10ce395201dcca5189e22bc40c401b98de36e46fc884707a2061c00d402d80c208c4a878cce803f000c9bc401b819e007a00cc82f091e58243c34003809600ec9b6802d0016006402a800300a6067c01e805f1b8d000e001803b003200b402586c505a21c8c95740198c020104001935100763e34a0d801b00320154025802d26da345c5b48d150976015a00cc03b0b5e006202bc00f0502002c59a81190722557453b8ae71a35010600180570082006459a405780064d4401d8f8d26da015c03188130b5e0d4c1cb906c80c7015c300800326a200ec7c6941b0036416402a936d005a002c146801903520b9403182e30772147403c80a5087e01bcb41807680f30a0c1f94077801610cc21a955d0916150c0d7808680af1804001935100763e34a0d801b20b20154025936d005a002c02b8077003206a4172843f030201b400780a52a0e5a0c53e95632aba2a9c69540778e2207642d7808d20d9015e300828100064d4401d8f8d2836006c82c936d00aa068c1468b9710ca0a0c8f080b323f6464c61d82e1152901569b6839f00760594001935126da00b41bf8391073a1c44094812b00aa01ac306824c80ab00b442c936d0722000c118935100763e34a0d801b02ca0e7402a82db004a07a202ac06b0f1627e42a28555062a346a025c04b16860152025d36d00960e7c9b68dc301b200b4005955d0076000c388823107b60ef40648b67142901569b681a70059014e36282d3280e13f201dc0b10005006e00a94d1033a579a00cc02d0006281c01680c100aa4db402b80190036000c9a8800b1f1a00ecaae814f2c4a0e7c3888949154e2d44a2685071666007c4e88d1a8077000c9a88f8d005a030402b80550032005400d936d064e0e7c38888590462252455380230a0227e437d82da80072d94001402389ae2b8c270800e800700b401d802300a615840b7800280a7008c9b6839f00ed008e016936d0046180409d4023830254ccab88023005a4db40298dc6804700b49b6800b0132519cb124003804601dc025823f005a0054369871b0e4601e41b19355060a0c041ec936d0016557401d85550c2a183436d862709420b64384828d06fe14d42df89ad015e289c27c86632a66298cb1280db0192060c140897528921ea43d19607116e22d4470886306761a4c0018bfd1846303c0de80a12bf101e603b861500761554306802d26da002caae872300461b6c38d8627105a01e40b085350b2202ba03cc82d007601dc30680232c0600b438d872326da002c2df8938800708a40018d75090235e2001c22907e2031400180f91b4d01de011802d09ae012c39186db0e36189c01d86d3047e00549b6800b012615c40668077144e01e421480810a6a4c64a7487df07b203f451d86ee810303442f34077819a1d040db85be80eb09e4a55403b804600ec03a8601009600b436d86370e361c8c00a936d00165514599840f144e15bc154878480eb4db41cf802d26da002c1ce80752aba15ca03ad36d073a305c1c880230076135c5a193551aee0f641f88b93018a0a046378da502e636e201dc02d26da002c01d860110b21c5c27086fb0316003a01dd36d073e012c011802d0db608fc00a936d001600ecaa2885701f613844bb88f1037617a2025c39d26d9008e016936d0046007405d86d70da200541ce804b00ea201c03b80a30e3605945904023a6da00b4005828d06fe008c25087230e3602ec1cf8391073a020404182a916ca2304a99870109ae52aca6a85730a160a04126816700d602540d482e3213e43240c788450dba52c2041c02326da0e44040802d0e361c8c1cf8627073a197cb30941b1f1a135c37384ef0f1613bc0d889f90a8a05342f34081a6aa00b4011871b02de1c8c040806b189e4db41f583d1073e0e741c888c12a661c0497d87710502300c5b48d2702ce07cc68f4081805a008c9b6800b1f1a0e44aae935507d6241c05d80811662371a040c02d26da002ca0d955d0176541c02ec16706f1008e016936d00460e7c42c812909c21bec0ae4023817600b49b6813302ca002caae86b30df2400442b84ef07960e7c1c893550472017444e800b02660594aae86b3289a) (ReplayFast.packedGroup 6 0xb60078309002642ac32a80d700d600b487b802f051a00e612988b32582590485b804d055a0042017c04d024e0042016c36700d6004c855865501ae003414682531166254c0cd89270a6e152c2a191070006565c01682b500b2568c08d9094805b441c0038ed7221a0e0c351953f212a4a9486e4013805a004c1578f39054e1dca016cf392216014c0088013055e00e415384a3216e439c12d802d2b2a44341408687007a43741ad80011b5900b60098f3900a60abc70180388027003c0268f390d160042006c00d02aa000c5bf82b100a9003608580132156195406b800d0006439c1c38255116e2384459895302aa3c54003910b005a003c02c804d1182568c3438011004e425419d899d005e513c883815702b20314072853701e6313443d84eb0312034a016c013000e000c0aa8b8a8027003400180430f350036006802d001a001c0aa801300ab00e402940138026439c0068007221642ac14f80d70c9a055412988b510c6550c87b80452e26425487390ab000e442c14f8e310c9a035c12988b510c6550c87b88b312a6003c5c585ad289e441c29b80f3189a02d427586210b6204f40889108808b439c003910b21560a7c45a88632a8600bc87b40058a16001c8859095000a146428987ad22120be4883402f80b62e2c2d695a315b100360aa800d008601ca006c00322164434328815521ce0024855803f2da642dc01c8339134a268c48b89a9001a4254292802e80735b4c0ba801080134434328803913ce0a7ca4d88b3117622e445a90f7122e26a4431802f0b5a558c2a190b70c5218d4331800927521a4486e90950e12141428e92f90a421d3c3f08168805f4434883838312dd00b63d98280804b001c885801d853e0f3c873400b8dca00060cc80010942007c05c400199de011400e8001002a000c36886d709a61bec04989291c990006022801d0e46000c37d800b000212d424f40018006011400e80010db2042c24386c309a61c8c39086fb002a05041b9806708c6024c06687d5004a1db4001801d0e421c8c02284d302820054361848702160004033837308c61bec36c8093019a00944b0931f02460a9c08380752b5a0f443318f570f7e00bc101800b0e1200b409a804d00aa280c23a91be80ab013410182d92c0e22dc470805504865bfa02ac1350e8e080c146870904f60cec1218221014231eca058c74805b142c3e082d9051a00b412191f8805b11145768693134a245c209402584d604b2000c045003a00bc085828d090e1b0c26987230e42005400186e70cbe197415a802500b200b4101812d0a1600043e3804d07e50006022801d0d861b9c32e810b06e6118c390865f090e00bc10180250c92506c005800100b900b6034810e800300743908003010a011401287c1056a0164269872300165494096850b00020a2c3bf8d688003549400e80031c9a01ac39082b5051a01140058709061209d450a93f105ea25941db88e30002015401689a92bed00be085828d003a1b0c391872100161c2400180630dce506c324865f0cba021415a802506e601643e0806f275a277409a9525005e2594184828b0efe2822037c04d04e22a5a031c045003a042c24386c309a61c8c39086fb08f2002c00a870900060b6436c812300c60dcc03393ad12c2024c09a8a1d005d019e0348067021d018e146804d242a483c130899f134e217c45e92c70c4a0a9c8c24053809a003a022c01d0047000c097401d8016003c02681990021002e00a8003003a002c022929d2ca6152c2a1957700b6042cad193012a0e0ad401f8301060602fc20c855d146a06840be85eb00462b8c26b87cb02950116005801d110d002e37d810b02521bec391804f008a513c2a4810b2da6002c00180e11c9a54cc46083bb25fe2ea402994ce808b042c005805b000601143918c45017d013e0668549009d011637d81290215007603186fb10961b5c00a800300b6042c005801d0356069402283af1e6202742b484d302d5018e36d884b0006016c20d8e4c80a7000c15a82fb16c1001612093730a1610fc84a856f0a26150c88340018002467c0cc80010056467a000c001233610fc03140018002007c26f40018cfe00048cd9183026a00148ce804d0cfe014caec919900e211b48504005a30604d423a846b2142466408f805300c50006000807723390006001919500de11cc85080052b2a564c000407788e201be09a918280c701348c1405f8022013602681dd0006017c026808f1c9a09ec107849680bf01340da8cca809b01ac68a805f009a543c110839f13b64b840058b7d0af2005427688d50e8e0f4409a80ad1ba22d046eb404d80be216400a905d000609ec1068063009a000c36986d906ea092c1bd406380be002c0018e4d10b21384250952500064de40358d150602514c260405f80c601dc037807d00bd018e03b8a1b07224de4031406f80d601bc9aa83d91a2901be03580631bca34e202fc0771ba2017c03b806f00d6372468a8b8d1ba636cc14080791b3e031c95582290de2210c6348dd7030e1f1406e405f80be304203bc08100ee01bc02f81e718223794115808307de04e46e48b8d1ba636cc14080c704ca1bc442387751316261c47a80c301a60eb49e740839436367a040c07700de17fc94f805f00d611ec6028d3d14362e8203bc06b1a2a017c608839f17ee))) (q (ReplayFast.packedGroup 5 0x3400195190ae215cc0048017009a39140008abb288600cc14080112a0e013400885430006003c1af850b07f220941fb820b283e0004303842b09ea15d42cc852f003a0bf40028013036603b463b8687251d0076001951906950036000800d0002045c01087a50f6a00740008ab08043000c00c804d0002137c008944f00ca061200ec0031c89006e0008aba801b003408b401980120ad200bc001022d0036000832d0006003400c80170eb21d8408084fa802f005c0068019011e3914708885507f213ec383964505f600ea00bc00d0032005c27d805f26f227ba006c825105e003425a8320801b005c000800d00360ccc26a805e80370034011800d01ea005c41283772c8a017a006c0f50032000400691f30666297a00cc01714820bac000808f283e39146f2885500c20e049bc8331056e006200bc001011e005ca55941f1c8a37940309379007636ec0864019942e0e3a00bc0010ce2303200ac0010055004e009915c801f003c8e64013869a0222007c193234d0026000800f022e00247c09378801f00fc004806d00b601cc158804d002200247c0800d80025ada004c00900923b32004c181007e5b4c587825d19de4de42128cd32a320bcc70187af19965964020400794ae00da002c0010012004c855865501ae001c146800506fe003405e802b0f35002600190e6800f5724002910d212a1474002807326da001c09385650035001e87380132156442c3cd8008800b004c855802d05b2003c00b8015221200641e88005003a42547738cf10a26441c5878007004e004200ec53300621904a8c4005802a4424007802d05b2004c855865501ae001200cc0152212003c01682d9002642ac32a80d7003200161468253121638c445d89170042142c00990ab212a144c88380070022016c00295630a8601a40be804b0156594a00cd0ef002a442400b800f005a0b6400990ab0caa035c00680191c62142c03996430c821e3405e90e680330064003910a8033004c00e90aa802f201c8848015805a0b6400990ab001e009400990ab121638c428c850d212a441c00383130021003e32e800f01aa05a2007c0132156195401682d901ae00ac885800321ce0a7c12988b310be197400a8029100e1ff43f886d5221204fc0988017216e085c15f819700fe003a00bd10b002e11e400c90f70022014496240198032013a016c0350dca11fc403813e805300bc0c6802f005a1e3400990ab001e017c0358007221a1fbc0148057220d00be184802f21ee0a3400990ab0caa035c007806b007100be146802d0f1a004c855865501ae0034007806b04a6249c2ab85430abe305c1c187b30089) (q (ReplayFast.packedGroup 2 0x348c6278abf014e16f434386452521001e001800d000e00640048001022e137c0d6877d289e017a003c0090002001a006c0090002023c08b40098012000c0068e45000229d2004c00109be005400b8009060a006c0028003283e0f64722800d009a0bec5a780df050200040088417067a501422080468013) (ReplayFast.packedGroup 1 0x1f0012002c004800100064d440068007022e2aec26f807b017604d4035804d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39083 : (runProg 6 (evenMask 217) (s39083,get4 s39083 0) p39083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h34 h68 h72 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3216,Z6439,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R (R Z4016 u72 72) u102 102),Z7437,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4918,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2470,(R (R Z5573 u26 26) u90 90),Z2470,Z2470⟩⟩,⟨⟨(R u1 Z213 1),Z3395,Z6692,(R u1 Z213 1)⟩,⟨Z961,Z4310,Z7800,Z961⟩,⟨Z2002,(R Z5150 u100 100),Z2002,Z2002⟩,⟨Z2655,(R Z5798 u102 102),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z441 65),Z3586,Z7012,(R u65 Z441 65)⟩,⟨(R u118 Z1120 118),(R Z4612 u102 102),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2130,Z5314,Z2130,Z2130⟩,⟨(R u127 Z2847 127),(R Z6048 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3746,Z7201,(R u108 (R u68 Z611 68) 108)⟩,⟨Z1402,(R (R Z4803 u72 72) u100 100),Z1402,Z1402⟩,⟨Z2326,(R (R Z5430 u26 26) u90 90),Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6220,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3244 63),Z6499,(R u65 Z28 65)⟩,⟨Z758,(R Z4086 u102 102),(R Z7536 u88 88),Z758⟩,⟨(R Z1787 u33 33),(R (R Z4977 u26 26) u90 90),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2515 49),Z5643,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z262,Z3454,Z6904,Z262⟩,⟨Z988,(R (R Z4372 u26 26) u90 90),Z988,Z988⟩,⟨Z2030,Z5173,Z2030,Z2030⟩,⟨Z2684,(R Z5815 u102 102),Z2684,Z2684⟩⟩,⟨⟨Z492,Z3649,Z7052,Z492⟩,⟨(R (R Z1180 u88 88) u95 95),Z4684,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2163 108),(R (R Z5336 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u118 Z2897 118),Z6088,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z669,Z3794,Z7226,Z669⟩,⟨(R u96 Z1439 96),(R (R Z4828 u72 72) u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2349,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2349,Z2349⟩,⟨(R u108 Z3100 108),Z6280,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3267 63),Z6580,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4172,Z7598,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5047,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2537 113),(R (R Z5760 u100 100) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z300,Z3500,Z6937,Z300⟩,⟨Z1048,(R (R Z4416 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2046,(R (R Z5208 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5843,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z539 79),Z3682,Z7111,(R u79 Z539 79)⟩,⟨Z1247,(R Z4743 u72 72),Z1247,Z1247⟩,⟨(R Z2214 u44 44),(R Z5383 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2956 113),Z6136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z695,Z3854,Z7262,Z695⟩,⟨Z1483,(R (R Z4865 u72 72) u100 100),Z1483,Z1483⟩,⟨Z2365,(R (R Z5529 u26 26) u90 90),Z2365,Z2365⟩,⟨(R u63 Z3126 63),Z6335,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,Z6628,(R u65 Z128 65)⟩,⟨Z913,(R (R Z4260 u26 26) u90 90),Z7682,Z913⟩,⟨(R Z1920 u102 102),(R Z5093 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2576 113),(R Z5780 u100 100),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z369,Z3547,Z6971,Z369⟩,⟨Z1081,(R Z4564 u100 100),Z1081,Z1081⟩,⟨Z2083,(R Z5273 u100 100),Z2083,Z2083⟩,⟨(R u118 Z2801 118),Z5870,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3710,Z7159,(R (R Z589 u4 4) u44 44)⟩,⟨Z1364,(R (R Z4775 u72 72) u102 102),Z1364,Z1364⟩,⟨(R u108 Z2280 108),Z5405,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3005,(R Z6177 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z715,Z3882,(R Z7317 u88 88),Z715⟩,⟨Z1535,(R Z4885 u72 72),Z1535,Z1535⟩,⟨(R Z2395 u102 102),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3177,(R Z6375 u88 88),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u118 Z3221 118),Z6448,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R Z4024 u72 72),(R Z7490 u88 88),(R u15 Z741 15)⟩,⟨(R u34 Z1729 34),(R Z4956 u100 100),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2478,(R (R Z5578 u26 26) u90 90),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3417,Z6708,(R u65 Z227 65)⟩,⟨Z967,Z4320,Z7812,Z967⟩,⟨Z2009,(R Z5155 u100 100),Z2009,Z2009⟩,⟨Z2665,(R Z5802 u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z450 65),Z3596,Z7018,(R u65 Z450 65)⟩,⟨Z1129,Z4632,Z1129,Z1129⟩,⟨Z2135,Z5321,Z2135,Z2135⟩,⟨Z2859,Z6056,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z622 15),Z3759,(R Z7206 u88 88),(R u15 Z622 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z4813 u26 26) u72 72) u90 90),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2330,(R (R Z5464 u100 100) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3063 127),Z6232,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3250 127),Z6507,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4130,(R Z7542 u88 88),(R u15 Z763 15)⟩,⟨Z1808,(R Z5021 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z5674 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z268,Z3462,Z6909,Z268⟩,⟨(R u68 Z1004 68),(R (R (R Z4386 u26 26) u90 90) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2034,Z5179,Z2034,Z2034⟩,⟨(R Z2694 u100 100),Z5819,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z503,Z3658,Z7070,Z503⟩,⟨Z1186,Z4700,Z1186,Z1186⟩,⟨Z2169,(R Z5342 u100 100),Z2169,Z2169⟩,⟨Z2912,Z6100,Z2912,Z2912⟩⟩,⟨⟨Z682,Z3823,Z7234,Z682⟩,⟨Z1455,(R Z4834 u72 72),Z1455,Z1455⟩,⟨Z2353,(R (R Z5516 u26 26) u90 90),Z2353,Z2353⟩,⟨(R u108 Z3107 108),Z6292,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3291 127),Z6592,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4188,Z7617,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1879,(R (R Z5059 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2541,(R Z5767 u100 100),Z2541,Z2541⟩⟩,⟨⟨(R u15 Z315 15),Z3510,(R Z6946 u88 88),(R u15 Z315 15)⟩,⟨Z1057,Z4440,Z1057,Z1057⟩,⟨Z2050,(R (R Z5223 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u113 Z2739 113),Z5850,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3688,Z7117,(R u79 Z550 79)⟩,⟨(R Z1260 u26 26),(R Z4751 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2223 108),(R Z5389 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2976,Z6144,Z2976,Z2976⟩⟩,⟨⟨Z703,Z3863,Z7271,Z703⟩,⟨(R Z1495 u95 95),(R (R Z4869 u72 72) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2369,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2369,Z2369⟩,⟨(R u63 Z3139 63),Z6347,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3327,Z6640,(R u68 Z181 68)⟩,⟨Z922,(R Z4274 u100 100),Z7711,Z922⟩,⟨Z1928,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1928,Z1928⟩,⟨(R u49 Z2610 49),(R Z5785 u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z377,Z3553,Z6978,Z377⟩,⟨Z1088,(R Z4574 u100 100),Z1088,Z1088⟩,⟨(R Z2104 u33 33),(R Z5281 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z5898 u88 88),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u108 Z595 108),Z3719,Z7171,(R u108 Z595 108)⟩,⟨Z1370,(R (R (R Z4785 u26 26) u72 72) u90 90),Z1370,Z1370⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5413,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3014 u90 90),Z6187,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z719,Z3886,Z7370,Z719⟩,⟨(R u96 Z1542 96),(R Z4892 u72 72),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2399 u102 102),(R (R Z5559 u26 26) u90 90),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3200,(R Z6387 u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3232 63),Z6464,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R Z4036 u72 72),(R Z7505 u88 88),(R u79 Z746 79)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R (R Z4969 u26 26) u90 90) u100 100),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u108 Z2493 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z238 65),Z3433,Z6890,(R u65 Z238 65)⟩,⟨Z972,Z4340,Z7827,Z972⟩,⟨Z2016,(R Z5159 u102 102),Z2016,Z2016⟩,⟨Z2669,(R Z5807 u102 102),Z2669,Z2669⟩⟩,⟨⟨(R Z480 u26 26),Z3633,Z7026,(R Z480 u26 26)⟩,⟨Z1154,Z4640,Z1154,Z1154⟩,⟨(R u34 Z2144 34),(R (R Z5327 u26 26) u90 90),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z2882 u54 54),Z6071,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),Z3763,(R Z7212 u88 88),(R u79 Z646 79)⟩,⟨(R u96 Z1425 96),(R (R (R Z4818 u26 26) u72 72) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2340,(R Z5479 u102 102),Z2340,Z2340⟩,⟨Z3082,Z6248,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3255 127),Z6523,(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4136 u26 26) u90 90),(R Z7549 u88 88),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1813 u100 100),(R Z5025 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2529 113),Z5705,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z281,Z3467,Z6916,Z281⟩,⟨(R u68 Z1012 68),(R (R Z4400 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2038,Z5193,Z2038,Z2038⟩,⟨(R Z2698 u100 100),Z5826,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z509 u90 90),Z3666,(R Z7088 u88 88),(R Z509 u90 90)⟩,⟨Z1194,Z4716,Z1194,Z1194⟩,⟨(R u108 Z2178 108),Z5350,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2932 49),Z6108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z686,Z3829,Z7240,Z686⟩,⟨Z1470,(R Z4846 u72 72),Z1470,Z1470⟩,⟨Z2357,(R (R Z5520 u26 26) u90 90),Z2357,Z2357⟩,⟨(R u108 Z3111 108),Z6308,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3295 127),Z6604,(R u1 Z104 1)⟩,⟨(R Z886 u26 26),(R (R Z4198 u26 26) u90 90),Z7636,(R Z886 u26 26)⟩,⟨(R Z1894 u33 33),Z5075,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z5771 u100 100),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3525,(R Z6951 u88 88),(R u79 Z340 79)⟩,⟨Z1071,(R Z4480 u102 102),Z1071,Z1071⟩,⟨Z2055,(R (R Z5231 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u118 Z2781 118),Z5857,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z557 79),Z3696,Z7142,(R u79 Z557 79)⟩,⟨(R Z1283 u90 90),(R (R Z4758 u72 72) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,Z5393,Z2230,Z2230⟩,⟨(R Z2989 u26 26),Z6156,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z707,Z3874,Z7279,Z707⟩,⟨Z1500,(R (R Z4873 u72 72) u102 102),Z1500,Z1500⟩,⟨Z2378,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2378,Z2378⟩,⟨(R u127 Z3153 127),(R Z6356 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3372,Z6652,(R (R u68 Z191 68) u100 100)⟩,⟨Z940,Z4284,Z7769,Z940⟩,⟨(R u34 Z1935 34),(R (R Z5109 u26 26) u90 90),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2624 113),(R Z5790 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3572,Z6986,(R u1 Z414 1)⟩,⟨(R Z1101 u54 54),(R Z4594 u102 102),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2109 u33 33),Z5288,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z2814 63),Z6031,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u68 Z602 68),Z3733,Z7181,(R u68 Z602 68)⟩,⟨Z1381,(R Z4792 u72 72),Z1381,Z1381⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3018,Z6200,Z3018,Z3018⟩⟩,⟨⟨Z723,(R Z3988 u72 72),(R Z7399 u88 88),Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4898 u72 72),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5563 u26 26) u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3208 118),(R Z6399 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3238 63),Z6479,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4058,(R Z7518 u88 88),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z4973 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2509 49),(R (R Z5586 u26 26) u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z250,Z3439,Z6900,Z250⟩,⟨Z979,Z4354,Z7841,Z979⟩,⟨Z2025,(R Z5163 u102 102),Z2025,Z2025⟩,⟨Z2673,(R Z5811 u102 102),Z2673,Z2673⟩⟩,⟨⟨(R Z484 u26 26),Z3641,Z7041,(R Z484 u26 26)⟩,⟨Z1174,Z4660,Z1174,Z1174⟩,⟨(R u34 Z2154 34),(R (R Z5332 u26 26) u90 90),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u118 Z2886 118),Z6076,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z657 79),Z3771,Z7219,(R u79 Z657 79)⟩,⟨Z1429,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1429,Z1429⟩,⟨Z2344,Z5506,Z2344,Z2344⟩,⟨(R Z3094 u44 44),Z6267,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u127 (R Z3263 u95 95) 127),Z6572,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4160,(R Z7563 u88 88),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u34 Z1819 34),Z5031,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2533 113),(R (R Z5756 u100 100) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3493,Z6929,(R (R Z296 u72 72) u102 102)⟩,⟨Z1025,(R (R Z4410 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2042,Z5201,Z2042,Z2042⟩,⟨(R u49 Z2713 49),Z5833,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3675,Z7101,(R u15 Z518 15)⟩,⟨(R Z1203 u32 32),(R Z4736 u72 72),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2203,(R Z5378 u100 100),Z2203,Z2203⟩,⟨(R u113 Z2947 113),Z6120,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,Z3842,Z7245,Z691⟩,⟨Z1479,(R (R Z4861 u72 72) u100 100),Z1479,Z1479⟩,⟨Z2361,(R (R Z5525 u26 26) u90 90),Z2361,Z2361⟩,⟨(R u108 Z3116 108),Z6320,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u127 (R u96 Z3299 96) 127),Z6616,(R u68 (R u65 Z117 65) 68)⟩,⟨Z902,Z4232,Z7663,Z902⟩,⟨Z1912,Z5084,Z1912,Z1912⟩,⟨(R u113 Z2569 113),(R Z5775 u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3538,(R Z6956 u88 88),(R u79 Z346 79)⟩,⟨Z1076,Z4512,Z1076,Z1076⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5249 u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2792 118),Z5863,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z577,Z3703,Z7151,Z577⟩,⟨Z1341,(R Z4768 u72 72),Z1341,Z1341⟩,⟨(R u108 Z2272 108),Z5400,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2994,Z6167,Z2994,Z2994⟩⟩,⟨⟨Z711,Z3878,Z7291,Z711⟩,⟨(R u96 Z1528 96),(R Z4879 u72 72),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2386,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2386,Z2386⟩,⟨(R u127 Z3164 127),(R Z6368 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3380,Z6664,(R u1 Z200 1)⟩,⟨Z950,Z4292,Z7793,Z950⟩,⟨Z1977,(R (R Z5113 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u113 Z2635 113),(R Z5794 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3579,Z7005,(R u1 Z426 1)⟩,⟨Z1110,(R Z4604 u102 102),Z1110,Z1110⟩,⟨Z2116,Z5296,Z2116,Z2116⟩,⟨(R u127 Z2837 127),Z6039,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u108 Z607 108),Z3739,Z7191,(R u108 Z607 108)⟩,⟨(R Z1390 u95 95),(R Z4797 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2301,(R (R Z5425 u26 26) u90 90),Z2301,Z2301⟩,⟨(R u127 Z3045 127),Z6208,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7408 u88 88),(R u15 Z729 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z4902 u72 72),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5569 u26 26) u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u118 Z3212 118),Z6420,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u118 Z3217 118),Z6440,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4018 u72 72),Z7461,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4938 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2475 u44 44),(R (R Z5574 u26 26) u90 90),(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3397,Z6699,(R u65 Z221 65)⟩,⟨Z964,Z4312,Z7802,Z964⟩,⟨Z2004,(R Z5151 u100 100),Z2004,Z2004⟩,⟨Z2656,(R Z5799 u102 102),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z446 65),Z3589,Z7013,(R u65 Z446 65)⟩,⟨(R u118 Z1121 118),(R Z4620 u102 102),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2131,(R Z5317 u100 100),Z2131,Z2131⟩,⟨(R u127 Z2849 127),Z6051,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z618,Z3749,(R Z7202 u88 88),Z618⟩,⟨Z1403,(R Z4809 u72 72),Z1403,Z1403⟩,⟨Z2327,Z5431,Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6223,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3247 63),Z6500,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4088 u102 102),(R Z7538 u88 88),(R u15 Z759 15)⟩,⟨(R Z1788 u33 33),(R (R Z4978 u26 26) u90 90),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2518 49),(R (R Z5663 u100 100) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z263,Z3456,Z6905,Z263⟩,⟨(R Z991 u4 4),(R (R Z4374 u26 26) u90 90),(R Z991 u4 4),(R Z991 u4 4)⟩,⟨Z2031,Z5174,Z2031,Z2031⟩,⟨Z2686,(R Z5816 u102 102),Z2686,Z2686⟩⟩,⟨⟨Z496,Z3651,Z7056,Z496⟩,⟨(R Z1181 u95 95),Z4694,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2165 108),(R (R Z5337 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u118 Z2899 118),Z6091,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z671,Z3797,Z7227,Z671⟩,⟨(R Z1444 u90 90),(R (R Z4829 u72 72) u102 102),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2350,(R (R Z5513 u26 26) u90 90),Z2350,Z2350⟩,⟨Z3101,Z6283,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3269 63),Z6587,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4174,Z7604,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5050,Z1871,Z1871⟩,⟨(R u113 Z2538 113),(R Z5761 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3501,Z6939,(R u15 Z305 15)⟩,⟨Z1051,(R (R Z4418 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2047,(R Z5212 u100 100),Z2047,Z2047⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5844,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z543 79),Z3683,Z7112,(R u79 Z543 79)⟩,⟨(R Z1256 u26 26),(R Z4746 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2217 108),(R Z5385 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2958 113),Z6139,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z696,Z3858,Z7264,Z696⟩,⟨Z1490,(R (R Z4866 u72 72) u100 100),Z1490,Z1490⟩,⟨Z2366,(R (R Z5530 u26 26) u90 90),Z2366,Z2366⟩,⟨(R u63 Z3127 63),Z6336,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,Z6631,(R u65 Z129 65)⟩,⟨(R Z914 u90 90),Z4262,Z7698,(R Z914 u90 90)⟩,⟨(R Z1922 u102 102),Z5099,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2594,(R Z5781 u100 100),Z2594,Z2594⟩⟩,⟨⟨(R Z374 u4 4),Z3548,Z6973,(R Z374 u4 4)⟩,⟨Z1082,(R Z4566 u100 100),Z1082,Z1082⟩,⟨Z2084,(R Z5274 u100 100),Z2084,Z2084⟩,⟨(R u118 (R Z2802 u102 102) 118),Z5882,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3715,Z7160,(R (R Z590 u4 4) u44 44)⟩,⟨Z1366,(R Z4780 u72 72),Z1366,Z1366⟩,⟨(R u108 Z2281 108),Z5408,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3008,(R Z6179 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z716,Z3883,Z7331,Z716⟩,⟨Z1536,(R Z4886 u72 72),Z1536,Z1536⟩,⟨(R Z2396 u102 102),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3189,(R Z6376 u88 88),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3222,Z6459,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4028 u72 72),(R Z7494 u88 88),(R u79 Z742 79)⟩,⟨(R u34 Z1730 34),Z4963,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R Z2479 u44 44),(R (R Z5579 u26 26) u90 90),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3418,Z6884,(R u65 Z232 65)⟩,⟨Z969,Z4324,Z7814,Z969⟩,⟨Z2010,(R Z5156 u100 100),Z2010,Z2010⟩,⟨Z2666,(R Z5803 u102 102),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z452 65),Z3613,Z7019,(R u65 Z452 65)⟩,⟨Z1130,Z4634,Z1130,Z1130⟩,⟨Z2136,Z5323,Z2136,Z2136⟩,⟨Z2878,Z6059,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z634 15),Z3760,(R Z7207 u88 88),(R u15 Z634 15)⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R (R Z4814 u26 26) u72 72) u90 90),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2331,(R Z5469 u100 100),Z2331,Z2331⟩,⟨Z3068,(R Z6239 u88 88),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3251 127),Z6511,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4132,(R Z7545 u88 88),(R u15 Z765 15)⟩,⟨Z1809,(R Z5022 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2526 113),(R Z5675 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z269,Z3463,Z6910,Z269⟩,⟨Z1005,(R (R (R Z4388 u26 26) u90 90) u102 102),Z1005,Z1005⟩,⟨Z2035,Z5183,Z2035,Z2035⟩,⟨Z2695,Z5821,Z2695,Z2695⟩⟩,⟨⟨(R Z506 u90 90),Z3661,Z7081,(R Z506 u90 90)⟩,⟨Z1188,Z4708,Z1188,Z1188⟩,⟨Z2172,Z5345,Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z6103,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z683,Z3826,Z7235,Z683⟩,⟨Z1456,(R Z4835 u72 72),Z1456,Z1456⟩,⟨Z2354,(R (R Z5517 u26 26) u90 90),Z2354,Z2354⟩,⟨Z3108,(R Z6295 u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3292 127),Z6599,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4190,Z7622,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5064 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2543 49),(R Z5768 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3517,(R Z6947 u88 88),(R u15 Z317 15)⟩,⟨Z1058,Z4448,Z1058,Z1058⟩,⟨Z2051,(R (R (R Z5225 u26 26) u90 90) u100 100),Z2051,Z2051⟩,⟨(R u113 Z2743 113),Z5853,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3689,Z7121,(R u79 Z551 79)⟩,⟨Z1274,(R Z4752 u72 72),Z1274,Z1274⟩,⟨(R u108 Z2224 108),Z5390,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2977,Z6147,Z2977,Z2977⟩⟩,⟨⟨Z704,Z3866,Z7274,Z704⟩,⟨(R Z1496 u95 95),(R (R Z4870 u72 72) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2370,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2370,Z2370⟩,⟨(R u63 Z3140 63),Z6348,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3328,Z6643,(R (R u68 Z188 68) u72 72)⟩,⟨Z924,(R Z4276 u100 100),Z7714,Z924⟩,⟨(R u34 Z1929 34),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2621 113),(R Z5787 u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3559,Z6979,(R Z378 u4 4)⟩,⟨Z1090,(R Z4576 u100 100),Z1090,Z1090⟩,⟨(R Z2105 u33 33),(R Z5282 u102 102),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2806,Z5918,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z599 68),Z3721,Z7173,(R u68 Z599 68)⟩,⟨Z1371,(R Z4786 u72 72),Z1371,Z1371⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5414,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3015 u90 90),Z6188,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z720,(R Z3980 u72 72),Z7379,Z720⟩,⟨(R Z1551 u90 90),(R Z4893 u72 72),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2400 u102 102),(R (R Z5560 u26 26) u90 90),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3201 u54 54),(R Z6388 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3233 63),Z6467,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4038 u72 72),(R Z7508 u88 88),(R u79 Z747 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z4970 u26 26) u90 90) u102 102),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u108 Z2497 108),(R (R Z5583 u26 26) u90 90),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3434,Z6893,(R u65 Z239 65)⟩,⟨Z974,Z4344,Z7829,Z974⟩,⟨Z2019,(R Z5160 u102 102),Z2019,Z2019⟩,⟨Z2670,(R Z5808 u102 102),Z2670,Z2670⟩⟩,⟨⟨Z481,Z3635,Z7031,Z481⟩,⟨Z1155,Z4648,Z1155,Z1155⟩,⟨(R u34 Z2145 34),(R (R Z5328 u26 26) u90 90),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2883 u54 54),Z6072,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),Z3764,(R Z7214 u88 88),(R u79 Z647 79)⟩,⟨(R u96 Z1426 96),(R (R (R Z4819 u26 26) u72 72) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2341,Z5484,Z2341,Z2341⟩,⟨Z3086,Z6259,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u127 Z3257 127),Z6524,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z788 79),Z4140,(R Z7551 u88 88),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R Z5026 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2530 113),(R (R Z5753 u100 100) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z290,Z3488,Z6917,Z290⟩,⟨(R u68 Z1016 68),(R (R Z4404 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2039,(R (R Z5194 u26 26) u90 90),Z2039,Z2039⟩,⟨(R Z2699 u100 100),Z5828,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z510 u90 90),Z3670,(R Z7089 u88 88),(R Z510 u90 90)⟩,⟨Z1195,Z4718,Z1195,Z1195⟩,⟨Z2181,Z5351,Z2181,Z2181⟩,⟨(R u113 Z2940 113),Z6112,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z688,Z3830,Z7241,Z688⟩,⟨Z1471,(R Z4848 u72 72),Z1471,Z1471⟩,⟨Z2358,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2358,Z2358⟩,⟨(R u108 Z3113 108),Z6315,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u127 Z3296 127),Z6607,(R Z113 u4 4)⟩,⟨Z887,(R (R Z4200 u26 26) u90 90),Z7653,Z887⟩,⟨(R Z1896 u33 33),(R Z5078 u100 100),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2550 49),(R Z5772 u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3528,(R Z6952 u88 88),(R u79 Z341 79)⟩,⟨Z1072,Z4484,Z1072,Z1072⟩,⟨Z2064,(R (R Z5232 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u118 Z2783 118),Z5858,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z562,Z3697,Z7144,Z562⟩,⟨(R Z1285 u90 90),(R (R Z4759 u72 72) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5395,Z2241,Z2241⟩,⟨(R Z2990 u26 26),Z6159,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z708,Z3875,Z7282,Z708⟩,⟨Z1508,(R (R Z4874 u72 72) u102 102),Z1508,Z1508⟩,⟨Z2380,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2380,Z2380⟩,⟨(R u127 Z3154 127),(R Z6359 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),Z3375,Z6659,(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨Z941,Z4286,Z7778,Z941⟩,⟨(R u34 Z1937 34),(R (R Z5110 u26 26) u90 90),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2632 113),(R Z5791 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3574,Z6989,(R u1 Z415 1)⟩,⟨Z1107,(R Z4596 u102 102),Z1107,Z1107⟩,⟨Z2110,Z5289,Z2110,Z2110⟩,⟨(R u63 Z2815 63),Z6032,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u108 Z604 108),Z3735,Z7185,(R u108 Z604 108)⟩,⟨Z1382,(R Z4793 u72 72),Z1382,Z1382⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3024 63),Z6203,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z3992 u72 72),(R Z7400 u88 88),(R u15 Z726 15)⟩,⟨(R u96 Z1644 96),(R Z4899 u72 72),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5564 u26 26) u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R Z6400 u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3239 63),Z6483,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),Z4060,(R Z7521 u88 88),(R u79 Z753 79)⟩,⟨Z1773,(R (R Z4974 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2510 49),(R Z5614 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z251,Z3449,Z6901,Z251⟩,⟨Z981,Z4356,Z981,Z981⟩,⟨Z2027,(R Z5164 u102 102),Z2027,Z2027⟩,⟨Z2678,(R Z5812 u102 102),Z2678,Z2678⟩⟩,⟨⟨(R Z485 u26 26),Z3642,Z7042,(R Z485 u26 26)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4664,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2155,(R (R Z5333 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u118 Z2888 118),Z6079,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z658 79),Z3773,Z7220,(R u79 Z658 79)⟩,⟨Z1430,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1430,Z1430⟩,⟨Z2345,Z5508,Z2345,Z2345⟩,⟨(R Z3096 u44 44),Z6268,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3264,Z6575,(R u68 (R u65 Z62 65) 68)⟩,⟨Z811,Z4164,(R Z7565 u88 88),Z811⟩,⟨(R u34 Z1821 34),Z5035,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2534 113),(R (R Z5757 u100 100) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3495,(R Z6932 u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨Z1027,(R (R Z4412 u26 26) u90 90),Z1027,Z1027⟩,⟨Z2043,Z5204,Z2043,Z2043⟩,⟨(R u49 Z2717 49),Z5834,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3677,Z7106,(R u15 Z519 15)⟩,⟨(R Z1204 u32 32),(R (R (R Z4737 u26 26) u72 72) u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2204,(R Z5379 u100 100),Z2204,Z2204⟩,⟨(R u113 Z2952 113),Z6124,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z692,Z3847,Z7247,Z692⟩,⟨Z1480,(R (R Z4862 u72 72) u100 100),Z1480,Z1480⟩,⟨Z2362,(R (R Z5526 u26 26) u90 90),Z2362,Z2362⟩,⟨(R u108 Z3117 108),Z6323,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u127 (R u96 Z3300 96) 127),Z6619,(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,Z4254,Z7669,Z903⟩,⟨Z1913,Z5087,Z1913,Z1913⟩,⟨(R u113 Z2571 113),(R Z5777 u100 100),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3540,(R Z6958 u88 88),(R Z349 u72 72)⟩,⟨Z1077,(R (R Z4556 u100 100) u102 102),Z1077,Z1077⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5268 u100 100) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 Z2794 118),Z5864,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R Z586 u4 4),Z3704,Z7154,(R Z586 u4 4)⟩,⟨Z1343,(R Z4769 u72 72),Z1343,Z1343⟩,⟨(R u108 Z2274 108),Z5401,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2997,Z6168,Z2997,Z2997⟩⟩,⟨⟨Z712,Z3879,Z7296,Z712⟩,⟨(R u96 Z1529 96),(R Z4880 u72 72),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2387,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2387,Z2387⟩,⟨(R u127 Z3165 127),(R Z6371 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3392,Z6671,(R u1 Z201 1)⟩,⟨Z951,Z4296,Z7795,Z951⟩,⟨Z1978,(R (R Z5114 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u113 Z2636 113),(R Z5795 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3581,Z7008,(R u65 Z434 65)⟩,⟨(R u118 Z1111 118),(R Z4606 u102 102),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2121,Z5303,Z2121,Z2121⟩,⟨(R u127 Z2840 127),Z6040,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u68 Z608 68),Z3741,Z7193,(R u68 Z608 68)⟩,⟨(R Z1392 u95 95),(R Z4798 u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2303,(R (R Z5427 u26 26) u90 90),Z2303,Z2303⟩,⟨(R u127 Z3049 127),Z6211,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4000 u72 72),(R Z7410 u88 88),(R u15 Z730 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z4903 u72 72),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5570 u26 26) u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3213,Z6423,Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u118 Z3218 118),Z6445,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4020 u72 72),Z7470,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4942 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z5576 u26 26) u90 90),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z3399,Z6700,(R u65 Z225 65)⟩,⟨Z965,(R (R Z4314 u26 26) u90 90),Z7804,Z965⟩,⟨Z2006,(R Z5152 u100 100),Z2006,Z2006⟩,⟨Z2657,(R Z5800 u102 102),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z447 65),Z3591,Z7015,(R u65 Z447 65)⟩,⟨(R u118 Z1122 118),Z4624,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2133,(R Z5318 u102 102),Z2133,Z2133⟩,⟨(R u127 Z2850 127),Z6052,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3756,(R Z7203 u88 88),(R u15 Z619 15)⟩,⟨Z1404,(R Z4810 u72 72),Z1404,Z1404⟩,⟨Z2328,(R Z5434 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6224,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3248 127),Z6503,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4092,(R Z7539 u88 88),(R u15 Z760 15)⟩,⟨(R Z1789 u33 33),(R Z5015 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2520 49),(R Z5665 u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z266,Z3458,Z6906,Z266⟩,⟨Z998,(R (R Z4376 u26 26) u90 90),Z998,Z998⟩,⟨Z2032,Z5177,Z2032,Z2032⟩,⟨Z2688,Z5817,Z2688,Z2688⟩⟩,⟨⟨Z498,Z3652,Z7067,Z498⟩,⟨Z1183,Z4696,Z1183,Z1183⟩,⟨(R u108 Z2166 108),(R (R Z5338 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2902,Z6092,Z2902,Z2902⟩⟩,⟨⟨Z676,Z3799,Z7229,Z676⟩,⟨Z1447,(R Z4831 u72 72),Z1447,Z1447⟩,⟨Z2351,(R (R Z5514 u26 26) u90 90),Z2351,Z2351⟩,⟨(R u108 Z3105 108),Z6284,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3270 63),Z6588,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4176,Z7611,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,Z5057,Z1873,Z1873⟩,⟨(R u113 Z2539 113),(R Z5762 u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3505,Z6943,(R u15 Z308 15)⟩,⟨Z1052,(R (R Z4420 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2048,Z5218,Z2048,Z2048⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5847,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z544 79),Z3684,Z7114,(R u79 Z544 79)⟩,⟨(R Z1257 u26 26),(R Z4748 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2218 108),(R Z5386 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2961,Z6140,Z2961,Z2961⟩⟩,⟨⟨Z697,Z3860,Z7265,Z697⟩,⟨Z1492,(R (R Z4867 u72 72) u100 100),Z1492,Z1492⟩,⟨Z2367,(R (R Z5531 u26 26) u90 90),Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z6339,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z6632,(R u65 Z130 65)⟩,⟨(R Z915 u90 90),Z4264,Z7702,(R Z915 u90 90)⟩,⟨Z1923,(R (R Z5102 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2597 49),(R Z5782 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3550,Z6974,(R Z375 u4 4)⟩,⟨Z1084,(R Z4568 u100 100),Z1084,Z1084⟩,⟨Z2095,(R Z5277 u102 102),Z2095,Z2095⟩,⟨(R u118 (R Z2803 u102 102) 118),Z5886,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3716,Z7162,(R (R Z591 u4 4) u44 44)⟩,⟨Z1367,(R Z4781 u72 72),Z1367,Z1367⟩,⟨(R u108 Z2284 108),Z5411,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3012,(R Z6180 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z717,Z3884,Z7336,Z717⟩,⟨(R u96 Z1540 96),(R Z4889 u72 72),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2397,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2397,Z2397⟩,⟨Z3196,(R Z6379 u88 88),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u118 Z3223 118),Z6460,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z743 79),(R Z4032 u72 72),(R Z7500 u88 88),(R u79 Z743 79)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z4966 u26 26) u90 90),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u108 Z2491 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3420,(R Z6887 u88 88),(R u65 Z233 65)⟩,⟨Z970,(R Z4332 u100 100),Z7819,Z970⟩,⟨Z2013,(R Z5157 u102 102),Z2013,Z2013⟩,⟨Z2667,(R Z5805 u102 102),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3620,Z7021,Z459⟩,⟨Z1133,Z4636,Z1133,Z1133⟩,⟨(R u34 Z2141 34),Z5324,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2880 u54 54),Z6067,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z643,Z3761,(R Z7208 u88 88),Z643⟩,⟨(R Z1418 u26 26),(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2338,(R Z5474 u102 102),Z2338,Z2338⟩,⟨Z3071,(R Z6240 u88 88),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3253 127),Z6512,Z35⟩,⟨(R u15 Z767 15),(R (R Z4133 u26 26) u90 90),(R Z7546 u88 88),(R u15 Z767 15)⟩,⟨Z1810,(R Z5023 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2527 113),(R Z5676 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z270,Z3464,Z6913,Z270⟩,⟨(R u68 Z1006 68),(R (R Z4392 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,Z5186,Z2036,Z2036⟩,⟨(R Z2696 u100 100),Z5823,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z507,Z3663,(R Z7083 u88 88),Z507⟩,⟨Z1189,Z4710,Z1189,Z1189⟩,⟨(R u108 Z2174 108),Z5346,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2921 49),Z6104,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z684,Z3827,Z7237,Z684⟩,⟨Z1466,(R (R Z4839 u72 72) u100 100),Z1466,Z1466⟩,⟨Z2355,(R (R Z5518 u26 26) u90 90),Z2355,Z2355⟩,⟨(R u108 Z3109 108),(R Z6296 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3293 127),Z6600,(R u1 Z102 1)⟩,⟨Z877,Z4192,Z7629,Z877⟩,⟨(R Z1892 u33 33),Z5073,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z5769 u100 100),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3519,(R Z6948 u88 88),(R u15 Z318 15)⟩,⟨Z1063,Z4456,Z1063,Z1063⟩,⟨Z2052,(R (R (R Z5226 u26 26) u90 90) u102 102),Z2052,Z2052⟩,⟨(R u113 Z2744 113),Z5854,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3690,Z7127,(R u79 Z555 79)⟩,⟨Z1277,(R Z4753 u72 72),Z1277,Z1277⟩,⟨(R u108 Z2225 108),Z5391,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2986,Z6148,Z2986,Z2986⟩⟩,⟨⟨Z705,Z3868,Z7275,Z705⟩,⟨(R Z1497 u95 95),(R (R Z4871 u72 72) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2375,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2375,Z2375⟩,⟨(R u127 Z3151 127),(R Z6352 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3335,Z6644,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z935,(R Z4280 u102 102),Z7715,Z935⟩,⟨(R u34 Z1931 34),(R (R Z5107 u26 26) u90 90),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2622 113),(R Z5788 u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3560,Z6983,(R Z379 u4 4)⟩,⟨Z1093,(R Z4580 u100 100),Z1093,Z1093⟩,⟨(R Z2107 u33 33),(R Z5283 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z2808 63),Z5922,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3722,(R Z7174 u88 88),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1375,(R (R Z4789 u72 72) u100 100),Z1375,Z1375⟩,⟨(R u108 Z2291 108),(R (R Z5418 u26 26) u90 90),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3016 u90 90),Z6192,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z721,(R Z3984 u72 72),Z7380,Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4894 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,(R (R Z5561 u26 26) u90 90),Z2401,Z2401⟩,⟨(R Z3202 u54 54),(R Z6391 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3234 63),Z6468,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R Z4048 u72 72),(R Z7509 u88 88),(R u79 Z748 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z4971 u26 26) u90 90),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u108 Z2498 108),(R (R Z5584 u26 26) u90 90),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z247,Z3436,Z6894,Z247⟩,⟨Z975,Z4348,Z7831,Z975⟩,⟨Z2022,(R Z5161 u102 102),Z2022,Z2022⟩,⟨Z2671,(R Z5809 u102 102),Z2671,Z2671⟩⟩,⟨⟨(R Z482 u26 26),Z3637,Z7033,(R Z482 u26 26)⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z2146,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2146,Z2146⟩,⟨Z2884,Z6073,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z648 79),Z3765,Z7215,(R u79 Z648 79)⟩,⟨(R u96 Z1427 96),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2342,Z5486,Z2342,Z2342⟩,⟨Z3089,Z6260,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3258 127),Z6531,(R u1 Z43 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4152 u100 100),(R Z7556 u88 88),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1815 u100 100),(R Z5028 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2531 113),(R (R Z5754 u100 100) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3489,(R Z6918 u88 88),(R Z294 u72 72)⟩,⟨(R Z1018 u88 88),(R (R Z4408 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2040,(R Z5198 u100 100),Z2040,Z2040⟩,⟨Z2700,Z5830,Z2700,Z2700⟩⟩,⟨⟨(R Z511 u90 90),Z3672,(R Z7091 u88 88),(R Z511 u90 90)⟩,⟨Z1198,Z4720,Z1198,Z1198⟩,⟨(R Z2187 u98 98),(R (R Z5373 u100 100) u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2943 113),(R Z6115 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z689,Z3831,Z7242,Z689⟩,⟨Z1473,(R (R (R Z4859 u72 72) u100 100) u102 102),Z1473,Z1473⟩,⟨Z2359,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2359,Z2359⟩,⟨(R u108 Z3114 108),Z6316,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u127 (R u96 Z3297 96) 127),Z6608,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z888 u26 26),(R Z4220 u102 102),Z7656,(R Z888 u26 26)⟩,⟨(R Z1897 u33 33),(R Z5079 u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5773 u100 100),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3534,(R Z6953 u88 88),(R u79 Z343 79)⟩,⟨Z1074,Z4496,Z1074,Z1074⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5233 u26 26) u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u118 Z2788 118),Z5859,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z565,Z3699,Z7145,Z565⟩,⟨(R Z1286 u90 90),(R Z4761 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2269 108),Z5396,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2991 u26 26),Z6160,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z709,Z3876,Z7287,Z709⟩,⟨Z1510,(R (R Z4875 u72 72) u102 102),Z1510,Z1510⟩,⟨Z2381,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2381,Z2381⟩,⟨(R u127 Z3162 127),(R Z6360 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),Z3376,Z6660,(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨Z948,Z4288,Z7781,Z948⟩,⟨(R u34 Z1942 34),(R (R Z5111 u26 26) u90 90),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2633 113),(R Z5792 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3575,Z6991,(R u1 Z423 1)⟩,⟨Z1108,(R Z4600 u102 102),Z1108,Z1108⟩,⟨Z2112,Z5293,Z2112,Z2112⟩,⟨(R u63 Z2826 63),Z6035,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u68 Z605 68),Z3737,(R Z7188 u88 88),(R u68 Z605 68)⟩,⟨(R Z1388 u95 95),(R Z4795 u72 72),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2295,(R (R Z5423 u26 26) u90 90),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6204,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z3993 u26 26) u72 72) u90 90),(R Z7402 u88 88),(R u15 Z727 15)⟩,⟨(R u96 Z1645 96),(R Z4900 u72 72),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5565 u26 26) u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6416,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3241 63),Z6484,(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R (R Z4066 u26 26) u90 90),(R Z7532 u88 88),(R u79 Z755 79)⟩,⟨Z1783,(R (R Z4975 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2511 49),(R Z5618 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z260,Z3451,Z6902,Z260⟩,⟨Z983,Z4360,Z983,Z983⟩,⟨Z2028,Z5166,Z2028,Z2028⟩,⟨Z2680,(R Z5813 u102 102),Z2680,Z2680⟩⟩,⟨⟨Z486,Z3644,Z7047,Z486⟩,⟨(R (R Z1177 u88 88) u95 95),Z4672,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u34 Z2156 34),(R (R Z5334 u26 26) u90 90),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2891,Z6080,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z659 79),Z3774,Z7223,(R u79 Z659 79)⟩,⟨(R u96 Z1437 96),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2347,(R (R Z5509 u26 26) u90 90),Z2347,Z2347⟩,⟨(R Z3097 u44 44),Z6272,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u63 Z3265 63),Z6576,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4168,Z7577,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,Z5037,Z1824,Z1824⟩,⟨(R u113 Z2535 113),(R (R Z5758 u100 100) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3496,Z6934,(R Z298 u102 102)⟩,⟨Z1044,(R (R Z4413 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2044,Z5205,Z2044,Z2044⟩,⟨(R u49 Z2719 49),Z5838,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3679,Z7109,(R u15 Z525 15)⟩,⟨(R Z1208 u32 32),(R Z4738 u72 72),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2210 u44 44),(R Z5380 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2953 113),Z6128,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z693,Z3848,Z7258,Z693⟩,⟨Z1481,(R (R Z4863 u72 72) u100 100),Z1481,Z1481⟩,⟨Z2363,(R (R Z5527 u26 26) u90 90),Z2363,Z2363⟩,⟨Z3119,Z6327,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,Z6620,(R u65 Z126 65)⟩,⟨(R Z911 u90 90),Z4256,Z7670,(R Z911 u90 90)⟩,⟨(R Z1918 u102 102),(R (R Z5088 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5778 u100 100),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z356,Z3542,Z6964,Z356⟩,⟨Z1078,(R Z4560 u100 100),Z1078,Z1078⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5269 u100 100),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u118 Z2797 118),Z5866,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3706,Z7155,(R (R Z587 u4 4) u44 44)⟩,⟨Z1344,(R (R (R Z4770 u26 26) u72 72) u90 90),Z1344,Z1344⟩,⟨(R u108 Z2275 108),Z5402,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3002,Z6172,Z3002,Z3002⟩⟩,⟨⟨Z713,Z3880,(R Z7308 u88 88),Z713⟩,⟨(R u96 Z1530 96),(R Z4883 u72 72),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2390,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R Z6372 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3393,Z6672,(R u1 Z206 1)⟩,⟨Z952,Z4298,Z7797,Z952⟩,⟨Z1990,(R Z5129 u102 102),Z1990,Z1990⟩,⟨Z2645,(R Z5796 u102 102),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3582,Z7009,(R u65 Z437 65)⟩,⟨(R u118 Z1112 118),(R Z4608 u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2122,Z5307,Z2122,Z2122⟩,⟨(R u127 Z2841 127),Z6043,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z3742,Z7195,(R u108 (R u68 Z609 68) 108)⟩,⟨(R Z1393 u95 95),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2318,(R (R Z5428 u26 26) u90 90),Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6212,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4004 u72 72),Z7422,(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z4907 u26 26) u90 90),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5571 u26 26) u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u118 Z3214 118),Z6424,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z3220 118),Z6447,(R u1 Z8 1)⟩,⟨(R u15 Z739 15),(R Z4022 u72 72),Z7485,(R u15 Z739 15)⟩,⟨(R u34 Z1723 34),(R (R Z4952 u26 26) u90 90),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2477 u44 44),(R (R Z5577 u26 26) u90 90),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3412,Z6707,(R u65 Z226 65)⟩,⟨Z966,(R (R Z4316 u26 26) u90 90),Z7807,Z966⟩,⟨Z2007,(R Z5153 u100 100),Z2007,Z2007⟩,⟨Z2664,(R Z5801 u102 102),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z449 65),Z3595,Z7016,(R u65 Z449 65)⟩,⟨(R Z1123 u88 88),Z4628,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2134,Z5320,Z2134,Z2134⟩,⟨(R u127 Z2852 127),Z6055,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3758,(R Z7204 u88 88),(R u15 Z621 15)⟩,⟨Z1414,(R Z4811 u72 72),Z1414,Z1414⟩,⟨Z2329,Z5442,Z2329,Z2329⟩,⟨(R u127 Z3062 127),Z6231,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3249 127),Z6504,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4128,(R Z7540 u88 88),(R u15 Z762 15)⟩,⟨(R Z1791 u33 33),(R Z5018 u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5669 u100 100),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩⟩,⟨⟨Z267,Z3460,Z6908,Z267⟩,⟨(R u68 Z999 68),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,Z5178,Z2033,Z2033⟩,⟨Z2691,Z5818,Z2691,Z2691⟩⟩,⟨⟨Z500,Z3656,(R Z7068 u88 88),Z500⟩,⟨Z1185,Z4698,Z1185,Z1185⟩,⟨Z2168,(R (R Z5339 u26 26) u90 90),Z2168,Z2168⟩,⟨(R Z2910 u88 88),Z6099,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z678,Z3800,Z7231,Z678⟩,⟨Z1452,(R Z4832 u72 72),Z1452,Z1452⟩,⟨Z2352,(R (R Z5515 u26 26) u90 90),Z2352,Z2352⟩,⟨Z3106,Z6291,Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3272 63),Z6591,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4180,Z7615,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z5058,Z1874,Z1874⟩,⟨(R u113 Z2540 113),(R Z5764 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3506,Z6945,(R u15 Z309 15)⟩,⟨Z1053,(R Z4436 u102 102),Z1053,Z1053⟩,⟨Z2049,Z5219,Z2049,Z2049⟩,⟨(R u113 Z2738 113),Z5849,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3686,Z7115,(R u79 Z545 79)⟩,⟨(R Z1259 u26 26),(R Z4749 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2219 108),(R Z5387 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2965,Z6143,Z2965,Z2965⟩⟩,⟨⟨Z702,Z3861,Z7268,Z702⟩,⟨(R Z1494 u95 95),(R (R Z4868 u72 72) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2368,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2368,Z2368⟩,⟨(R u63 Z3137 63),Z6340,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3325,Z6639,(R u68 Z175 68)⟩,⟨Z917,Z4268,Z7706,Z917⟩,⟨(R u34 Z1925 34),(R (R Z5103 u26 26) u90 90),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2598 49),(R Z5783 u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3551,Z6975,(R Z376 u4 4)⟩,⟨Z1087,(R Z4572 u100 100),Z1087,Z1087⟩,⟨Z2096,(R Z5278 u102 102),Z2096,Z2096⟩,⟨(R u118 (R Z2804 u102 102) 118),Z5890,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u68 Z593 68),Z3718,Z7169,(R u68 Z593 68)⟩,⟨Z1369,(R Z4784 u72 72),Z1369,Z1369⟩,⟨(R u108 Z2287 108),Z5412,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3013 u90 90),Z6184,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z718,Z3885,Z7340,Z718⟩,⟨(R u96 Z1541 96),(R Z4890 u72 72),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2398 u102 102),(R (R (R Z5558 u26 26) u90 90) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3198 u54 54),(R Z6380 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3226,Z6463,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R Z4034 u72 72),(R Z7503 u88 88),(R u79 Z744 79)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z4967 u26 26) u90 90),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u108 Z2492 108),(R (R Z5581 u26 26) u90 90),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R u65 Z237 65),Z3432,Z6889,(R u65 Z237 65)⟩,⟨Z971,(R Z4336 u102 102),Z7820,Z971⟩,⟨Z2015,(R Z5158 u102 102),Z2015,Z2015⟩,⟨Z2668,(R Z5806 u102 102),Z2668,Z2668⟩⟩,⟨⟨Z472,Z3632,Z7023,Z472⟩,⟨Z1153,Z4638,Z1153,Z1153⟩,⟨Z2143,Z5326,Z2143,Z2143⟩,⟨(R Z2881 u54 54),Z6068,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),Z3762,(R Z7209 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2339,(R Z5476 u102 102),Z2339,Z2339⟩,⟨Z3073,Z6244,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3254 127),Z6519,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R (R Z4134 u26 26) u90 90),(R Z7548 u88 88),(R u79 Z785 79)⟩,⟨(R Z1812 u100 100),(R Z5024 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2528 113),Z5694,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z272,Z3465,Z6914,Z272⟩,⟨(R u68 Z1010 68),(R (R Z4396 u26 26) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2037,Z5191,Z2037,Z2037⟩,⟨(R Z2697 u100 100),Z5824,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z508 u90 90),Z3665,(R Z7084 u88 88),(R Z508 u90 90)⟩,⟨Z1192,Z4712,Z1192,Z1192⟩,⟨(R u108 Z2175 108),Z5348,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2930 49),Z6107,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z685,Z3828,Z7239,Z685⟩,⟨Z1468,(R Z4842 u72 72),Z1468,Z1468⟩,⟨Z2356,(R (R Z5519 u26 26) u90 90),Z2356,Z2356⟩,⟨Z3110,Z6300,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 (R u96 Z3294 96) 127),Z6603,(R u1 Z103 1)⟩,⟨(R Z885 u26 26),Z4196,Z7631,(R Z885 u26 26)⟩,⟨(R Z1893 u33 33),(R (R Z5074 u26 26) u90 90),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2545 49),(R Z5770 u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3521,(R Z6950 u88 88),(R u15 Z320 15)⟩,⟨Z1064,(R Z4476 u100 100),Z1064,Z1064⟩,⟨Z2053,(R (R Z5228 u26 26) u90 90),Z2053,Z2053⟩,⟨(R u113 Z2745 113),Z5855,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3691,Z7138,(R u79 Z556 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z5392,Z2229,Z2229⟩,⟨(R Z2988 u26 26),Z6155,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z706,Z3873,Z7277,Z706⟩,⟨(R Z1499 u95 95),(R (R Z4872 u72 72) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2377,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2377,Z2377⟩,⟨(R u127 Z3152 127),(R Z6355 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3345,Z6651,(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z939,Z4282,Z7717,Z939⟩,⟨Z1933,(R (R Z5108 u26 26) u90 90),Z1933,Z1933⟩,⟨(R u113 Z2623 113),(R Z5789 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z406,Z3561,Z6985,Z406⟩,⟨(R Z1100 u54 54),(R Z4592 u102 102),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2108 u33 33),(R Z5284 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z2811 63),Z5942,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u108 Z601 108),Z3724,Z7176,(R u108 Z601 108)⟩,⟨Z1376,(R (R Z4790 u72 72) u102 102),Z1376,Z1376⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5419 u26 26) u90 90),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3017 u90 90),Z6199,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z722,(R Z3986 u72 72),Z7394,Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4895 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5562 u26 26) u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u54 54),(R Z6392 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3235 63),Z6472,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4052,(R Z7515 u88 88),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z4972 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2504,(R (R Z5585 u26 26) u90 90),Z2504,Z2504⟩⟩,⟨⟨Z249,Z3437,Z6895,Z249⟩,⟨Z977,Z4352,Z7839,Z977⟩,⟨Z2024,(R Z5162 u102 102),Z2024,Z2024⟩,⟨Z2672,(R Z5810 u102 102),Z2672,Z2672⟩⟩,⟨⟨(R Z483 u26 26),Z3639,(R Z7039 u88 88),(R Z483 u26 26)⟩,⟨Z1168,Z4658,Z1168,Z1168⟩,⟨(R u34 Z2153 34),(R (R (R Z5331 u26 26) u90 90) u102 102),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2885 u54 54),Z6075,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z3767,Z7218,(R u79 Z656 79)⟩,⟨Z1428,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1428,Z1428⟩,⟨Z2343,Z5504,Z2343,Z2343⟩,⟨(R Z3092 u44 44),Z6264,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u127 Z3260 127),Z6571,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z791 79),(R Z4156 u102 102),(R Z7561 u88 88),(R u79 Z791 79)⟩,⟨Z1817,Z5029,Z1817,Z1817⟩,⟨(R u113 Z2532 113),(R (R Z5755 u100 100) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3491,Z6925,(R (R Z295 u72 72) u102 102)⟩,⟨Z1023,(R (R Z4409 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2041,(R Z5199 u102 102),Z2041,Z2041⟩,⟨(R u49 Z2712 49),Z5831,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z512,Z3674,(R Z7094 u88 88),Z512⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨Z2189,(R Z5375 u100 100),Z2189,Z2189⟩,⟨(R u113 Z2946 113),(R Z6116 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z690,Z3832,Z7244,Z690⟩,⟨Z1478,(R (R Z4860 u72 72) u100 100),Z1478,Z1478⟩,⟨Z2360,(R (R Z5524 u26 26) u90 90),Z2360,Z2360⟩,⟨Z3115,Z6319,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u127 Z3298 127),Z6615,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z889 u26 26),Z4224,Z7657,(R Z889 u26 26)⟩,⟨Z1911,Z5083,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5774 u100 100),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3536,(R Z6955 u88 88),(R u79 Z344 79)⟩,⟨Z1075,Z4500,Z1075,Z1075⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z5234 u26 26) u90 90),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u118 Z2790 118),Z5860,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z568,Z3701,Z7146,Z568⟩,⟨Z1287,(R Z4766 u72 72),Z1287,Z1287⟩,⟨(R u108 Z2271 108),Z5399,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2992,Z6165,Z2992,Z2992⟩⟩,⟨⟨Z710,Z3877,Z7289,Z710⟩,⟨Z1520,(R Z4877 u72 72),Z1520,Z1520⟩,⟨Z2384,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R Z6367 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z194,Z3378,Z6663,Z194⟩,⟨Z949,Z4290,Z7783,Z949⟩,⟨(R Z1948 u54 54),(R (R Z5112 u26 26) u90 90),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2634 113),(R Z5793 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3578,Z7002,(R u1 Z424 1)⟩,⟨(R u118 Z1109 118),(R Z4602 u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2115,Z5295,Z2115,Z2115⟩,⟨(R u127 Z2834 127),Z6036,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3738,Z7190,(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1389 u95 95),(R Z4796 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2300,(R (R Z5424 u26 26) u90 90),Z2300,Z2300⟩,⟨(R u63 Z3037 63),Z6207,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7404 u88 88),(R u15 Z728 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z4901 u72 72),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5568 u26 26) u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3211 118),Z6419,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3242 63),Z6491,(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4068 u26 26) u90 90),(R Z7535 u88 88),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1786 u33 33),(R (R Z4976 u26 26) u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2514 49),(R Z5621 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z261,Z3452,(R Z6903 u88 88),Z261⟩,⟨Z985,(R (R Z4370 u26 26) u90 90),Z985,Z985⟩,⟨Z2029,Z5167,Z2029,Z2029⟩,⟨Z2682,(R Z5814 u102 102),Z2682,Z2682⟩⟩,⟨⟨Z489,Z3645,Z7049,Z489⟩,⟨(R (R Z1179 u88 88) u95 95),Z4680,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2159 u44 44),(R (R Z5335 u26 26) u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u118 Z2896 118),Z6087,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z660 79),Z3793,Z7224,(R u79 Z660 79)⟩,⟨(R u96 Z1438 96),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2348,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2348,Z2348⟩,⟨Z3099,Z6279,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u63 Z3266 63),Z6579,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4169,Z7587,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1830 34),Z5044,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2536 113),(R (R Z5759 u100 100) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3498,Z6935,(R (R Z299 u72 72) u102 102)⟩,⟨Z1046,(R (R Z4414 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2045,Z5207,Z2045,Z2045⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5839,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3680,Z7110,(R u15 Z531 15)⟩,⟨Z1235,(R (R Z4741 u72 72) u100 100),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5382 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2955 113),Z6135,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z694,Z3849,Z7261,Z694⟩,⟨Z1482,(R (R Z4864 u72 72) u100 100),Z1482,Z1482⟩,⟨Z2364,(R (R Z5528 u26 26) u90 90),Z2364,Z2364⟩,⟨Z3124,Z6328,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,Z6627,(R u65 Z127 65)⟩,⟨(R Z912 u90 90),(R (R Z4258 u26 26) u90 90),Z7677,(R Z912 u90 90)⟩,⟨(R Z1919 u102 102),(R Z5092 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5779 u100 100),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z367,Z3545,Z6970,Z367⟩,⟨Z1079,(R Z4562 u100 100),Z1079,Z1079⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5270 u100 100),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z5869,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z588 u44 44),Z3708,Z7157,(R Z588 u44 44)⟩,⟨Z1350,(R (R Z4774 u72 72) u100 100),Z1350,Z1350⟩,⟨(R u108 Z2278 108),Z5404,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3003,Z6176,Z3003,Z3003⟩⟩,⟨⟨Z714,Z3881,(R Z7313 u88 88),Z714⟩,⟨Z1534,(R Z4884 u72 72),Z1534,Z1534⟩,⟨Z2393,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2393,Z2393⟩,⟨Z3175,(R Z6373 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3394,Z6691,(R u1 Z212 1)⟩,⟨Z960,Z4300,Z7799,Z960⟩,⟨Z2001,(R (R Z5148 u100 100) u102 102),Z2001,Z2001⟩,⟨Z2647,(R Z5797 u102 102),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3585,Z7010,(R u65 Z440 65)⟩,⟨Z1119,(R Z4610 u102 102),Z1119,Z1119⟩,⟨Z2125,(R (R Z5313 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u127 Z2846 127),(R Z6047 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u108 Z610 108),Z3745,Z7199,(R u108 Z610 108)⟩,⟨Z1394,(R Z4800 u72 72),Z1394,Z1394⟩,⟨Z2319,(R (R Z5429 u26 26) u90 90),Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6219,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4012 u72 72) u100 100),Z7423,(R u15 Z732 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z4912 u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2454,(R (R Z5572 u26 26) u90 90),Z2454,Z2454⟩,⟨Z3215,Z6428,Z3215,Z3215⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39083 ok39083)
