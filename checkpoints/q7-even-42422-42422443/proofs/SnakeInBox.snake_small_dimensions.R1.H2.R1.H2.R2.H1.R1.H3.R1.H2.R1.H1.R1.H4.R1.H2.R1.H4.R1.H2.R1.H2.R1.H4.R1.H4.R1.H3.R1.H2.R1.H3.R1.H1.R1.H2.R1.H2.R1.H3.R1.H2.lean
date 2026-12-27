import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 532513) (lf 9150395794262824747036) (lf 532513) (lf 532513)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 945863683014803464) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3440993) (lf 5033271307) (lf 5033271307)) (node (lf 12953444497) (lf 819754091852234792) (lf 12953444497) (lf 12953444497)) (node (lf 647185) (lf 963880277192114248) (lf 647185) (lf 647185)) (node (lf 68727329169461) (lf 8560054943508725055508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 1080977167783411747) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1116988373152940076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 1044957718224109576) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 107763548520490) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 9298023783451228373008) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1135043453861691436) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 134153572876351) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 111057922768956) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 873778601320824964) (lf 3522871) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1368103) (lf 864776895999770652) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7527172404258653405242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630434348) (lf 6272640659568023879692) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945179827) (lf 1135007169977434152) (lf 133602945179827) (lf 133602945179827)) (node (lf 981902380672499858) (lf 8855365009061525962828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1117027414004498612) (lf 891820488291565588) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190509587) (lf 819734300642836496) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 1116992771199516716) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1004418175557320724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 828760191998033970) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 8043708236831480463376) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 7379535397975390371892) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 108864805371974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 8855355975473992138780) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996941) (lf 7600959383852160712768) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 8560117989505461846028) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412501) (lf 109956800512040) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 981897974504915022) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 882803394639970342) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 927820693310373904) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 981890277923356716) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 1099000916034355242) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 891813885987225656) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 9298275985030361579536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 9150485879449511854132) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 6567707497755597504520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 120959433277532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723179) (lf 100059182366760) (lf 59927477723179) (lf 59927477723179)) (node (lf 990904631520952460) (lf 9298140903429819285568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 107761535647756) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 131948912214056) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 1080983764853276756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 945863685028069414) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805747849) (lf 9150395787665754980368) (lf 10805747849) (lf 10805747849)) (node (lf 33539064438813) (lf 113255335444524) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 122609103093820) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 909828287046959160) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 864776894657429532) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 9150548929844295155764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 7748434226463977652232) (lf 136905372803301) (lf 136905372803301)) (lf 3490077)))) (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 1319057) (lf 7527091322972686172188) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 9150512902146787754038) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498567338) (lf 107761267212296) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 12886327440) (lf 98961684070440) (lf 12886327440) (lf 12886327440)) (node (lf 925769) (lf 1135017065582329928) (lf 925769) (lf 925769)) (node (lf 112434676543674628493180980) (lf 7305712375291212873748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570453523) (lf 6862891436130552741904) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 900818886352863276) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 122608700981260) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302006923448) (lf 1098971775351881770) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 8043681215233716191248) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 864786791604420654) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1004423676470984774) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1098997064119550012) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 9298059835337991585850) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 8560036924712169029644) (lf 7584211051) (lf 7584211051))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213631667) (lf 1080966172666970152) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 981896874993287244) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147507) (lf 990899680093896724) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981059645083369476) (lf 918813493921382416) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 918836583665713196) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956382669815962) (lf 122605479493652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1044932977064640562) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 963849490866536464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 122610311331932) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 111063828627530) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 8855364982673246896156) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315628109) (lf 9298059838636526469184) (lf 7315628109) (lf 7315628109)) (node (lf 8855513644349823500462) (lf 891789696731414540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095555379338) (lf 3187075) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524299797) (lf 1117002666804314152) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587159) (lf 8043744299713359953998) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 1761431) (lf 1134986279256424464) (lf 1761431) (lf 1761431)) (node (lf 855786745484361882) (lf 918844280247222316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053766861) (lf 1044957721042681906) (lf 139103053766861) (lf 139103053766861)) (node (lf 140754468946140) (lf 1044936275599523896) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489035404) (lf 837755296490520604) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 9150503893848021368884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 882796795556839432) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326221) (lf 134153572876396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152082650513412) (lf 3408215) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 112155286667304) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 7600977402648716738632) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 8117540246923703418892) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 1134986279256350736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1117010363385823272) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1135039055815114836) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 107763280478246) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139157) (lf 9297978747454954586128) (lf 14564139157) (lf 14564139157)) (node (lf 35738221977629) (lf 117653516222508) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 127558314950716) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 9003056044246666379320) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 85767544471580) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 9298239976024551850036) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465828) (lf 7969822176946659196936) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 7379535384781250838556) (lf 352291) (lf 352291)) (node (lf 972888033719779464) (lf 9298276005921082507318) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930661) (lf 9002956938666584981512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 837769590141796392) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 8855419050058031251528) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 801722104780570644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 7600761199080276983824) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 1116991671687872556) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191309338) (lf 122604942622732) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615675) (lf 972885283060777002) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 7600977371862391160848) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 927837186387722286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1004421477716131914) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 127550597431356) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298439) (lf 8043681221830785957916) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478226456770) (lf 1080966172667183162) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927759) (lf 8560054939110678544396) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017453136398098442) (lf 3178869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1089971177462849682) (lf 918839882200645672) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51132995624981) (lf 8855401037858544992332) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 8560199058696801173524) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 1116971880478474256) (lf 12147925139) (lf 12147925139)) (node (lf 1116998273120780468) (lf 1080966172666970156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389369947) (lf 122608701194278) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 909834888814346290) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 1134986279256752144) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 8043645206227906461748) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 134155384815724) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1044950575425060946) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 1116978477548601372) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 9150503900445091135552) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194665) (lf 76973062193164) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973575) (lf 3416479) (lf 1140973575) (lf 1140973575)) (node (lf 12416622771) (lf 1080976068271767592) (lf 12416622771) (lf 12416622771)) (node (lf 12617969311018801217558) (lf 9298140911126400680014) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66528306077785) (lf 107763280085030) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642887) (lf 7084360451406527102992) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 981894675969933356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 122608701341752) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056887) (lf 909834889216999480) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 927827290380107804) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 8043708256622689763380) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129453998121) (lf 9002758780282980319240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178773) (lf 8560280160873489334360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499207) (lf 3277145) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 119852807585832) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998050958) (lf 9150503904843137646664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 990868891083964428) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 109955994976291) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 9150666044325327929434) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 1044926380263669798) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14564139145) (lf 9150422809263519252496) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311901) (lf 138546787287084) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 111063828348991) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 115461874925628) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 1116978477548273692) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 909801896486076424) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 1867956) (lf 9150422815860589019164) (lf 1867956) (lf 1867956)) (node (lf 1044953874296242312) (lf 8043645209526441345082) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 1044909887589253128) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 927841584031383592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 9298276015816687157320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 107762072125460) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 8855139796094808195088) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 927841584031383596) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139083) (lf 1004400583371014164) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1098986072627380266) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 9150503874056812068880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 7084369478396991160372) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 1099000918181838922) (lf 1908965) (lf 1908965)) (node (lf 1157563659344281792) (lf 945864786552963142) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1220741) (lf 3522881) (lf 1220741) (lf 1220741)) (node (lf 126456052375686) (lf 7600977378459460927516) (lf 126456052375686) (lf 126456052375686)) (node (lf 8634058124478159274122) (lf 9298140900131284402234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 801717706734059532) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 1116998268757737512) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 9150666036628746534988) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 765703200144965670) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925125) (lf 837748699420786704) (lf 12147925125) (lf 12147925125)) (node (lf 67624059232307) (lf 918839882200645676) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718605853) (lf 1004418177033715754) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 1044942877635706930) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 8855419019271705673744) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412634141899923931268) (lf 7600959377255090946100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 630578718649188360) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 1044953873959944280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 13356032135) (lf 13356032135)) (node (lf 128654538793098) (lf 9298239962830412316700) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960038027460) (lf 9150512907644345892928) (lf 120960038027460) (lf 120960038027460)) (node (lf 140753663541480) (lf 945863683283238924) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 16443154611) (lf 1080977167783411752) (lf 16443154611) (lf 16443154611)) (node (lf 119311441748119) (lf 981902372551442516) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943320) (lf 1044926379994873894) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563860629) (lf 810727103401459728) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311931) (lf 927853678659469356) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763637916) (lf 1004423675531460664) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 1044942878038360120) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 1134992876326158364) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1080962874132299828) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 7453250292487068925960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293461) (lf 1098999263142969436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13490069641) (lf 3539291) (lf 13490069641) (lf 13490069641)) (node (lf 16040452239) (lf 810743593928343592) (lf 16040452239) (lf 16040452239)) (node (lf 7583948877) (lf 8043708267617806041160) (lf 7583948877) (lf 7583948877)) (node (lf 66528306159701) (lf 747678906030800916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956873) (lf 138546787147820) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 864786790262095916) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 127558314950719) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 828755793951522858) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878684649324680) (lf 7600923328666862616592) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723570745373) (lf 1080983764853276716) (lf 68723570745373) (lf 68723570745373)) (node (lf 876611) (lf 122610312052828) (lf 876611) (lf 876611)) (node (lf 8658067577) (lf 13154222140) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 7084360458003596869660) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 9150449851752004452406) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 74774038937608) (lf 7315742795) (lf 7315742795)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 1319069) (lf 9297969746852769595420) (lf 1319069) (lf 1319069)) (node (lf 119310502125705) (lf 9150485880549023481910) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 972885280779075592) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (node (lf 16174817455) (lf 837768490630152232) (lf 16174817455) (lf 16174817455)) (node (lf 630857) (lf 981894675970031688) (lf 630857) (lf 630857)) (node (lf 112434676557187077582389300) (lf 6789203541226405904404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 702640709391581200) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 819754091852234796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 1099000913752653832) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 891806189405831210) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 7527172381168909221904) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 810743596075876398) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 134155385471092) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 990907372917112892) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 7896071240443822080028) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 900822185693216826) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824868412175078228012) (lf 6789149493632830849036) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 864793387331960872) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 9150512914241415659596) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 909834886801080340) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 837748699420753936) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 1135007169977434156) (lf 136901614297269) (lf 136901614297269)) (node (lf 8191345281055680184474) (lf 1004421474092253204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 9002839868166017318962) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 8855364976076177129488) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 837768492375031860) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1044957723592818776) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 1098987173883838534) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 1333096278779019272) (lf 9150503880653881835548) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59929625469003) (lf 900825484228100160) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 828739304498331660) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538930286613) (lf 963880277192015912) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262711230484) (lf 1080977167783460942) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16577781943) (lf 8560090982201348735014) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 79170474704912) (lf 1237139) (lf 1237139)) (node (lf 138001260109995) (lf 1080969471201902636) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 122608701292594) (lf 6241755165) (lf 6241755165)) (node (lf 1153060609606975708) (lf 909828284765143096) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 85764860084252) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 9298059832039456702516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 882786899952041992) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1098999268511744092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 102258474057768) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960037978252) (lf 9150666030031676768320) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577896691) (lf 1098986070614114316) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 16443154581) (lf 136347495596072) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061571222) (lf 1117012562409111636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 972885282792341542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563942549) (lf 9297969740255699828752) (lf 14563942549) (lf 14563942549)) (node (lf 68723570860077) (lf 1080977167783411756) (lf 68723570860077) (lf 68723570860077)) (node (lf 761945) (lf 122609640030268) (lf 761945) (lf 761945)) (node (lf 2056439) (lf 8560262128882793775160) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 900805692213264412) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 8855419039062914973748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 9002812823478508863496) (lf 132506789388489) (lf 132506789388489)) (lf 3522845)))) (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 1581217) (lf 819740899725983772) (lf 1581217) (lf 1581217)) (node (lf 128106595131529) (lf 1080963973643927606) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 1098986070345678856) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 16107700398) (lf 1080962874132037672) (lf 16107700398) (lf 16107700398)) (node (lf 598033) (lf 8855401035659521736776) (lf 598033) (lf 598033)) (node (lf 112434676557187076642734132) (lf 7969795161945964691476) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10134659219) (lf 7084252365015470014480) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 98961684070444) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191374922) (lf 1004418175020449804) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854496202495295672) (lf 891820489767960618) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 8855337954478412857360) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 7527172397661583638574) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016514) (lf 1044957722384859206) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056833) (lf 1044956066809086012) (lf 1056833) (lf 1056833)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 7527172387765978988572) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 8855355991966666555450) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 6789167508031340363788) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213598867) (lf 1116994970222805032) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610195) (lf 1080976068271833164) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147495) (lf 1044942875622440980) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980840616371454885892) (lf 927820693310341136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136902151184565) (lf 927843783054671916) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 97863783120946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 981863889644453904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1099000919389798492) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 1098989372907094090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 32438613270539) (lf 963856087936303132) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241755149) (lf 7600977398250670227520) (lf 6241755149) (lf 6241755149)) (node (lf 1974385) (lf 972854491232043020) (lf 1974385) (lf 1974385))) (node (node (lf 918820095354028164) (lf 3219847) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950966136882) (lf 1135017065582231592) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003847) (lf 8855401038958056620110) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8560118003799113007142) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159251) (lf 6641611572038928285712) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078634) (lf 927851479636181036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733389981) (lf 122607492759602) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105000128732) (lf 101162318004280) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 270363) (lf 864776894657396764) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 9298077846437966217268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7969741112153366380552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375377) (lf 8560262136579375169606) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083120300038) (lf 3424599) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142328850567594852366) (lf 113254932512808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 918844280784126024) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 8560262104693537964044) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 4496654376) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1080983764853276712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401685) (lf 1135043453861691476) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 1098986072358944806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458889) (lf 7084387473004291375120) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311925) (lf 119852807913516) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 14966161468) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 1098979471933669432) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 963856087935975452) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 9298276004821570879540) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461640) (lf 828737105475076104) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 7527109337371195686940) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 7379562422871689527354) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 8117540244724680163336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 16107700368) (lf 864791188308672552) (lf 16107700368) (lf 16107700368)) (node (lf 50033618231379) (lf 9150566955237920948296) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 828743699323617300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 702640712344371216) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1135006070465789996) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 990899681570291754) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 918813494458548240) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 963865983540953134) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1004423676739420234) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 1099005860212703292) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 100067236438150) (lf 8855337961075482624028) (lf 100067236438150) (lf 100067236438150)) (node (lf 8043708269824413548682) (lf 1135009369000935482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 9002776796880513089548) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376486105234) (lf 927847081589604392) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327135158293) (lf 9150548943038434689100) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 1134986279256391696) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1116994970222805036) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1004423674323501094) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 945863685833375794) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 8855401004873196158992) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 9150449850652492824628) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 6124949611188743929864) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 115461875138642) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 1134992876326518812) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713566560397) (lf 9298077853035035983936) (lf 112713566560397) (lf 112713566560397)) (node (lf 8657969261) (lf 1098955282677465100) (lf 8657969261) (lf 8657969261))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 1117004865827602472) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 9150666037728258162766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 891803990382575654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 7379508356586416799760) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 1080973869248479276) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666272924) (lf 1004411580903374904) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007735) (lf 945863686236028984) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 85767544438812) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 8855364995867386429492) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 765686707470549000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195157) (lf 1044953868054364248) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 16040452267) (lf 131948911886376) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998018190) (lf 9298077857433082495048) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 9003056020057410568204) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214731785) (lf 131948911886371) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 1135039055815114792) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 9298239996915272777818) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641238745) (lf 801734196187250730) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 828750302433935496) (lf 9297996761853464100880) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33538661785629) (lf 1080981565829988396) (lf 33538661785629) (lf 33538661785629)) (node (lf 843843) (lf 122609104093258) (lf 843843) (lf 843843)) (node (lf 1958079) (lf 118760409858108) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 1134992876326191132) (lf 1826959) (lf 1826959)) (node (lf 7047159881) (lf 7527136373262611120182) (lf 7047159881) (lf 7047159881)) (node (lf 1925227) (lf 972852292208787464) (lf 1925227) (lf 1925227)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 1867908) (lf 9297996768450533867548) (lf 1867908) (lf 1867908)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 9003056017858387312648) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 100061195714600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020455122562727954) (lf 927853679062138956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 972858889278554132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 9150287701274697891856) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 100061195714604) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 122608701046804) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 8560262121186212380714) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 9298077826646756917264) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 7379517383576880857140) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1004421478253002834) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 972886384317235270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 918820091528314908) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 9298239979323086733370) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 828739301277106188) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093899) (lf 3342709) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864371) (lf 1135012667535654952) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 9298239989218691383372) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 882798996593393702) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 864770297587662864) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 927847081589604396) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 1004423674591936554) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 107764085784626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 9298140877041540218896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 900818887158333492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 882782501905465352) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 118760410021976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128655344099466) (lf 9298275991627431346204) (lf 128655344099466) (lf 128655344099466)) (node (lf 990904631520952460) (lf 1080969471202066496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 972885281047511052) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 1117005965339246632) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 1080981565829988436) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 91266713354278) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416376969) (lf 7896017190651223769104) (lf 12416376969) (lf 12416376969)) (node (lf 33539064504365) (lf 112155823800364) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297830044) (lf 122607895412792) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105591) (lf 107764488437816) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 810733698323677212) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1116991671688134708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 7969759126551875895304) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 1099005860212736104) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971407) (lf 900815587817930792) (lf 131403384971407) (lf 131403384971407)) (node (lf 647241) (lf 8855365006862502707272) (lf 647241) (lf 647241)) (node (lf 68727597867093) (lf 882796796362145812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 1116999922052169780) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 900815587817930796) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495457864) (lf 1004384089891045384) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956185273) (lf 882806693443338282) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320429704) (lf 864770298930003984) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 95509714816837451367415836) (lf 1135026961187029036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106994141370981130044981282) (lf 127556503011391) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 134153572876348) (lf 8658067569) (lf 8658067569))) (node (node (lf 270365) (lf 7379508363183486566428) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 9298023804341949300790) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742763) (lf 1098953083654209544) (lf 7315742763) (lf 7315742763)) (lf 3244331))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 7084369465202851627036) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 918834385179476022) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 990899679288590344) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 16174669969) (lf 864790088797028392) (lf 16174669969) (lf 16174669969)) (node (lf 925773) (lf 1080973869248577608) (lf 925773) (lf 925773)) (node (lf 112434676557187077582258228) (lf 801722101559345172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3422724115) (lf 702640709660016656) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837768490630152236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 1004384090159480844) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302812229816) (lf 972870983906459690) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 7600959357463881646096) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 9150395804158429397038) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1004418178912763974) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 1044953867785797692) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 30239321546759) (lf 8855301932278463594524) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509478091) (lf 8855337977568157040698) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623227781164) (lf 747674507984289804) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213615283) (lf 900822184887795752) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 9298086866831360507980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982748852) (lf 945863683820109844) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182836931262867980292) (lf 864770297587630096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 864793387331960876) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 1004423673115541524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 107764085391410) (lf 16846119099) (lf 16846119099))) (node (node (lf 85835946946058649289785356) (lf 9150512881256066826256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 9150422829054728552500) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1099000919121363032) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 972888583340490826) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064743432) (lf 9298077833243826683932) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 51132458688525) (lf 8855337980866691924032) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 9002839847275296391180) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3506553) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 981894675969933352) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 1117005965339295822) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 828753594928267302) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237127) (lf 1080943082922672144) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 1116998268757737516) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 1004418177570586674) (lf 8389369885) (lf 8389369885)) (node (lf 140754468946164) (lf 972878680487854136) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 990879889489084556) (lf 810733698323644444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834057990151) (lf 918833285667848244) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 6272640657369000624136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260685) (lf 127556503044200) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59927477723149) (lf 105557411594280) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 9002902897670079692812) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 810727101253836816) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 138546787287080) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 1135026961187029076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 990899681301856294) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416360585) (lf 7084369458605781860368) (lf 12416360585) (lf 12416360585)) (node (lf 68723570860061) (lf 1117005965339246636) (lf 68723570860061) (lf 68723570860061)) (node (lf 761889) (lf 120959097602108) (lf 761889) (lf 761889)) (node (lf 2056431) (lf 972878681830260792) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 918820090991181852) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 9150566944242804670516) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 828737102253850632) (lf 136904835899593) (lf 136904835899593)) (lf 3359007)))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 9150404801462079504412) (lf 12953329809) (lf 12953329809)) (node (lf 128107668906121) (lf 1116992771199762486) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712141) (lf 7969885227341442498568) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 16107552912) (lf 1116991671687872552) (lf 16107552912) (lf 16107552912)) (node (lf 925713) (lf 9150548940839411433544) (lf 925713) (lf 925713)) (node (lf 139104933028083) (lf 8117369114535909539860) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 7379400270195359711248) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 963869282075574316) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765561280206010400794) (lf 1004423672578670604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056315) (lf 909834888277475370) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 9150485859658302554128) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 900815588623450158) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 120953527566396) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 7600959364060951412764) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 9298077849736501100602) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 882798994848563212) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837769598330101906) (lf 1135009369000722472) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48933972369429) (lf 1117004865827668044) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 107762072518676) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645553156100) (lf 79170474672144) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622837) (lf 102260219002924) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 860288695038050342) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558125) (lf 1098976173398392882) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 1080943082922999824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 864790090139303988) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118569510) (lf 127558314983528) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326211) (lf 972892981387001938) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 981870486714220572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315496973) (lf 918839882737614912) (lf 7315496973) (lf 7315496973)) (node (lf 7584211053) (lf 990868890009960460) (lf 7584211053) (lf 7584211053))) (node (node (lf 918820095555379332) (lf 3375485) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11363716799950764785684) (lf 927853678659469352) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 47834326425623) (lf 9150548944137946316878) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393817) (lf 828753598149492774) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429642899) (lf 783705505637187600) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 109956800512044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 1099000916571226162) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468896988) (lf 1098979471933276216) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 270359) (lf 900805692213231644) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 927840484922605620) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 8560036922513145774088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 1044943972449714246) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152083120300036) (lf 3490135) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594819598) (lf 5637505064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998051014) (lf 8043699260418551283784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 972854492574449676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 131948911853603) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1117012562409111592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 8855419057754612645974) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 8560262118987189125158) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14563942537) (lf 837748701165731856) (lf 14563942537) (lf 14563942537)) (node (lf 35738221912093) (lf 131948912214060) (lf 35738221912093) (lf 35738221912093)) (node (lf 827459) (lf 134155384815676) (lf 827459) (lf 827459)) (node (lf 2023647) (lf 108864805060668) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 981870486713892892) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 8855274924974350483510) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 107761266819080) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 1138821) (lf 1138821)) (node (lf 15369412741) (lf 837755298235498524) (lf 15369412741) (lf 15369412741)) (node (lf 8560262138234951729288) (lf 7527136375461634375738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 8560262102494514708488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3457383) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 900819985864507432) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 9150666034429723279432) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028021) (lf 882806691966943252) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161207443) (lf 7895909104260166680592) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 864791188308672556) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1004393986301149204) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 1044942877098836010) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 8043699229632225706000) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1116988373153251374) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 1044957722653294666) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 134148204101692) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1155205) (lf 1155205)) (node (lf 126456052433063) (lf 9150485866255372320796) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634004080183119200394) (lf 8855401027962940342330) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 801717703512834060) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 3228021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089973376620322962) (lf 105558753935400) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672078421) (lf 8855419052257054507084) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130803) (lf 8560262109091584475156) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 810727101253910544) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 1135009369000722476) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 1004403883382341674) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 972885283597647922) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 9150548910053085855760) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878649893058) (lf 9298023803242437673012) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 1098993770953605202) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 102266259726474) (lf 9298140883638609985564) (lf 102266259726474) (lf 102266259726474)) (node (lf 121509793849485) (lf 927847081992372288) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 891820487754694668) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 1135019264605519912) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419557713690646) (lf 9298239990318203011150) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528305946681) (lf 972868784883204134) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659209) (lf 7527082309176361648144) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026797) (lf 1117002666804314156) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 1004413779926663224) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 972885284000301112) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 1080949679992406044) (lf 516111) (lf 516111)) (node (lf 127007083520135) (lf 9150512901047276126260) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751488355205487820872) (lf 882798994580127752) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227925) (lf 9003056061838852423768) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9731907717) (lf 3391835) (lf 9731907717) (lf 9731907717)) (node (lf 11745419407) (lf 136347495268392) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 927851480038883400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1098955282677858316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 131948912074796) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1135043453861691432) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 9298276025712291807322) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238713) (lf 882803394908405802) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972865490509791368) (lf 7379562399781945344016) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570810925) (lf 1117010363385823276) (lf 68723570810925) (lf 68723570810925)) (node (lf 843811) (lf 122609640964178) (lf 843811) (lf 843811)) (node (lf 9445859000902036996286) (lf 120959433146428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 7527055294175667142684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 7600923349557583544374) (lf 5973286921) (lf 5973286921)) (node (lf 7449976939) (lf 990866690986704904) (lf 7449976939) (lf 7449976939)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 15302295684) (lf 7379562406379015110684) (lf 15302295684) (lf 15302295684)) (node (lf 58829174300683) (lf 9150449853951027707962) (lf 58829174300683) (lf 58829174300683)) (node (lf 110016824881924623630630956) (lf 6567707499954620760076) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 1080963973643681832) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 7896134317226884448332) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 81371108704276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 9297861653864642740240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 963870381587218476) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 1004411578487455764) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 972870985248866346) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 927820693713305616) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559265) (lf 9150404814656219037748) (lf 17248559265) (lf 17248559265)) (node (lf 2007269) (lf 1004423677276291154) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 990900782826750022) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 57728185999399) (lf 7896125283639350624284) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241755211) (lf 9298276008120105762874) (lf 6241755211) (lf 6241755211)) (node (lf 16175194287) (lf 882806691430072332) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 918844280247222312) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308438262711230546) (lf 9298276018015710412876) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880279) (lf 8560054953404329705510) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 900799095143497744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 105558753935404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 1044957720505810986) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 1098986073164251186) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 9150666003643397701648) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878448541828) (lf 7896107282434980642868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 7969624018563054534664) (lf 16577781927) (lf 16577781927)) (node (lf 3391755) (lf 1098997069488488536) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422538) (lf 95660598984744) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 112713499443340) (lf 1116998268757901376) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679251) (lf 990899679557025804) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3408255) (lf 13892722831) (lf 13892722831)) (node (lf 12416622741) (lf 1135020364117164072) (lf 12416622741) (lf 12416622741)) (node (lf 119311441649815) (lf 1117010363385823316) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 1098969576328626214) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563860617) (lf 8043591143241168617488) (lf 14563860617) (lf 14563860617)) (node (lf 33539064504349) (lf 1080976068271767596) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1098986073566904376) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 819740897712635932) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 1135006070466052148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 8560054936911655288840) (lf 132506789404873) (lf 132506789404873)) (lf 3375389))) (node (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 95663149137960) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583948873) (lf 9150512912042392404040) (lf 7583948873) (lf 7583948873)) (node (lf 68727597867061) (lf 882798995385434132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715085) (lf 927851479636181027) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 95663149137964) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 122608700948488) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956054201) (lf 7969822195638356869162) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 972878685320413320) (lf 8855301925681393827856) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 95509714830349899516968988) (lf 1117024657037197356) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892581) (lf 127558315704424) (lf 1892581) (lf 1892581)) (node (lf 1056893) (lf 1044943972181000252) (lf 1056893) (lf 1056893))) (node (node (lf 4362346513) (lf 7527082315773431414812) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 7527172402059630149686) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 891820487486259208) (lf 7181262891) (lf 7181262891)) (lf 3260715))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 7379517370382741323804) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 9150503894947532996662) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 1044942874817134600) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 3514795) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174817425) (lf 900818886352863272) (lf 16174817425) (lf 16174817425)) (node (lf 630801) (lf 1117002666804412488) (lf 630801) (lf 630801)) (node (lf 112434528969722038816768052) (lf 882803393432010772) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 6641530507245635469328) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 864790088797028396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1004403881369075724) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 1044928579018129450) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 837765193840148526) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004421477447696454) (lf 1990887) (lf 1990887)) (node (lf 1056881) (lf 118754504278076) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455051) (lf 9150485882748046737466) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 882796795825274892) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888517) (lf 3260781) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816619585683) (lf 102260219002920) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 963882476215369804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 972885281584381972) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156114) (lf 900799095143464976) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16711622839) (lf 900822184887795756) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1044957719029415956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 990889780730888242) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 9298086833846011674640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 9297996781644673400884) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1044957723861254236) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 1044946177378549834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 927827290783072284) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 9150485886046581620800) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 107761535254540) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 1080973869248479272) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1135020364117213262) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 882806693174902822) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1499287) (lf 1116971880478507024) (lf 1499287) (lf 1499287)) (node (lf 138001260044443) (lf 1135012667535654956) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 1004423675128807474) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 990893079265771576) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990878240020267148) (lf 819740897712603164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687883271) (lf 8855355988668131672116) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129454243881) (lf 747672308961034248) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293453) (lf 1099005865581510760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351112876580225036) (lf 109955994976296) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5302214727) (lf 9298276011418640646208) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 9002920912068589207564) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 810727102260609040) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1080981565829988392) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1117024657037197396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1044942876830400550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563844233) (lf 9150404794865009737744) (lf 14563844233) (lf 14563844233)) (node (lf 35738221977645) (lf 1135020364117164076) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443753328672) (lf 122610311200828) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056415) (lf 1044936275868319800) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 927827290380140572) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 9150666023434607001652) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 882806691161636872) (lf 136905372803273) (lf 136905372803273)) (lf 3408159)))) (node (node (node (node (lf 548875) (lf 3227955) (lf 548875) (lf 548875)) (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 1044953874296258756) (lf 1135007169977679926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712109) (lf 891787500258377736) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 131954281660560) (lf 1135006070465789992) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716463577138528272) (lf 9298122893429356281928) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 136905641320629) (lf 8560090972305744085012) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 7526974222785304559632) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 1080962874132037676) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374874) (lf 1044957718492545036) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615707) (lf 945863685296504874) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 9298059812248247402512) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 918829987132964910) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1004418179181199434) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1098999263142838332) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 127005338427527) (lf 900805693018800156) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 8855364999165921312826) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 7969759128750899150860) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376620331187) (lf 900825483422728232) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327672045651) (lf 1135019264605585484) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 1098986071150985236) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 1080943082922639376) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 981886979388424236) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 107764958674982) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 891820490304831538) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1116971880478834704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840344261) (lf 7896071253637961613364) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 1099005867393450088) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 990907379896516690) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 1080949679992766492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468941) (lf 8855355995265201438784) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211049) (lf 1044912086343712780) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136852) (lf 112155823800360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12618104419557713788998) (lf 8855419053356566134862) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 70926621122665) (lf 9002839861568947552294) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159239) (lf 6862999522521609830416) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 963880277192015916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053652125) (lf 122607895019576) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 891820490707484728) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 918820090991149084) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 7896134304032744914996) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 747672312182259720) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 8117540285406610391122) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907719) (lf 3211609) (lf 9731907719) (lf 9731907719)) (node (lf 11745452199) (lf 117653515894824) (lf 11745452199) (lf 11745452199)) (node (lf 999912930287337614) (lf 8855355999663247949896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 9002983962463372509196) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 131948912074792) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 1135026961187029032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 9150666042126304673878) (lf 5973401673) (lf 5973401673)) (node (lf 141303956283609) (lf 9002983976757023670310) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139169) (lf 8855274904083629555728) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311917) (lf 136347495596076) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 122608835657798) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 111063828348988) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 1080949679992438812) (lf 1826967) (lf 1826967)) (node (lf 48933166964745) (lf 9297996782744185028662) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465800) (lf 891787497708158984) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 1474692) (lf 8855274910680699322396) (lf 1474692) (lf 1474692)) (node (lf 1044953874296258696) (lf 864793388674187322) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 972852293551194120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624369291) (lf 3178857) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 918834384642424872) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 9298239987019668127816) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641205941) (lf 9002839851673342902292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 8043483056850111528976) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 900819985864507436) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 1004396185324437524) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 107763548913706) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 8855355968876922372112) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1135002771931168814) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 122609103372362) (lf 15638241477) (lf 15638241477)) (node (lf 17248952513) (lf 909835989533933638) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 126455515504774) (lf 9298059818845317169180) (lf 126455515504774) (lf 126455515504774)) (node (lf 8634058123378647646346) (lf 8855419042361449857082) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 882803392895139852) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3277173) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 1080969471201902632) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 9298140910026889052236) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130791) (lf 1044916484659019796) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147990677) (lf 819734300642869264) (lf 12147990677) (lf 12147990677)) (node (lf 33539064487963) (lf 900825483422728236) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398294557) (lf 122608701227050) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 990899682107162674) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 9298122862643030704144) (lf 88521223348365) (lf 88521223348365)) (node (lf 918844288368394372) (lf 7527172400960118521908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 990910678431400024) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124075) (lf 9150666010240467468316) (lf 128655344124075) (lf 128655344124075)) (node (lf 121509793800333) (lf 8855365002464456196160) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952553) (lf 909834886264209420) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 12148170901) (lf 113255335444520) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748167) (lf 9298276019115222040654) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 990883183661121574) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376981) (lf 7600869285471334072336) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026781) (lf 1135017065582231596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763637916) (lf 1004418177973239864) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14093889000144529899582) (lf 990899682509815864) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10551816850932691550222) (lf 1116978477548240924) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 963869282075836468) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 7305676339897124077576) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277077) (lf 1098997064119713880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490004101) (lf 3490139) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 138546786959400) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 7896134315027861192776) (lf 647245) (lf 647245)) (node (lf 2007157) (lf 6567788569145960087572) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 138546786959395) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 810743593928343596) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 9298276037806919712880) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 801734199408476202) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878685320429716) (lf 7527136352371890192400) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570810909) (lf 1135024762163740716) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 122610043617368) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 127556503011388) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 783712102706954268) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 864791189650931766) (lf 7047028745) (lf 7047028745)) (node (lf 8255283307) (lf 1044909887320457224) (lf 8255283307) (lf 8255283307)) (lf 3522857)))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1204363) (lf 1204363)) (node (lf 15302295684) (lf 7527136358968959959068) (lf 15302295684) (lf 15302295684)) (node (lf 99740291233317385855918146) (lf 9298023806540972556346) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016382146554406048989228) (lf 882786900220477452) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888523) (lf 3309929) (lf 24740957888523) (lf 24740957888523)) (node (lf 100617462112403) (lf 1116992771199516712) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 8043708269816829296716) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 1098959680723976212) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1220629) (lf 79167790317584) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 1080963973643681836) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407790235) (lf 1004413777510744084) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 1098971775352274986) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 7896134284241535614992) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 7084387492795500675124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 1044957723190165586) (lf 1876165) (lf 1876165)) (node (lf 3195139) (lf 1044943978355294278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497035) (lf 7527172407557188288576) (lf 7315497035) (lf 7315497035)) (node (lf 16040943823) (lf 7969822179145682452492) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299827) (lf 927851479636181032) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 963883575726997582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 801731997163995174) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 918813493921415184) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 963875879145439276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 122606955888682) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 107764488044600) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 9298239956233342550032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 8855337974269622157364) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 1044956072983199836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3342675) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124898317) (lf 98959536521256) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960038027404) (lf 1135012667535818816) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679219) (lf 1044942875085570060) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 16443187381) (lf 117653516222504) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061571270) (lf 1135024762163740756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 909834888009039910) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14564139159) (lf 8855247882485865283600) (lf 14564139159) (lf 14564139159)) (node (lf 68723570860085) (lf 1135019264605519916) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 14966882364) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 891813888537444408) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 837755296490553372) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 8855401024664405458996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 882803392626704392) (lf 136904835915977) (lf 136904835915977)) (lf 3391773))) (node (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1116988373152940072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925775) (lf 9298086864632337252424) (lf 925775) (lf 925775)) (node (lf 66528305913909) (lf 7453250299084138692628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805715081) (lf 1117004865827602499) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 1080959575597105196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 1004418174752014344) (lf 14564384969) (lf 14564384969)) (node (lf 136904835801273) (lf 828755797172748330) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1135039055815114796) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 14966882412) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 108858899480636) (lf 8658067521) (lf 8658067521))) (node (node (lf 270353) (lf 8855247889082935050268) (lf 270353) (lf 270353)) (node (lf 110514274869385) (lf 900819986669961270) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 909834885995773960) (lf 16040943819) (lf 16040943819)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p34191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44f60c081a8a27712cc7d7513989663ec289bc19501ae07d20e6c7832266124c439887511b6234443e8869215e073426951358f0613dc29f911b03f622243f181a8834f1e0c27b911b03f622240d387e390761f8a0d3c1a904ca069a888c201222144ce0c287132263124c287512f841205ca896c71b06950eee01883baa257157c28251298b6a17b2893c6390c6e162a892c38b028e0bfa891c187004144860fd853f223f1e0c85786d9223b2204460c8c31181446e0fd853f0acd44662da85e8a22f09dc32a828aa16b167c85a51159d5e3ef42568fb4a2271d6c3b18742894719cc2514b339666289c50c835513e10f4e2af86c107a61392251c11b094544463c5856720e63fda887c1830926143287ac3ab0c0e162a599d0f5168a0d5c599510d806640a2819c03720650d361c4834ca21707640f18172900320b440043bd88a20ef2884c1e103de05ca883c03d0779441687b820303c6070a881c1110949440687c90fca1ff1d743a450fd809a08e287dc55d0abe127a87cc5bd0b721dd214cc213053143de1018172a1eb0d841b68c1ca1e70eb408884a2a1e31c6c1a650618f1e4182877c791073d43b61d684a2913f227c3dcc87b0f713fa63b7876d1fd143ae104817aa1d3051c1824e67875210042d983de9ccb39942338e669f473e8c2338faaa1cf16d411a50e5870e082c1cf50e3840a153c86f434f87120d3a870c3890e360d3a86fc18b03894376303809904b5436e3bc867d0e7143662ce82d9043d191632286410b15435e108807f049d43564c18a2b01422d22869cfb907e23e6a868d0170f7d433e3b187590e1132ee65a8531197543363bd8738a1970524271500b874617f480590c4a19307640f18174a18f0e243328669069543161088085049d430e0ec81e302f543062cf803d043942fe2ce869ca17b21ec3ec50bb8cae19543ba50b9806a085a3edc82d0fb542de3b287590b32196285ac03d043542ce2c285870e4d3fe62df8ff8a163048c0d4422f8ed21d94117827ea15f13dc2b350ad8f221d221cac77d06fe08041b78394a1571dfc1c950a985c6424a853c07f20a542962c987310c45428e32f84b9020a04a414c90a1901a1f4284fc0cd0f1a1dd284ec3a90ac2157c1f1509b8dd21bec3ba5099897204a284bc27f0126039c21a50198cbe12e4082868920320a6a406c8c91019425616e909380720872848c20902fb0374080417982f2076c0be508f8236129a176c38305d941ae1bf906aa11b0ea402980e707c5422e1788ff8a113023c2195087891a11fc4c85085905e202646d8808a107077c0f88100a10321fc3efc8d10fbd41fe105907d829205ea066c7170e2a162a064c0c9002a033283dc08f086941e638c854d0e9141de0c1851088e315840738470a0eb023c21b5073906e22164438884a0e31664837c035043541b61c1831120d708041cb5069841204040ba808f20cf00cc0858020a0cb051c105832502f5418e1c4872320c318dc3ba505f8ce6046c15841c98cc6162c35b86a0838f071c0ec81c8a09f15ec8278622a0bb16ac02383caa0b7082408047b391961eca82cc04500d13d96075828c9dfb38fc7b28efc8e171c6c3ba47078e161d6c38350578f1e1d0a82ac72f089e188a829c025089a03c405750518af6413e45088c91115413639784bb0d11412e2fc861ea09300ac07d80c6a08f17ec131861ea08b080c0bb5041805e4102821c0c5036206dc0fa48a5917a2292820c0fb01893d562cf8f54a07f15fc12c503d8e621a2281dc6c502a60c0a7b2c2631ec940e6328861ea06f006c00a807aa06b05840aa81f4a067115c1de50318966041c095502f8d8a054c27147d7874a1974083849a8ddb22b43eb46e38dc61bb43ba502d8dbe206c46d88bea057166410c5029811a0312813c6e70df21dd2312c3ab204d0bde17b862180aa08e22b4c6250ad21882813c607013210d2812c72306950436046826f04b1042e086810b03e9406640688c911611fb680c87ec88e3191c238474d8ac2191c23a43b7874e0eda3a5c74b0eb21d32811c2db1fe140860a3832102e5401e2b084708fe73fec0fa47af8f5e1fca421c87b10851fe680387f8908f2324423501f874e0ef280ec2e3107b167410e479d8f3a20f280dc3a70b3e0ef280cc8c9112d400e1d39002a02f23243fc5015907e2122809c14903e922662fd85f91e1920462d383c88f431e8444c47a78f4e204241fc7a1107d404616e8216a01f166410d500d874e0eea805c4210f561ffa804c623108e401e46488a08fdf232c3f750058b32167c7e250038b360ef2427c10f02791eae3d5884ea00323243f64883901e1fee45e87fa8f9b220c45787cc9fff05340a880209ffb053c0a580209ff705140a180209ff3016411c41d58aba108c23841d183aa0744388833f0e76208c46d88cc9fef0dfc1ca4ff585a6306608782b08d4b028407a469f8d4a160434f4bf997f20c641858317153d2fe660c8bf9061a2ae260cc30f06362a4a597cc1906ce0d4c597852d165930667fa8c1906b614b45a04c198a5a30627facb3d06b6305a7f9c9af09e226a27f8c10f0cd20ac27f7c1db03c607127f6c203028e05ea7f5c189031a10da7f4c1b3037207d27f3c1dd03ca07127f2c7610eb2062c1a64fe3891a260a7f0c48713153f7e028805503e93f7601b84530779) (ReplayFast.packedGroup 6 0x473e0a38302a39b160415842ab8e3e063c1558350a397108c8e4c1970a4d1f9e3ef87e68fc71f8c46b51c78836108c5f2870f0a161ce42558bda8a23061428851c589ea01e45e051c391f60ec48e0c12f00410eae1d5817d028602dc05e8020a37f2f245ea863b20aa11b484cc3cd2131415620d842320aa2f928dec1dd03d605d28ddc0cf01ba09ac31a8bd4a37316d48dbc04d046d46d60f58176a36718f432c51b18b6a08da8d7c77f1fed46b60c68526a35716fc1f051a983ca04028d3c1830a7246963878510a34701e408051a18846149a8cfc0792121467603c817ca337108c23841d18e221cec0e888cd101209aa8ccc423032e1c942935197879a11ba8cac3cd08e6464e3b584e4a32307e43c48ff6a31f40ac32c518d8eea462e33186a08f9f1f3c41b51898f163fda8c3c47105194616017821ea30742040d55181a15205d28b1c079041207ec2a48be517b6060c8c08be7050e2ecc3c58ff72222458c41b84eb0fc22f840d48149023e05d28c0c1fb0f0e11fc5ea80dd02fa027422a81ab08de1f7c1e6887f17c213ac2b3517f828e0cc28bec0dd22d545ee2ca85eca2f306040d55177811e032a8bad0a700f545ce0c1870f226145c631a826ca29316d487e51378e1e143a83bcbe5083641da890c86b09a5447e0f5817aa22b22b443f50e9842e00bc20c50618c7645ac8309006900320043f450af88c611742118554a13342645f050ab831a2f92853c049009607d2851c7a90fc942662758bdaa12f18ec239506d8c761962834c3cd09c941865f2841b20ab1c3c83b504d805e085a821c77d0a8a159a80cc11b0ce60aca805c013003a04f2471c7390b261cea1d5c3ab20d109f61c6827c91c300cc82141cd8d5a07320d3c53f034d237e27b911e91bb0e2c87448db8426406246cc213214523461d59096919f13dc89048cba2924452464c0272131230e3c190ae917b164c82648b78b264152352c1f70d4922be2ae9136910f1c5c830487b810a402a1dec3ab07790dfe1bf90aa90ef098c85348118742204241dc78b20d90e5e1bf839684d70e14135424f8422093a126c21104990f2e1d083ca85df0e0c1774229841e08a2113c20f044d09b61c2826c88430e8c21042eb87060baa14dc21305350e4e1bf839287230dfc1c84499874a12621e4c3a1079120e641d8838904320ec41047f790761fda0ebc88703ad219644388648fc3221c3f0482d910e21da3e7c8870f9d004641680108f9320b43e447bb905a1eea40ac82d10291ea643d87a890b321ec42c47c790f61f1a42ec87b10b916b645785ac900f22bc40348639186218a40cc8c3103121ae461886a810f234404348ad91a2233a43ac8d110e92186468886090072344401488d91b622323d6c8db0f5921ce46d887290cf236c433482391b6208a40dc8db1035225645688b690e322b4438482b915a20aa42bc8bd10ad212e45e884a905322f441447c3917a1f0a437c8cb10dd215646588548fd723243f5479b91921e6a42dc8c910b51d5e47087569127238c3ab489191ba1d5a447c8df0ead223646c87568b5b22542d6457b911e15ea445c88d0af51fae445857a8fd3224c2bd47e5912215ea0ebc7eb03ad1ef63f481d68f5b1f940eb40878f7a021a008c7ad00211ea63d480108f4b1e9400847a38f4600423cfc79f00211e6e3cd8010a2df118c21b433d87020cf219fc381067d107e1d1841e89370e9424d514f8402453a896c38922590eee1d383baa1df0e1c87750ff8eca43fa819c3a72065441e1d39106a197157c86550f1871243c2871c0c121c5440e1d69102a2db0ca4872508b8b7e422a835c78b20d543162fe90c4845f038c117508987564222847c673211d41d61d59074a0f70eac83d505d87424172812c3892049404601c901084ff0e3413f44758ac211d27eec3ab1fb90ee61d383b88a43157429043b5874e0ed221cc3ab087110ce1d5843288630eac218446f8ac211ba236c56108d911ce2b0847286030e2c180430587160c12183c38b060d127e1d6849e86a30e241a8434b87120d2a1a4c3890691129e1d684a689430eb425043e187520f82273c55f09cd13962af84e489c7157c27142ff87160bfa181c38b06050f8e1d483e287bf0ea41ef43db87520f6a1eec3a907b910d61d58434886f0eac21b44a5875a129226fc55f09bd13862af84e0873f0e1c1cf516b8c760752294c55d0a5114962ae85248a47157429145278aba149a7f5c3ab1fd5454e1d49152a2a30c9c8a843d389fe0f4a87dc3ad21f542a62ce90a8a05f157c817503b871640ea801c03b200545a60828299214204aa8b2c38309d213fc5ed8be10efa459488d47e78fce075a8b3cee31dd51f6643d87d902511fd646187f490db221c43651658d66050444082ef103b230c40e516389d2450c5ed5161831606fa10ec233046a004c2be821ca2bf05940b48418a2bb0dbc5885147a28e3baa8adc27122b3024412c5157a17a22e28aac5bd0b6a1c0a13ec77504fa07d28a9c0590b7e0f8a2c1c0e301be008200cc0190b06086a8a8c38b0d76051c181514f8f16159a843c485210d45368938658a293452425584b91d49452e1ab9142a2933eb42598ea689470eb42514ee39dc612e473d51479dc212cc73d514586da450e29f911087a705241e95141805e43f42be821aa27f16d480780130471)) (q (ReplayFast.packedGroup 6 0x3fec5f08be783ca03948e081c297c3158423981f507a2448a5edca010d4a06142408bd50c76122c5e088fb038e3f9c0e290ab1c9a11cc0c3818901e20f44010802d1be928065f3848d12c211fc5ea86a5040a061447d848509122f245e080c102fa071c0e2850b805a01c48fd41858d4a14ac0c28bc9140225846968287176641dc82a8beb0a9a2f945ed848308ee08043c58bc117aa037431d900708e6106c1df83cd17c2124c2758567110221f44358873099e1d4c285509981ba18ec1e68472a0ef34b45008961050e2ecc0c28bc90a5611dc5ea80dd0c7611cc241911121322f02696c185179212145f34a01830a121c5e441858d4a153c5f58185140234b45f39055850e2e12696c6a5018208148b24a01830a1a942a78beb14022e168ae8bb2951b00b4853802094031a944b0848d17ce12045ea863b09162f040c288fb040e1e5c5008455037a030c05d8a8d0cb128062a78beb12c212345f38b1106c62e940c582070f2e0e7c80881be830b1a942a78beb0efa152c5f2870f17b614ac5008bb3040244447fb84eb09ea20dc4188be1178220b4456855f0292080c39c84ab0a1e142c0bf818508362e941c481f5170a258406080d701b206fc8e1845c970b12342408be717aa18ec1e6846c940328043524a8d88da3fec200840502e928065008be7050e25842408bd50c761e5c8c74a01840e1234244847f12c22f045ea80c123391fce88a85668d4b1a945e48483178242e48df46a58fe62fac6968a010d4a2ecc0fc8b85013a2c441b69189106e1f845468be70f1e1d248f1871b23d22e92546c6a5176628045468b8516220db404e87f317d61e2c69681f908fe2f5406e91cb240614cc5f28423200e1d748f14b858d4a2ecc50091e70fe62fac6968a010d4a2ecc0fc9189106e20b45c28be70f1e1d2422f91e30e1a1c6483b4b8588fe2f5424490e08fe71a945d9878b140207e41b891af0a8a20c43f98bc9090a2f9c8c68b11013a47fc30c920302fe48523f9ca010d4a2ecc0fc8d2d06e215146b28d670f162a3447d8b85013a03f407b80bf0172480c0bf87f2970b28043528bb303f246bc41788091a5a15141b88a8d1c9a41545ea847f17ce0a145c28b1101aa47ac1318f8ca0ab280454686a5176607e48d78837105a4154870d1bb178141562a2848908f62f9c82a8bd4a0c300c41db4d2d8d4a2ecc50091e722c62f24905809d0d4a2ecc3c5906117ce34b42958a0103f2480c8ff817f030243845d2522386da480a905d1631792120c8df8bc0a2c71a945d98a0123ce482c5e08d2d0a562a348b18a00a4172f6c3528bb3140213d48a28b10a0c341843528bb30f1234b42958a0103f215245f2848908fe060c5e08bd5237602748f39202a377467c5464d2d8a5628043528bb303f22fac1b8877f235e20dc3f08d2d179246ec5f3918d013a480c8f4817f03062e945f28725069e47fe0468a8d08ee2f5414280f70c7609648e2c607200d463650086a517660dc48c651bf951a11dc8cf8bd4a31b2c4430c918ca37734b4830c485179134b650086a5176607e45f591af105e202441b87e1105a0dc42958a8d222213a46968be717b615548e284eb17c208240a4907d02ea047c0d7809d151a1a941428b851622040419881e5237640bc12382490a2a47fa82ac0dd20c134b6295848908fe2f045ea80dd20aa42642374b9d891a2f9c3c7920a951b46fc4b086a517661234245848117ce2f045ea878f0c761f2c32c838d071617745c28b9d066208d45468311044634b28dfcbeb12c228043528bb303f246bc41b882d110a12342458481090e15148a78be7237e2f02352d0b90d4948861e8846ea31b02a472846a58d4a0a1c5f3820d22cb122423f8bc1233a2f52352c961140245945f590b90d4945962468be70f2e0e1c3e5c8fb091612045e08bd50ac218ec32c85dd0bc603348c687448d4b082c58880a106f21a942a28e4c8d4b14ac2468be705062e140698b1106f202842458481090e2f045ea8bc90c76459402e86a50f9621cc82a846d07fe391a8b2c48d17ce1e5c588837901422a341418b85073e0c241928b9d0446459471290e71ff2105a90fc14702ed48762bf85890d41486e38d87910e8a48662ce8218a393096412a86072391485e10b8219002a40fa90ac77f0fbe22b48f4873b174a1c341a752138406070a908c86b1101483e1e88472a41b1e3c3a4520b8e921d2c3b287150cb248262ca86a0a40f21d443f52058926142a901cff7035648063f08836a3ff0d3c5d251fd8292139a7f8c18b21be1c6c0fa834d038602dc05e8ff10e8d47ee0c38189004147e60fa82fb04fd47de0c590e09fe33ff47f851f58b361a828f9c75b0ec61d228f8c62323df1f2445551ed8d7a1dd2336c66d0ee947ae31a826aa15714ac29890ab038947a60c08357035546be1b891aea3cf0db4588463386ca18ca8f2c03902e5478e29585330e921c645f251e18b364032809c55f2025477e4568830a3bb04d48e051db84920cfa8ecc86b09a9475e3e487e8a3431c640c691a0a397060c0c08be5174a1c648e551d5806e0eda8e9c1eb02e547467fe830491c71c9429446b18d66050426a46338e2206041c085450efa07ec43e887f10461f7c456833f067a06a40d5873b0e72238c03f85fb0cbe0414051861f1142405c40687eb049a0a6435886331119) (q (ReplayFast.packedGroup 6 0x32a2965c6d10ba94b263038436a073113481c52c7889a03c405a52c5802a0962961c16f02be07d2960c551031a156a934c5f90ca249a2947c0810bf24a3a95fc5a707e201141e452278b4e0fc491352bd85924a0c0ce88b9217a40c286bc5fb04c6435a95dc2f104714ae638d8744979316a45e452b787ee19442eb52b58fde1e7a947c4470841217e947885ea567052427052b18ec61d6c957c6990e894ab604b8099069d46263629188a5570f6c1f1804f0831402604085f9088e40242104b8585b62e12901c1f924054aa6084866109354a9e006829aa54b0d6458352a38dee1a7a950c839118d30e661c853314354a7e44a88a6a4bf115492f529d853620543f4529b901a209a94cc7850db6231c41c8396a52f1e141cb529586e22cd23ecc6890fb222e2949c57f0b121a6a948c365182d4a3e3ed8128a51b1e6c3e8528b802e007c063461f8bf6187a944c01b018d4a1e2c385810bd94a162fd862306ca4312941c4b30cba40f293dc38d070e0a4245bc5fb116d489e022927a9a5f1dcc3b08d2f244d4a06033927f913e175a93ec417201949ee23383c8a4f3167c83752778b4e175a80ad01508411ffe91b87ff0f8e48e293ac66721d949ce42187e4900317f440090c4a4e3004c10d4c0d86223032937c513093d49b619a8b26a4d7181c04c825ca4d310fc30f50e78da231c2697d0e71a5d499e2fe8420a4c7498c8ab88c8a4c716441609262a4cb20fc3cf52638cbe494a873c38b071a439a930c5e70e01480690081a8a4bf144c83a525d809e0f8292dc08120a5496604080b2a4af0d5c1b88c32a4ab0e842d387eaa4a71b4425c8686a4a3166c819524f86ca2c92913c38d070e489a926c1ed03be05ca925c6670d350ed620385970769102e20583b980620ee2924c59d0435491e3988b80a48b0e241c69234a487095c12a92418afe005410d523f826e2cca697d0b51a5d48f619a8b34a47704a48ab8686a47301fc0595237866a17ec86b5235811a0952919c3f10b4e0f2e02283caa1e7135c87952318b660f82917c66102121262916c59b245710241dd522588164892914c65f0d0d489e32c828aa44b165c1dd52158e0605a4380483d805e20f2907c2af055a482e2c08017043d47fe1c5838d23d3013411951e787021c444464ba1a3ce2ea41ac8ba0a3cf0d7c1b58c12912720e44494985a3ce123423f8984a3cf262c2408c7a8cdb19c4336473b8e221cea279c6ad09e61b6275ace6b033a3ad28f1c14902e94766049808908b9472e0608205038947260cb87250a492e963be8ba4a38f035c06c8020a38b06240c391c380ea01bc01047cf8f9e0e5a8e0c6b302820bba8dfc5450355419e7fe8021053e0c0a669c08d20cd31f6669848908fe31f28ddc48908f629228d2c47f146546860fd81830a66460e8c18566867f07ec19f519da33a3d9c36a8fdaa33b1b4436b8f6aa31b46348c7cb7b0a6627ca8c6c5310a8a27b28c4c15309cd459635686daa2c7061c0df515d823204540fa51238a82150c2978a54a22b15042a1853b14a543861948172934b121c23b89a4a1570e240c581f4a127039431d920ea0ef062c1a74cc5998a12044d74cd3992a11ec669505582821acc8ec88329fe3096431f91c49fdf3fbc4de848119a53fbe246847f1349393632380e708e534b616b909297d708048c445118e2614425f3c54923412f965f289a508f626325f2c48b090231f25f0c477090e120c4c24bdb831643c25c2c6690d411f865c2819723920d3a2f8c1e522b60d3a19fc1810e2614cc19f87e1035517be2f7857d0be1075e0a086b303ae207c1764bd5805603125e4c04304512f060a984e4976705242724ba58ace445439c48219042224a0e8c24903a12e760c581c2970b10ac0ca85269403108c5004b11832207d2500c7590eba209629381e5200d1f863f0882492c3010c2d490a291f700cc06247cb829241a214ac29506051a960f2852687571e84445418591f61a940c28a0107561f2c4b08205050e2f6c5d98bd50ac20374588836f06aa2fac5d2878f07123fc23e5c3ab0d4a2e745f587cb040e2e125cec18517391f2e3528185140212045ea8561090e2f241d588fb0f962e941c4818b21be070c06180bb16220dbc5d982831ff607d40728021021e0d341a4872304b11f2e1d5836316210eae3528185140223ec3e5820517b62f5406e863b08e60eac5f58be51792120c5e083d117c202dc05e8021030e04bc0e14be181ba08140be81c71fde071401681e703122f825f2c78f01ba18ec2398205018205f40e3874b0cb2118c0168595080a40321d5c7cb17b62f5406e8a010c7611cc80385610d4a06141438bb30402462441b8885040a23ec5f28bc90a82120c6b2914f178213a41e8807907552f963e58bdb17aa0374500863b200e106c3528185050e2ecc1009189106e20b410280c122d607148558be502fe46925edc6a5040a061447d847b08ee2f045e480c10a17071c7f381c50a1604023e5c185140225845ed8beb0f1e1f2c3b4874897b725843528bdb03ba081c7268bb297b71a940c2896109022f542438bc911f62f6c06180bb1a5a2ecc5f38e4d940207fc8c48831115a20dc41688850efa12045ea863b090e2f248b5900717ca14c48e3914e9a5b1a940c28a0112c2121c5e48bdb0176030c2408bd50c76122c5e088fb070e) (ReplayFast.packedGroup 6 0x346487d84a10426161c2c08103003a48ac84e8cfb1a3a009423380450f3e20fc95f44cd888a02740f981e10aba15846588d7d25e634042668d0f1a060fec20481010aea361467f846701e2267429689a08aeb11146588d7d1a0213346878d031aa612bc2ba4d038ebe1db469e912a8aeb02740f981e107f610246c681011a06119c07885749aa711146588d010a1213346c38d0fa5e61d7c3b687010ac615746d28d9b095e343a266ccb1088a35f468092f31aa6133266cc0f1131113362af855d099a36946d084a919b1133604e80830da2366c25784cc9aa71b24979809d010607cc2af81e10aba1584282816902ce0fec0808d531b42340c6c685092619354e2ae85610da6355c6a984af0a12119c6604d01810636646c48d010da61b446aa81691b2136263af876d242934066cc92f31b1e12bc04e81f303c215846808d9102ce04046624d7d996211146c48d7c9b2b157c2b092f49b13020c6b98d831b121b4c0b48d509b27157c2b085a90b4e362e69891531add36266c192f31aea12bc2848d878ebe1db469e8ce29afb32c422280830ebe1db43808d731b0635dc36884b519c614246a4d2f31ae9338e2ae8ce299b314242788cd89a1f14246714cb19b26343c9798d9d01061dc43af855f0aba36a422386590ca232d46588493195534f60b487029a4f157c2b085a90b4e34cc8a98d88888b42a42224d0f813a117a266c50903e607842ae85611982158c23384811b0e13344d54d018ac6364a48bc5030d3d1116978809d03e607840f4855d1a4a347c0e08d210a12111452684a91a36348c9168cfb020203c448b44459a3e34949788d21013a1d9c29f845f088933e6334810f05b60aca664c6d9193f2304447499f85be0862426c4552111011e02385ab07911ef632e92f720611e8e2af855d094243ec00e8587213915d62af855d0ac2267c24989a08997159c1e3d11d0dbd03ce2bf825a810735f404183c701e6107e3b3875f0aba115c3a2855081e71dc43af865901e6367c664841f092634f46ca81f303c2132c233847f0902362c4d684cda61e0402265c1f303c21584661848d091226748d18c74883f0f1c0798d9f010636bc6d68d3d1b2a1dc40f9875f03c21db42ae8561083e12cc2558d271b4605a40b3870322560fec6c58659087e119c64f8ccf08ae123408089a0883f15842ae8cc10ee21d7c32c9310878f03cc6cf80831b5e36b469e8d950ece1d7c2ae8da70e8612bc284872f19c903ce9798d271a7a36542af855d094243ec00e85870b0242746c580f308ce020c6d78dad1a7a36543b3875f0ac24a3c68790331b4e1d0c25d872f198d03ce2ae855f0942007487d8587213a362c2c08017203e020c6d792f31a4e0e9c8478d490582041432f82131b5a164c69e8d950bf20e8c664884d0f56212c44a87e5117a0f1c6d384571a1e020401487a281074be42cd86771a7a36541d18cc919f21dc43af85612302368c9158d012152349c8848107004e0c2437b912b07ca0fec32c8d8b099a132c2338045083e214442487bb107e01941e480eb01e603b42ba8fef00221b7404188c10f79107e8c08da30b3648ac85491090dee44ac69e8d9507f6362c2338dad087e17e420f928f0a12343c9288da6a30333240f781e109d2131c6c59181261f157c2b0930ea62311fc670530f809e0ffc1ee530d81e2119c4d048b784c622da69ec55f0aba34f46cf8561261a10e400f84a0a61b34f46cf858921f534f62ae85611a7a343c84484531af935a62ae8a530a66339269ed3091a7a35a46938dad04c64c346d3930f215236bc39784af16e14c3e6b48d27261a1d9c3af92faa61b35a4693930d0aba15442288d7ca61b1d9c3af90a90e894c262ae8561260f02643038438a5ff19a41594d699b5a047c6b492ff1afa4c1c6d784b326124c2e2289300a61336bc04e87670ebe07840f48da703821d0c3978a52a60f047c04e81f303c207a491693011a0211446d381c1020212c40788912a5ff047c66481ef03c2368c0ba84c71b164bfc1ff8d7c9ad306746b4530580360312981c55d0aa14c062ae8561086610c400a857f203d4bb62af855d25d94bfe2af855d0ac20f6c1ee858525fb006c21c52fba1521d0a97bd1570d1147ae06a91eaa5eb100c9754c778abe158463b8ccb25ea12044d949a9890226a2664ccc90ee21d7c32c4cc999924bdc2af856108fe121464e52f9a5e2367a97bc55f0ac2332c23b8cb0a5eb15842af8ccb03e6078423d810100f2322a676c7c30f4533260f9855f03c215846648c77199611ec2408c8b234626ca63bc1f30abe07842b0847f091a122463b91a3133d33266648da708ae35f2664ccc90abe14b466d855f0ac211fc65f4cc98abe15742b08ced08fe33228efd1df0e714bce2af855d25dd4bc633390faa5df044425052ed875a423a975c04f07b91cf63be873ca5d301e414952e794a64b962988a4ca5c71c940cb834ea35701648d551bb8a7a19ec46191a5a23a1b6a516d1bb234a28b2970c7930e111c2e3c7870a8253041432f82c102524286850829aa35307648d452538b22494a96fc33304b54b7637f85eca1af0a6c44190d6a5b716cc1ef52d982561bb43e252d78b12096a96ac85d10254b4e3c9870125a31dac32c5039a0a240e2222c4910a561112967c2c9033a40c2966c7190a4111162908509088a)))) (q (q (ReplayFast.packedGroup 6 0x3640fa4d599ab235741f48e069abb35646fe4d5b8b52089a6acc3f707d63e7a6abd0f91fbe08e26aac1e903ce19b41594d538ac203740fa4d4f8a66159a699c4f11a65353630380990a9e153421b4d4b8c7e162a6a3c1fb0f16488a6a2c0970a3610da6a0c08d04b534fe3c68700915f082445791c3162315745884d3d840a03040be4d3b840e0e7a690c4ad097234846c14d39830634d60fd81aa9a671e0c8b24d2d8b3e441a695c65f053134a6263922e9a4f0b541584d2588fe2d2a691c32502ed2b7e2788ade9a434bc46ba469d8cd21a7268fcad708fe2b8268eccd90219346615b8218843f167410f4d178f06468268accc3090226b220fd251083d267e2ce899e99b31674689899f19b1344e2ce8d009a23009c82c4d0f8b3e00f493e421f85be087a577c59f007a2bba686c55f0ac2362a685c3e50a09341e85e81249a0b158403c8cc49a0715f4680c02f043533fe40682130fd60a6c2f992de99f700ac07d807a99f30bc4158801d257533d615b921899e30adc8604cef803a08e2671c7b30fa5336608f910899af42d46c94ccb823e332a668d0010f61333e04682589983330429e8cd0899b00dc806410d899a30e408643ab8756175a086cccb1a36133420f810c999742a4266810d037a31863b3875f0aba1d142aa4c1187da35da266c3a71a0a40442664aef87f640323d1c5f90fd513366838d1101061d7c3b690a90e0619448548d1301061b4c3b8875f0cb24bcc685855f0aba33c4677849319cd04363b3875f0f464bec3d1810d007240742668db11b561cd46b644cd899a1cbc3998d6a899b36a43988d66821b1e8c01c83a701061d7c3b6901d20221c0c2668d0d1b5236ac6ac86d317022bbc837857f021a34ec1308d6695df35640f7876d060a34cc60882e91a8e142608782d7239a34b2266c75f0eda00e480e90110e06020c6658ccf15de4bcc66c8509099a14b46754509810607a42ae85610a1231846b68d610da6422466b91cb09022702630c0830ee21d7c6718db11b324c246308d4099c71b4c2578cea99b3353c6ab8cd90a12355266ccd5b01061dc43af93091a6a318632c82610ca22dfa577c1e120221d7c1cf8039203a157467a8c6125e613345778d5d095e3392577c55d063a2bba667c1e120221d7c1cf8039203a15746678cd914aa33d4630836d19c6353a66ccccf03c240443af839f19b2356c6a782611a6a4c246aa850925e6355a66cc53319b1338e3698d6c99b328a452d831d13b1332e0f081e90aba344c68381c50da633d42998a5a8f4734946948ccb1a561cbc3b3875f0e86349469480830ee21d7c0f081e90aba070c32c86510f462962667c55d231d332e1d38d05187300d492448b78072086a32dc48116cd0e9e1d38c3919b230e46658d23074e4c2468b8ccf1a4a196c69588b71a3622a42cf922b0f8e21dc67d465b8106333c61c8ccb1a4602743b881f30ebe07849788d211a3648b432c8cfb02021944078865a99970e9c61c8ccb19b34c2c68d4ccb9872158c6924c398106333c1d38c392612332c979876703d235d432e86611b06350c1a78cf899974bcc2c793091a6e364c6ba821104c617ec1d29038987342a49799309013a020c3b887670ebe07840f4855d26164c043a1843b0cb2430415b82d7069e07146658ce30422098c2fd8cd91ac636746a28731066a30e266cc58f074a197466c90a50e62229c82788951a4e12bc3444cd999b2359a665cd411b4235b46a686610212332a679c67f19d1338e69c8d3b19b31cbc257865119d1333e1d38ccf260235fa667c3a71a524c2404e8d7f08a236a469f87670ebe07840f4855d215243046d8874305ae0d3c6b581c51a960cd43998c38936700e410b47a38a6633ca32dc55f0aba26ca2e3c1090535011e2338046888b171c3f543a7874e111432d87a3216a020c3b3875f0eda42a46c190111aa21c0c3698745248e357a665c33521ad26e62d48043047e089a4d9c9ad1372124c4d94cb185c61d123d1c7a3218235fa3d1c2e30ece1d7c2ae87450cf304dc2aa465b888a020c3b3875f03c207a43b6865b1ad600e480e90111b62356c381839f058a1b4c0c282d7069a48fa32dc2651ac2111c04e80830ee207cc3af81e10ac2194432c90b508ba328423d848118de468c4cb4575a16a1172266cda10da6355a24bc2e91a611256100878b072e41cc8a744459a3e111468d83a3010615d43b8875f0abe15742b0844108ce0fa424b8d290cb2163c2fc8651251e31ec4808ccf1996212442387ab075e1e8445087e51986175430d865b092a19e4364872921f61a6c75944978abe158464e8c69092e33ec2048d2309d6326a24bc09d03e607842b0805d01e204044c844459a3e020c68e84451a3634a42b0855f22a634549878cfb008608fc01287a31a42083c04083a30aea163c2fc8497112e4ada24bc79b092e1faa222cd1d1a364c3c67d809d01061dc40f9875f03c215740808d290cb203c432889b8874f02740f081e9088a13346928d1f03820e9c68d45758abe15842d485a71a2a454c68e43a79a56020c3af876d074e348c38086d1096a338c2998a50874f0e9c6908509013a07cc0f0855d0aea32c468e930f19f604041fb8cd8996315742b083e908ce31e22bac09d03e607842ae856107f6102468e8cfb02024c321d3c3a701020e8c2af855d211e) (ReplayFast.packedGroup 6 0x13dc29e8ba4a773255c23d8952a543120462051d7a5421b724a8c98106ee2542354c6a90d56475a4b5d3b912160d944b553bb86d60d7c60e53b986b20dc448453b7a54245924bed3b712f91f2e27f87caa76f12144bb53b5823612924c1cbe11322260a9d9c13721ed4ec62aa8458a71b0a749c6834c87271abc1898392989f12342438c4ea75f4ebc1b58371120d4ebe48e836912c54eb61ec805aa7574d0c64b53a988f6269a9d3c3d100b5171e32f85c68e77151439d53a58b6e0f8a1e3c3c70acd0e4e3c283929e47036402d4e0d9e460fdc1f48e0c9e4738541f58fca9e433ddc1fc8dec84bb180412e4e938a6614fc6414c658b6e0f6a324c57d0c91306e15e8f22944b3194512836518351b867a68e9305823c821d6c3ad0dc14e8e18c8c0298af315c23f8485189519262bf8648a17f19a485f4acd811602240fa492b959a24ac23b8928a74311ec495539f80a60f7a9cec60104b14e6e209841909fe0f8a9ccc4ef15d148de86b9236a72f02540fa539589fe2eca9becffb26fa0082890c881092244829c9c1b101954e460fd927ca71f0a74878938d83c60c0a3f9c7f3189611ec61f536582a64d94183538b98aa11ec621508188ce31026d6c545210236b29c4c1ff24f94e1e3008256a70b00d481451bf854a46fa1e3c6ad078d4aae955840ea383088c8e0538386a6298a9c0c5af0bd54dfe2459344a6fb04c40b9535d86424d7298bc319262d0dfe0fc837106fe4a849b5537b8b0e1624324529ba5360dea0a7c3030602053c11b53798696407680e834ca6ef064c12c41a98a8e06a29a1c77903f64d0a858c18106ba42c29bac29d06994dce3008ccea6e3447436e534386ee151433e93430acd4dbe3b2875d0e894db62d785e89a97190c6a5536b8ef219ec36d536986ee27829b3c55508c14bee97d88be875b0eb41d484dea6cb0eb4339858aa34b19fc8d25363836a032a9b0c31301614d7e0a3832721d54d7615091cea6b713e42778b74a6b317342e98a728dc33ffc27246dd8dc21d4436e53578eba1dac34b832d0e054d560c681c0a6a719ec39c535181d207d29a7c1fb12154d362a48526a6971a0409184bea69319fc33e8ae4a68f14ec29e8b5ea68b250423d893ca687220443f88c1115a1b6c3a990daa68312442944cbda1da14a2644cc99191219fc5e147e3997a19fc5e541a98e721f8c0d4533f8d0206128f3d1e70fb94cf633e867b15111fce23b848318811cee3f9873aa6734ce4241933b88f62d6299ccb4b08ee2d2299bc59f0b3a3f2299ac54f0e914cce05189e2a663007c00e80e8a65f0a7481d532d82a60c1a566c48715991cf63f9873ca65705042694d1789d2345a994c48d08fe2502840d0810acd4c9e3c18af090430e0c359882123814c963be853d0acd4c8e2a2837120e54c8614e90f08f3f019c3d9879ea63f07ec8bcc36122f114862938521032243b298ec6ad09a94c6e8a98412a4ef27741b88b22a1a7434c701489f808a227c93b4b1d8d5e2c7298ccb710a822d6a98bc36920e54c560cb818f09494c4e0a98304a05b40b48e04cd199a226e2988c1f906e20dfa987c8751061072e23f8ab2835f1bfc2f741ad835a072c0d752af8eca1d74957530d824644d2985cbd30902257a982cab706262a7297dc81b23814be62958462a5eb24bc23f892aa5e7115c1db52dfa0320c1a96dc04b09cd4b3e6558615195d4b1e30a861718e54af62a4874298af313c23b8c56a147041485152bb832e0d4295bc059046d4a3623d8c5695ab185430b8ad48fdb16a44dc87ed0bad268e4d18477132d0e4e1c99283a5421b7a1d5c5a9075533ce33e8cf2a4fb1abc63c526980ae13741f052478f62019a91fc013260948de0b8815b09c90f065358a67078229ba917c6af0db548b61f88fa0a0e7453c8398d98913f227c0334fd78da63f5a911cb0b16e219f45b740b5803e0312058c6af0dbd000e05a800301614856202804f25b547362408b62a37f062c1a651bb88aa41ea8d7cc9f0dbd468e8d1836b06a62cd28d1cb2506be2d1a8c8ca6514ee0d64531518f811a031a8c0d28d025545ce340867f170145b608982b0a21f0d3c83b81930195442601580c6a20308140df50fb94e62b4430c8af2a1c309a44dc50d7809e0f7a84ed0dd08b9423e32f81050535416655d8379139540e6168834ca067041469550318036096280ec09504b11ef625987bc90030e8c40047ff84ca1ffa7efc58f256d3ace164928298f31de463c4db18b264af26d7c025258d36b60fd91be8fc31c943f041cd89e207326d5d1ff2201236e16088da91b30b0446c48d1871a23426aac1171aa9353e0fd8d4e9a7314cc69c470b87121c2a6d4c029259d369e2c792689b4b098491b4da3841643826d0c53722e5367e29b910e849b098c1264d9d86da46425e4c23f1791366e0fc91ae9b331e2c1c84d93805e403a6c8c0dd212d363e3c8916c9b1b00dc2299176959b1204566424d80fe17ec1264d8b8a2610da09ec10b0279142e102850a9b13109c070846e97831b145e04d878b5e16c43ba440b8b2e102a63cc4f723750bb635782ec934326844c4848118f126166b589849343122c23d89a09b0b015c1ee4d7d9c060fac7cd4d6d8bfe10e26b5c48b091211ec4d14d678b6e0f7a6b1c05303e92646241848b08f626426b0c48b0912120c4cb4d5d840a)) (q (ReplayFast.packedGroup 6 0x143c434c87510d1460e0fd9182a9bb16cc1ed54c589fe432a0cac1952989536e0a494d9840605d2a6bc2d906990dfe189837ea9a7065c47184a329a553560cb94d38e4a0d32a68c32f21c9235e46b88391fed403601b83cf2019533e2d9925ca0d31ae427e9068a99b165432c54cb8b2a1a6aa64c667219551c63ae875b28e1531e1e687cb0ed611b2a62c1910041530e1968178a9831e349f854bf8c764e02a5ec1e508d614a2a5dc4e109be07ac3b58472a9730f3c3218472a96f079429446a588da11bc3b286a491c7065c471471d8e3a1c842c554b58c76401aa59c0dd08e552c601d900c8d7b16c435e858aa95f135c2898d8b0b12127aa56c26f256d52ae01a80c4a95315c4929485790ae210242ac56f0c35212642a8848a94f18eca52c7930cb1528e3258292a943023c063549f811640d2a4ec43b1a59526e044808f200d04460888020a933198414c549780de43aaa4ac50100d5524e39885930c392f86017804d00f5260e4c18be1090231a29c3d38724d6401aa48c38b0d761dd2964c0992591522e02c948aa91f17842ed858aa91b3c2c78a83f11ba94cce0529332a91716fc1ef54898d821392a43c5850afe17b2157c66d055d3226644933f177619f4643533f8cf64cfaa42c66f0cd61dd2a41c6bd0eea19bc2734bc5995e2f1433e8cac8ccb16d411c46638cca198c3ba53b783fa1e149db8396a90307dc1bc80a1035551fe2ce86a2a5ab197c0848d2b25aa1262a3ed0750e46181c1a7547b8e1e14d439b54798bce196209dc1330276160aa3bc1fd06aa3fda8b8c34d023a1c9438f849e97a303548b84bcf8abe15742b08bcf17a2124c5e654758d6e1ad42c55473864e2372a38c3cd20d207ac239546f8bce4b82a36c5df0bca0332a35c3cd1c9951a66c98100a8cf18ec3c786591b26037431d878f040a040405e900f0cb101b63468d3e80d71ae4272400180da000403554658b2e4032a31cb37063a2d52a23d4471581516e2dd8774a6934d24a2d54539742514aa30d0c90381517e2cf900ca8bb04d4097838d0b0607d40c491dca8b70614571868115e9516686e827ea8af0d7c1b58c16a8ab07f47fb545398920d4c6145451828e05caa27c1fd23ad513603d8049009e11caa25c3e100a6401a952cb05254a2c4aa24c04f00f5511e57185cd15c14a0e9418396a88b180c2185443865234eaa20c7650eb21962a1fc5dd0bc6033296fc153178240bc95b92de825b17842ed80cc824f04b40028126a87b041c0828f32a82b0d644e443a987525052a1dcaa5139a0d5c557543993962aec1b28aa2a85f0d6452c53f9952e4d729f7cffb115d4f5e1048137238a06fa9aed3d71eb13ace2c98eb29b6300a46d841cd8a5a073285fc2d9217d4c4e35f935ca37f1c7c8df52db8d8a4c4a95bc5bf256d4a76109929ca50b098494251f9871a47e2658c7650eba16bc9fc87449903013c96d4c51990250bc2758c8c980f32c403a93ee97e7191c31d828a952f2a5c6038bf318a1301e188831d180d2fce18a8bf2a7f31a649fc541b8be6096a601d41b18060c5418e8bf0a86f14ac24a5399a7324fa2601cc030622311aa0ac5b70b151106a0a8440a86b3d6c2268e3ca8671e0c2b35431887e3d42a17c4f71903321c2788c8096372c6c1118afca85b11548bb542b96b211fc5ae53d596724f544f244419cc211047d45429958e121455e5365a6ca40baa13c489090611ec650542582b607d2a11c3cd178150860269402a82f505c53953d189663962957c00d015932c695793d1279232c489743b7807a0edaa0fc47b167550763e488ab0ad12a6e1898a9a8b7316e411a541b955e2b241898a949de30c1415a4ddd853a44b26e2c5990bd534966928b529b7f377411e8dc49b6736fc11e8db29563299453a831314c12a5e5698ab106262a5a6e7cef11c3208f46e74ef1848208ec77854198b324db2a0bc47f14d5505621f844d1cad434643b90d104993b166f28ec5047e3d22790cf211ee5504e5578a6706da2732a08c20103f6272aa07c5d30ba2339a9e7d3cf18dd503624a8b3ca4cf02149334b2d967a27a41ab8b2ca8170834877540996da11fc5b054079ff644baa02c31d062a2c52a01c5b9046d50067ae84b31ea54ffe2a481989bc3197432f8de0a7fb370c70584b31c014fee0058064a7f31a542f653f785c205d29fad1fd0a094abe957906ea7e71d943ae8745255e1a448935305a60a2bc29f8c32d0e094e6627c9398a7df4abc10d53eda22229926f4cec91ec608fc6f453eb88ee31ea9f4cac909ee2b0265cc5d30ba232e29f3cdd507ee3c529f2cded07ee3dda9f1cffb02f54ed633993b499631d943ae8cb0a3e317ec131807f23e202ba9eed3dd143a2cdc1b08c12a7c313fc83e53df8a6632a29eed3dd06da0d5c59353dd93c60d5450853db89ee28ea9ecc17302f2052428253d787d23d3a9eac35706da2ca28ebc78523ae0e5a9e9c36118294a368ae84a098834a346208c44a51b122494653d185be4dba9e7c47f18d1310623f8c40a79b451464253cb8d2a1c0a3dbc8950f6d4dde896937721e14f260ed81eb02014f1e35684cea78b3dd421e8f6ea7871c3c0c185390a1d4f061a98c3ca77f4efc1ac837114314efe52d83571879233e33b88cea68305fc9a0498192d6260219ec1e303d6026c7fd42ed85da073c19e53bd8cf6) (q (ReplayFast.packedGroup 6 0x54f4a3c55e78c7651e2af2d5e51025351e2998d46abcb216424755e3820a197c94e55e1980e5742ab2d5e108b944ce2f386b909fa4b82862c1e721891cee0fd873a9b5b07ec6d650b18efe44ca7d7c1fb2161264625a8fae930726444c1551386465592a00c66f280154160729504a69b1c649a654e1864a544aa4bc145292d052e0a594e080db1ad403645838032160a39dc77d0e754dfe1f2937e9003084440041d78706075a9d3c0e5274d4d863c29360abc3118c2a58438abbf113471b55dd81ba401aaedcbeb210a09b2425c84b24cd57660a38306abaf076c1cf41a9830206a2a4ac1492929575627b9324aba7170cae8c78f0cb151e63c99478a8ab07ac13f513386b25152434c8692265573e2118824ab9b190413f55cb865e0ca434f55c98032082409a91dd238e02dc08055c783f61514a1955c5803204b485d556f8ec61d6cab7834cab8700648d480bd23f557063c180b0a7af006407d93d6ab7f135c8d555bd869a0d24addc605199d453600c87930bce4532adcc26f051556de37286ef0ee92b7e27b8adeab6b46acad9d55711b956be2468485127d170635b85c0a3bf1dfc8ef83909afb56bc6be55b186d62912708c23f228d378e00c871f0e46523a6f0cde11bc6198470855af87ea0f9c6fe4faf89563eba254c4b509523ed2ad5c0e72b5556b6073832f2b57037414445238a52148c38c855aab5300640f580e101ca05ec0888176a8e351c483655a793a62ad49918ae4ab4b46a40df55a387e23d3aad0c32f052549863c99260ab1b1accac650b18a7e42c29e5c78d2795567e3ca8793051d56761b89110ab37124c25f54818efa159a3f3c0d30fce5202accc20b064a43baacbc20b21dd565629e8494ab27124cac8c4d3039e44daac7cfc91f56111c731555d8e220804aae558d89264caaac5c31d264556263cb8d3aa27b0d9489e558786920d2c0ec95858eb20e7a8e0c30d238112b62568faeab0712a4752520386e2480aac0c203037e55fe0f18176aafb0fcc7cf5201a402515239cc70f0efe1ce2abdc28500f543160f4877491070cd414d8883218955e60c58348aaef3eec7d284471cb536b63be8daca9ef0a7418082ff0ec653daabac7630eb21c12ab9c38f052555c63b18744a40f14b446141d186c607426d0c54503f61df42758da1240e159aab7c1d9073d55b610390ee8353048c34081a8aad7052427f84e0aad318ec236474d81ce1d32ab3c203026e070aab2c29d29c504ce0c381330385558e10381c2aac30c9c90f555f840642aa9aac20326a94fa69f484f909ea2b8aaaec3592779556e34b8706aab30c14aabc5bb0d8a4972765c2231d95555619292daaaa72a941658acaaaa314fc8c1554f88fe2afa98ec13f2639293629785430a7629329f7c07527dd553604b8438aa974c8c4815351959a4d429b2c6c526c955265278c5b264633a2aa3c78d0e1155162898554a85f11c4a734a25944a50bc50b8371187550be1ab942ea39b47344a2532d89022b6208dd32d023640baaa1c78d0d45550633384a4aa7f02440498608aa7b1dac3ae8708aa771a34349858aaa73121c4af4fd79fae3f4aa9bc20328ba05daa9acf731d3212e47bd5533871a037c04b81f4aa6313dc2758ae8a5731e4495c552f9d5e12d4754552d84b20954302834ca553141c954552ba1521c1aa94c3e30b0a10e2a93c43f1f4d549635c84e2aa473aac25c8fc6924324941898920a54f0cd4953824eaa4318ec9d2551f81ba52d2a8ec1490d721404271551b8b6a5452a8cc54f08c5545e18a8b98aa2b051c310400b8cbe0aec005532d8d8a4cb2a89c20b28a1539ea739152a12b166484a5333a66624f2a88c6030a3210daa87c0990c0e0962a86d4850949542e28984a4a6930adc9a454738d7651caa84c29d22a1541e13086230ff243120d5c18106ca06aaa82c63b07b211caa68c79529a14cd63c89334a70f09540709386a4a3070c92881be974f2e9c5da83551625540e3768124aa03162425251ed8abe47b2a7fc66d056948ee32e8107247553f610281c2822300b408854fb8bf210fc31154f983be07b40ba54f783c60d32261c56709862186430887ea4071dfc0c18539240553d685a8412a9e7108c2a4863b104940c62be85870d453e5611a82330b0a40c2784cf9504c63c22165c35f05954e5e12a8091272d53c618e906aa803145424f533da8023a525e2d33d151d1f8e5e2933f0fc553be9da9188a933112c2248e6082130424a4c54ed9eee0fa47b64bfb8cf62fea594d4ed16be0d6459454ed86de0d546164cb999722b4c2e68ad0a9d7185c30c8ce8a9d316142bf85e8a9cf40bc7fc54e597824adc96d54e38d760c0aa70c29f05fd165e2cb85b307fa17b295ad1fb037d089e95a8226a8d31dcc0f8876103be0e341c3828b0cb241c4a348288a98341c4a3440b38052067405945d78b52175a6aac6f322f51766016813d036640d21a2c14707161dd446e830706420d146aa42e98d2a530214cc5fb0c4508a651d8545195d002e2d482e9047a176444b9001101a08a400582989af342d46bc545f8072403a40dc21100fe1e6a40bc03d28bd1cf63be873c8937041c25982ed8cba126a0c8c19102390b2e18782970e2219f4176881705950bb640d882305d9537e95b80e7291521d62a281fb17491d4629a91328e9f1d443a7849309a6) (ReplayFast.packedGroup 6 0x15c604188868ac3020c87c455f810636aa2aec0832135131e041909e8957020c37144978106418a085c083021510f6041877483eb020c0fa4421aa622b8a1d3c77926a507ce18e84f7092907bea3a8704815f11c47f8400d8106358c1ef4005801a001405741e9a24628fa0f0c5770ae2108400483c8821b269465184811331020e85a81e9021a35dc6ca8d6f074e35cc23393df03de360c8448d7f0b2610f4041907103d204346bb8d951ade0e9c6b984671afe07bc6c1908927be164c21e808303e607842b0845d2982260a041c7710ebe1584041865907d2125a21ec43f0bf2119c0f487710ebe15841f2840d0106196466b865112021f9493987ab001210821d3c84d1a1235fc226884d1a124c2469b8d7f0bf6098c0f78d83074e22848528d5e874f4c2469b8d7f0bf607bc6c185930422213468481e9021a35dc6ca8d6f27be422480b87eb049a16842d58269236e34c2086c1ef095613a46c1908903d204343af855f0eda0e9c04187010b221b44608868718a222cc03c87a11fe6123496543c389de33721d3c56103d248546b783e7074e0f0a1e2c5ab0fd50f0e0f784ab09d2360c0f4875f0abe1db46a887050daa341462843a783de360c6b784ab07ce0e9c2338d731afe164c4268d09261234dc03f85fb042207a42af81651776346c03c8029135235bc9ef81ef1b06422426383c3078a428c6cb43a789d207a4086875f0abe1db42b08bcd197e31d427893f11a0907be0f4810d03de157c0f0856125e232dc6ba83a71a1221346b987671a3a48546b7855d09d2131c0bb8467179e32fc21e84f71999157668e8cb719fa35da24bc65118f50e9e04e92f1196e35d40f4810d03de1db42b08d0d1aee336468d83a7242a16546b7855d170a059424b83031a86204c8a4884310ba34c469484f520b9157665b8d7725e235d42b081e9242a35bc263810d0abe1bd421e855d17ae13d45de455d8eda51bc63b443d887a35e42ae86950cf1343668e8cfd83d21034379912a996f32dc0f4484d887a35e42ae85611099332e2c085e88957360c69084ab1a92346a5ddc10d0abe2eec1968c5098c3120455941e983d207bc0f0817328be332a20fc017201d07a6972841f03d21d9e6308d1c883f3184041843d1af21dc43b3875f0ac200d420f821f1afe357c67e87451b061cc498184550cb235cc3288af319aa08fc2338d0ca60710f49818d7898c341c481582df25ca07a60f081e9037e10f46308d78abaf161c35053df874235ba608c3e51821043608682b724320adc9ef410daade043416482b72182357aac9c01f04b555be15b902aa84b004c11b53dfa182360a24bcd5103de1db41818d432292125c08452e5a12a332a965ccd725953046608855f0ac235dc6b783f925d633f282ec4c720b9323e27c84f1191d35a62e685d113ad303618e8c0c996f489468e443d996e10f49ef92e51ad14f7e296855d0a7e14f452a52e5887a15742a292e4a60325ec2408c54998f035431a95da998314f42968b7a937740441cf443d996e14ac0f4843d239615844dd852d0a62331c24089b0937715742b089ab090233024d5c9ab0a7a26ea65bc52b0ece1d7c3a4443d8a5607a421e9567087a14ac0f081e9205642e466581c0996b32d42968caa995332a429e852d196d28fe9808a450a6228fa654ccaf0a6232a2980c5330a8a32da21ec43d0aba4bb6976853f27bd4bb651f852d14754a260099288a113197432f8d979aea4bb46a1443da112112421e8d96a11315742b09089260235fc2278d08a65713dc88d500b864e1aeca3987090b6a46dc11b81791fda402a3a3c4a50cce1c543a350cd860a0c1c19082b291ab1dac3ae86430c7e1a3c38248d391aa20b4469886b2b251ace359932a919b0c7cab7938d06061d64aeb464f8efa433446988cd1182223432786d88d2f02540b594248d1f1a5c347858aa6cb4d9495b8bc0ac1b197c2c987310bf61a244589017101a4a9a91dc2c724751a762ca86f50d39582e0cb872525c60d34a87905f11c5476e135875523b54af638c92bcac131ae438251378a7244dab03cffb02e91a8e2ca86a2977b2ef42758bba9ac7015c6b156058bca177c2c551c9832e1c948e484a30699580e281946eac0347ec0e055ff886e180c3a455fd8406442c0df55fb81ca008290fc321243d57e60c6854d2acd4ef60ff93bcabef02f488041a98e2206a2afac20303c606fc987c0b7017a3fea89bc183226e4c3c98855f3a56e11c4a455273a4e60f22af8c7190e894e4e0459392ab9347248dd88e2a8b71dac3ae8702a7df04bcae445b78b6e516a434c8692b19436e1ba90da803300649f75537803254daa9dc0192a75044600c81108e3b006438e46bd80321af20cac01903294ad600c92b4a3f700648fd546d803251b2096c019025951d600c94748277006409d545d803251728e8c01923a150fe00c943ea91f0064a4753e380324f8aa03c019280d4fce00c93f2867b006419e537d80324df26a5c0191a9522be00c88ae8a17006428551c38032470a8e2c0192389471e00c91c6a0cf006483351dd80324772669c01919a5191600c8644951b006454651278032449a84fc019213d072600c81c8819b00640664ffd80323ff27fdc0191ff53ffe00c8ffe80430064010458b8032162aaf7c72f0ad157b62238edeabd710042f555e98a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1ab2bc20926fa44ba891c5312245286e1aa836f143530565948c1506c6314ab2ac36d06f20d8460f5651aca231241b18c12aca71e3c3a2565186de0d54614564fa38e1dc2b26c36706e60dd4514527fa4fe0002b25d53106055926a9891ceac8f07ac0ee8d5f081a05dab22c6090b15590e2128608ac83025412d563f9822139ab1ec7230e3e5812b1dc03302f158e63c086deac6f02fc05c9406a6fb04e49be539380664e4ab0ac389087a125cb0a56359f760fd47045633a936032ab18d4750e0158be3698f14a5771c9495d44fd8f2a13f2b16c9a5019558ae4cc90ecac53109c80356279cd61b4c7375625a0de15f40a7562381060f8256fc6630d4215f4363442195be1082b10c05504650dfe357837eac3f148424f561daa6210f2b0dc3230d1e1c0aa6dc4ff29b54d6e10b821900264d6a630cc611249586619091ceac2f158411c43f19caa397c1f88dba9fb3527c7ec56158e3e162ab09d1ed0d82162a991c91312f64c8c4d85611890e312e2408c4aac1f07fc9de875318f133ae01a918e935726ac296853113612946528932319d55796105813ca9ff1614a7f55c988fe26727ebd19d1fad57162899306ab6f1d9c8764e3f9c7e1b44720555f9c9a4c1aaa2c55b2a8a1172a9bcf5709763d72a99c4b9096e3f0aa98c6c30d7e162aa86c25b0b120ad24d1d0871345541e301843c9347121c4d154ff8b121b1aa5bc57f1a81527e25d8fc0a9230abc08e54858dd61bf421e5483999e15fc83747278ce21c9aa37cded07d63db25f8cbf1061e311aa2ec1dd03d6355c0b953f7970a0b929f8c09101d13d167a293f11f261b547c253f18da61b5c7c453df840606fa1f6cf7707da3db297bd2f7025548b67e2922d1c113df67be93df1bed3df69ef83eb1ef920464088f4aa7bf0fa41fb8deea79702a4052890ca75305640b181f49e8b3d347a486d11e89002e369859100154e8620984dd08314e5e3128440a7034d443b193caa6ff022c06253638f1e50fc3a2535b8afa08e29a9c08b26c520464088f90a6a31a549a2c78d0e894c2611c91fb1ffa07d2981c47b12f14bc60f281dd03854a36978928d14394bc61b7836d146d4b960dd81b503e94b6628186c690a7214c1b7836d14a5214e62f83791441078624788530f3a211c0f087eaa597023430390dd2b9210e282cd05906da0dbc4ec52c788ce4afc42bc857091d4b0e1019012a55f579469552a18cc6162a946c37918914a060b5815b134948460b591f982b607d28e9c0430b524a028bac15d02da07d28aec9a5018d42061f49080a25747ec0fa450f821e0082268c0fd01ee07d2267c88110fa21ac43984cf09a21d4c28751238e1e5204440887d10d621cc268850f839e143a87cc4eb118648449e340cd819a1d0a85dc3890546269401050459ff64112855c93b126e0c4c4a3509fa13e4d12853c09703e9428e0ca8524894f0074253509fa6fe12045a545278ed2149a382c76f0ec21c1284dc0970126221a844c5f3111535d63578d749b0f0c846c3506380524b64001505d8cda0ac26c3c8dd28e616c42f64bd39b0e11ec6c3848917a5412e32a9380a06b180c21c50338bf6541a816c92709022afa813d2a112e9407e24593a89eff1c742934e9d8bf20e8c2c9865d20a2412a586cb0d161137ee1c48de3087936ae58989db160e562c52f409b832a10ac04d4d99865e1e543824d979b0607d26cac1930041361e5df847f17712d3e9ad8b5509e22d3a518c5450a6228c26c1c1931aff063c0104d798e0a1ad41584b0d89de2c326bbc48b274135d61118315205935ce8e381009adf08146b1d5f502e9357e0ee91d29abb0e2c0a381f48c830c9c35d85030f1a551c38285df0bca54ec26386412015355e09881390b0535460788dfa9a93082406d81f4803303e404c8019260d1af635e8489124e52ccaa746bd958e24bc23d94b315b10eb635e83ac9a8710b439094b708e934de19093b2919b0a744664d31a1ea1172688d3f702f50e9e2a383a69a1f160c13f4cf184de543a02ac05500a207d2408ce9d0b863de4687859f102248ac6fc48119a2233c44084d118fa61ecc40b83e5080e0fec7c88f7f04823442408c027007a167c80f881708760f9420383fb1f223dfc12080451a221ec43da879d0f8620442338f811fba0ef47288f8d01e2067c95781249a530b048194d21827a06c40fa4d1d8d7214043824d1b86163662686cea91d4a12bc7574d0981ce425a682c09503e921d6388836510e933f6103916099bb33745a98b490c262d5a66ed2c718de186464b4cd9886a10cc301852489fb1ae427e870882371b140a992df023600848e3819303e9335e5fc8a81030a0c4c54240838106358a2dbc0830b6d1a5e041869699a7020cae24cb7810656da157c083055d328e041953298ef020c9a84c11810654325ebc0832abd2f3e0419536979b020c8134bbd81064b0a5ddc083272d2e1604194fe868b020c1a24acd8106527a2ecc0830bb12a36041928c947f020ca4149a9810651724d2c0831599266604194848cc7020c3314901810645d2470c083292104f6041813c910f020c81a485d8106355a426c0831ab91eae0418d868eeb020c85d470b81061c2a336c0830cd91dc604190aa8edb020c6694767810645723afc08315191b8e04191f88d0f020c853427d810609f233cc08311c1) (ReplayFast.packedGroup 6 0xa141ca865901f203fc31c86370eca1dac143864b1a26413460380710fe638ec1848703029d1fce1f48fc480e341346038d1328421dcc3b2876b01d6543c038845d08822ff442b830928b501c670c8a1a803342d43f982d3050a0e5432c80ff0c6e1dcc3b2876b1b220a1c689904d005e301c00c945b20220b44733834b27f201c47818e488033006480e47f3a16a2edc3f982d3050a0e5432c80ff0c6e1d941438f4f1716344c826802f28b640441688dd897170b4c14283950cb218dc5db8f4f0fe636441438b8a9e9f03e43b9876b1a261c0470c9378976f42d41698285050e36441ca86590ed61d943b987f31f9a03fc31c8637209a00bc5db901105a2399c6ecc34b00e231a678082631c8d2ede3b9876b0eca3f345c5968526e92e2e123950f08ba110403c8849acee31a23f9c2d3072a1964603904c872b0b4c14382850eb61d643c78793072a03ec3f99483216a383c209880321722046168834b2ca23de2401c4131c1e42e47b088112c491fce169839501f61e4c3c787590eb60a1c142966f29061fcc85a90b90826200c168834b2ca23db2401d0b5082642e4401938d2ca23d040a38b8a9007300c7a747f3a16a1fca0f0c3a11bb2375c2fc843f03c11fce32582d3050a0a1c6c8875b0eb21d843c78793072a03ec31a94832cde03f43bb80eb08262edc85c906f006a0b442bf834b2ca23ddc3f989a509a239947b784390a3a139c62885051ee51fce184809d01d63fec8b7808f0fe60e44418880304ce3dbc21f8848976f104c85c82d1069659446f64635a16a59bca4180eb176e104c7c084d10c6a474c79f4635a0de163485c8c032c4a0a7416b96511d323ddc01386349f0300d40f18f811ff602dc1a793dd1e7d474e946818b2ca13e060a38c02976f2afc85a8413176d2afe85a8dec94f72afc53d8aaf23d62b2a1cad0b507293b6e11f91d29ccb10fc9634bb7aca241dc946439585a60a141438d910eb61d643b0878f0f263f343258bb71cca104c8d493c91db640441ca950f22020d3c9ee8f78872b11742208c71187e31cc1008395106e2214aea8c6a9db7104c76d8f6198063d6a76dc303060a227c408c29d05ae59444084e659f9a03fc680857d0afe46dc5fe950f029e38ee017904d1c764044168834b1ef201c6507965100e24ad271dcf4b1c85053e8db802f209a0c24b3a814f23a20a7416b801b256a30865078f7897fb03ac22e84412d063e8442bd04d17fa0b44733834b182a3e0442b8eda97fb3d8442b8ecc976f0b4c14282871b221d6c3ac87610f1e1e4c7e68e3b01a92e2e1848c03060a0c0c44f82d7225d03568d480d52a1e104c9e4967d171638ac8089101069e4f747234b8b8612300c1828303113e0a74b288e46913f086410b857d284918d6120889e81ab104c22e844118e22e2c61f8c73157a31a406a86352cee0dbc12382630492576c610822306a22ff414e90bf176e19f47324e3b85a60a141438d910ec21e3c3c9875b0eb23f3471d901c9e07098c1328f02a03b34042be91b72d063954680857f209a098c1328f411e060b44733d01d248538ee169864b050a0a1c6c887610f1e1e4c3ad87591f9a5974a87967f1ccd38ae71582611c755a168db968386122374b3a56819c62393ab3fc2852cfb543cb3dc26304ca3c02b3cc57d0b0e1a6ab2ec0eb088234042be91b72cba395c42b8e26acbb03ac132965d1edd59de5c58c3f18e647ae8f59085072959d603c8c02ace710e428d84629f9b42d400cc0191c1e03e4680802f0afa15fc8db8fcd00de286c8ba9671812e065421c4019803259be85a8d58803342d4680857d0afe46dc7e6801927f34de478582631ca94de61f48f1504c6397a7e6d04d08ba11047e682d129da4de460a4fcd91ba4fe270cd66f04b1383e70c8fcd07ee383a70cc3e907d63862b37c09522e958eeb1d93e2a477009c91d4dd79bb2119c6eb484988ce123c4249266acdb02fc8b74857808e119c42b566b84922a927afcecd1ebe40547b0516f81723fea80ac5fd010a119c80a804685a741c416947b58aaa45ba169c2d3216a403c009802300720a143da4a299ff60084085817685a70b4c32b8655050a40ac6c9900f210600e4a6185e10bb61b9c5e696150c0a095a50dcfa107ce3eea169c28505a642d48078013004600e43dad1b10f69283eb2a8a1b141e0d8c5144e679da6391a3dacd93279203ac848820902ea399c3da9667acce3c5cb34c25f1cc1599e1328ed384c238b23dad6671ef259a476980650f6a1f0c72388771e013b4e02280431da559a66e982631b71599ea37966707d63e841328e54accf375470482631b754dd67ad8e3d04c63bea9b2c6c526ca125c96f42d3850a40ac6c9900f248646a400a82590c0a521c9ba82d2accb181421e565d88ce4a3c424848e85a746a484185e30bba195c32a8287050a0824b2e81012c2a456c3b185892cb213fc9f091e306620b4c1a64db584ca09847188db5047e3882b31c4471edd38c613282611c6152361ed83dd24e315f49384df99db637e411f8f909e973d2c132825f1dfd3d2e7a582631df10fc61f8948d04c648b2b30c5532be2156ab2fcf5521a6300aa8bc219042e15fc00a8434a48310c4920843299af335c0c2831d2a2d2a865508abb06262bd2b2ec2570b0a181421e8257177616240a486c6acb7004c8d856598b62)) (q (ReplayFast.packedGroup 6 0x16cc2f68595050a013ca679225237203fc006828700ea4e4c198838b02354e4e0b2953523720c8475d8b1b1da94e465aa8b3715f62d2c3c28bd1210a0e429c6c44d1c8d035606a8d91001a0a1c1428079216a4134a7683210c31035607d8079216a340401780d4a6f31d9c2525373850e0a14006832d064e4de437f85030a0205c49b990b9212252329bcc32d26324cea9b9cd911efa186299dc20921722e2e8088b8aa6330cb482652ed831e470a30ccb3715f62c5c30c8b4aa5a342145e852c7a16a1062962c39511b949fe104800d09d213c427c8a6f14ce01e483e51f989ea29b28ddc7932a7a196252ec00d050a46ec52e51e5841242e410b93c923c947aea2d8658a377088495b8bd11b2229aa8b7cd5d012e470a8a6d405168a0c445904c2187123082887d2b72ab141ee5808bd116c940fe839918313c14076a348bcca00b05cc98793c89fd3525c10490eb02f24f2405c937c9f9b1e4c32c86370c721a3ca2d456588ee2ce21c9c5651f9a11ec59d8b6507262c627e6cb3716aa0e4c58b45619a5e15827cdd073283d3e0627b8b6989e22da27b0d01102e93d3e07d922508c53c0ea3487669d772d3427c8b6e9d7301b496986932299125e2c285890d8e125a749c67d0e1e477a733c20901f247148fc4e658b6e588a724cb57166e278c9018b509c7719648368d6c9c431e4c32a86e91bf5386699d8b489c1f125458a8b45168e2cf49c889e09bb3105c02b81749baf4d1c98c4cd78b223b6a60bcc1706c2288242bc8571bd9331e763823f1bcd31a65658545139930866c19174982b07140e3802d23f5149e0f3852694074fbc88049f9ac9a27e41b78a0297fb570c0e14a1386aa0db45094bf9853a0d225dbd49b2c751cf639e93a897174f240ba4ab3822e0ad254cc06f00ea471495a81c502ca059c0aa8fe90e1129ee03c85030831295614e9618949b29349764a51882616dc9cd4a3f89d241f49cc4a318cc61a6a39ed39323510fa62a2873c87cf0f9c7cd83e91f710f9e1f3957c943728fca44858a9093294462e46198446331a169ca9906262aca031ccaf2b4e313451d958b195900665fc8cd6801b003407d828500324adc85a906f0c32018c7048a551dd1018e0318619001a03ec142906f0032163485a92b70c9603ac7048ee910924012031c619001a0b4c07d90b9050a520c83790b7003215f450d80352492594c2c0857f056e42d43b992b7050e03ac1f2963527ca49a4507965509a234dc06081372b86061c7f582b51d5a00fca8f8e091dd2009ca4684d714621f4c3d9806314ab08fc8024a31a87a049230cc00d05a603ec85c8285290641bc85b8019143600d492496530afe42d43b992b7050e192c30c89c704c2283c06081372bea30542688feb1baa3aec11f9526943700d41a5910f05a20b5cb1b49c7a16a23f655f8f7710af08fc7684619a0de163485a80eb10ae41640609077182a186455d83551559215e42b8ded1eee21247684857a7ca09849f340718b1e01c2424c5a924fd04f6019813c9023275c4e383131395200e5188e93146d1dce3b087730cb11fce2968a5480af015c0a483e2829f379c1fb8f58801b1fcc00c82d3050e082400690b5029e4f2484191a92122040404180d70f6a40440ba881109fe4e6ca9088029023404485a801905a60a1c6b3939f100719642be878f0432086c16895f70692308206ac57d0afe03523f9c14f2352420c9e490b5001a0b4c00c828721220824080808301ae1ed4808880307c64e943f948038412053c9e480192352420c041810101ae1ed48088175212242d400682d3050e13fc1ef8d670fe715f432c878f043246a416891010692283c63447b5a25e595c4d943958eb64b42006c14f216a0b4c142950f2a3e00341ca939b0c6b004c00d903f04350e562be8585258a086a006c2852a1e547c0a79083001a00620a7c2d31a0215f400c90b5005e15fc03c80d5809e03e407f90d724ba41b4a8f81490ec21e3c0fa88af23f6025c3da400d841246a4080800d0b0a456a00cc2d3003203ec06a8e0f072a196414293730eca0a1c85a90b920de104c603859d10221daca2d880281ab0b4c1ca8659050a006485a80d5029e09847b6414fa16a4dcc78540d58c960b4c14282871b220e5432c86370c72006407d80d520de163485c8c07216a104c6ac87730eca1dac075814f0fe621242dc961b064218d2424c2611cca3dbc04791bb20f635b43f08ed1047e59ac3f647f385a60a1414383950cb2006407d80fd2172301c85a84131ab24dcc3b987f3280601548e98f008fe703ac1698285050e0e5432c801926e642d485c80fb1ab2104c3258d910c6e03540a78c071cca3c3483d80c114f64a340f0c23f1d71053e2d3906f0b1a42e485a84131ab24dcc0a78261157d053e075814f03c2375c47e414f980e41ec060928d1ba503569b990b501aa09847bb40d5a16a3c52038c5a9047e49fa00cc2d3072a19646c88287050a006406a8e0f216a104c03890b51cc242d478b825f1ef1035600c82d3072a196431c86371b220a1c142864b216a59bc20987650ed6053c2dc889f2c36301c06a414f80e203acb3d96810b1e053c80887f31c5a09846dc8edb004e387a3f9ce2104c238920a7d3c90ed60c147158c0328b642a48974071848e543c90b845d0882301c4244019a16a00647d0801905a6) (q (ReplayFast.packedGroup 6 0xa14006850b0fc22ca618b831d0309142e07f820901aa003414393d7026e40848a6850b16512d2e2689160965312542958f81173a1864594450b801a0a1c07f93d7041204dc810914d0a15271e07f80d5001a271c6b184f9169614ea6b1c9f106e22e025a5c4e909dd2c2e1ab9294938f13a406a800d054e472c277c079258d0a9e10493d7026e358a07fc0ff0caa425407f865501aa003414382a7068a13bc96f8209065a47e418884951bae4634280814920fa51a407c88ae89df179c29d879309de13d45bb86b91bf62cb2153c0ff0bce19543c980d5001a0a1c142910f02361f8418b82a716261aec1ac8dfb1609046e9eb8b0a81ff046c07f83091c3103fe00680d501fe046c58689c71d362d2c1b489e909ea278a5a5d1e516112c361969380938f046c2818eb881ff046c3c98a99161603fc4e383271c31271e0068e9b054f0c5c1888b0281ff00343c98a991616046ca338209050a13a49af82a701fe0c2418b907d161903fe4e384f520d6421407f49c795f62c5c5a5906b04464b42153c79315322c2c6b78e1882371e4c06a800d050e0a144e382a70a7647ac1a2811b0a02375c18891f925bf2c4c4edc37113b547e68fc89f316460d5c8a89277853a2cd28fcc37106b2277ca8489dc9baf08046eb411b82360c2418887090d7649da08dc2010f161f8424a906b065a20dc38488850d72046a8f5c00d01aa1e4c27484ef16ee1ae4384832d23d50a9e1048a99221e2c2c3f08309062e0c445898b0306b24544a288147160a0a9c09a964e96170cb409b95f527651f865858b71162612549a391a30a561f846604b0b86d65654585510f89d2443c8e5d1eb23952a6610480fb01f22a628f5d1e506d613d45b851e589ea2c2a8e5cb5706d62c22887d3d7026e530a6b7c079041235bc0ab93ef026a03643b98d21020142560969653212351a42554f9b8e36594a7c4c7490e961c6c33b91d716653d3e24a852b26723d3c30c4f81890615045ab4ed98e3210f274dcd53092938663c983950e06383e3468693224e19626a9c52b1a371e3c7074b2181aa0a1c142800d02364264580932f1aa52c065808d1b01fd142e006850a96032c04590822320f5383ea2087489baf1e2c8358495106e221408d450b892a14ac28580c11bad371e6c88b3a9aa72cb45998d1ba65657544f94b7793d60dc45bb4cd98f0a1dfc5c04cd3840a03040804619a39603048d4453b96ae0dc44f1434586d60da44f9411b8a5646348e48b2d22364c944f940ff95fa2d8458d8bd081bb4cac53640d581aa003407f8a75023649fc1a280dd14cd0d1608d80d5001a03fc53a927f050e29943c293ed17d614ac41b888514da4cac29d89c314d2030428540ff81aa00341a285e714ce47e406ec0ff001a0a1c06a8a6517d61e2c41b848308f622145348a6b01ba34f48b589c31a9e29c21a2c79301aa003430c834514cd186608d95e8868b003406a847b0c31046e006828701aa2994184811b0b86195432b8cd314ea1e147c08833105e23044048a5d0412336453384f90dbe4d843538a61068a0e2c0a38d5308f629aa66cc309001a0a1c06a8a6519a629d47c0883311821e1408d86570caa170c14285e30bba336436f95c10d4e1ab4530961514de0c8427f92de99a7046c006828701aa179c37a86ff0dd2299c8fc93ed1f1251a47c3872f19a629da08dc0d5001a03fc08d8a6727ca03fc00680d508f6120c5358a692a3e114c848411b81aa0c24006828714ca046c53a8f811066230443580ff19b24fb485a841308320efc27f8a6f14da34cc25793c699b329d427b8a6c82370cb4193800d01aa0a1c5328a5f14c2346c419886b01fe271c5338f7d077e47e408d86b10a0229ba4e3d0b514f518668368a6a823737cc1fb8f8481ff364c00680d502360a1c53280ff14ea1e1430c83190626297c53093d7028e270c0fc8ff7105e202452e8395060903fe08d80f901f603fc006828701aa29943c98a99138646ec274914314d9046e07d80ff001a0a1c06a8a6502e2059403c806f00ea4ad453389c328222fac41b8885263229d427c94331d36067c72540d581aa371c4e382091b8e046c06a800d050e33648a694510072085c16b8df7872a473a6e3cd9300f2046c06a800d050e0a1466c914d028e518c88790b529d9336606a8619a16a3cfa08dc0d5023618644e3c2092056403ca6081391abd18666c9811b823603547e691e48237035408d4393872637dc11d8ed88727090411e8dc682371e4c68991ea81ab271c06a8321205503564e385c30412046c06a937306120a1c142800d20e242549e4817d02ea13a430c83931f35271e08d80d526e60c241438285001a271c11092b71b223df49c849c781aa271a08dce191b22046c2ee85e301aa4dcc184800d050e42d483890952056403c208908323520b7c00a95f709d213fc1908cd90eea50fc38e936499b31d8c36396530cd6383c295918d08c633647bf539389663dc29b2d18d1c1d3e063c283909c33046c06a840120e240ac8418e1896eb4d945b4cb691f0213ac5ba4b6996d22dba70cc209279246a408081750106035c6d5c1390262008208dc0d5023653d247ecdab0309046e14280d5258e4adc1fd88fc81ab4dcc06a811b1b2201e4a43922501f203ec07f800d02b651a445781f52a9a110422e8e18823705c406a937300f2) (ReplayFast.packedGroup 6 0x46c4e1835706d2298c52f871b053a4c845909513064244940cb858514ea49fc9978a5d236e29c4b29874914de202c81086770a56218c08f959b14d9046e1c586dd09e6297c0c5938281bb02c400680d5050e299407f8a7714c2046c4e1835706d2298c52f871b26a229d4189878b20d620dc44280dc823702c400680d5050e299407f8a7728ce29ac08d8a5f06a6298c871847714d1046e09b93d7054e57e4afa90f709d229c418484950a5614bc30c8a6881ff08241b5837106b2297c4e18a63026e0e240c595f5169502c606a800d050e0a1407f811b168a02c458382db0f1e132c175838b09de142c4f0835d103e2c9438d87ab1aaa594a285c38b001a0a1ca3384f3167607948e28cd30ac913be265800d050a0a1c06a80ff0a16046c5a280b105b62c1c18d84ef13c21f8459b85d3119e2cf23f0c1fb0f060a1c00684ff1aa62cfc59e94330d5a4692277c00d050e519c59d84771672153c68d42eb801a0a1414380d501fe142c08d8b450f0602c416d8b0706362be458a822305d6202c4408bd11676519c4f0835d1a9e2c94b058b4085d71abc40e88c105d60afc36d44cb801a0a1414380d501fe142c08d8b450f0602c416d878f160e0c6ca3487e109de170c32a886d13c207ec1ae8b250e361c2c3a486a70a56132a436c4f3238a43240d891a889df0034142828701fe142c08d80b10fc2051c5a28b070636082406a84ef166e174c7b1886d13c23d8407d81651d69233e3c1867f26e24caa436d46909e6399c0c6818b21922cbc0d98fd08fc32d14583831b15f22c541988223292e08cc76442db960e08245a391a306ee0e244f0818b05b613ce10481471aba213426880f914050b6e5a28b07168e19f418d8af9162a0cc4b1082230d3e3b3a058c28701fe003408d8b450a160a1416d8b470f1e301c279886d01620e2c0a383210dba278440f85050d8a40ec96d87e10ee9207e2e184ff287e2cfc59e96530d5a233a058c4f30b86003407f828705b62d1c08d8b450f06142c1428af9162a02c411188c5117e2214404881f17a22784a338b3a90db170c5a28783054e278440f8881118202c40a38321292e43ac8d8807911ba4ac46c3481f8f06446c59e47e1853e4adc38c963e8dbb051c9eb8d3689e7003407f828705b657845a342db850e003407f811b168a1e0c28580d5050a13cc15382db13c2170c0fd904306ca220459288c10162051c19094f7237243aa279caf909e61b743f08147064234dc4f0850506ca4cbc59247e1968a2cdc2e987830162231423d8483110a2cec59c95c71a7a278236ec0f900de01d49eb8c21249e2782279cb450f06082403c84ff167e2cf433d84f30716051c19094511a6e04e409889e1238e0d946d081f5164a065c5a044f3968a1ab48a68b150db6088c97d42db850e003407f811b168a1e0c2858285054e27840fd9043110223042778b370ba60b6c59f80b106425392058cb45229a02c458a42db968a174c279867b1679046e08d82db061b195484a42db801a03fc14382db11f9046e006828701fe142c08d8b070f26035414291a3167a0c3432a8de31bf6238435c86dd167d0c36143800d01fe0354285811b160e2d1c1bb89e1167a468c0c583890f2608241428a99061a140459f86dd064e51cca288d5d00aa035c8ee46dd960e2be458a960b23822d0440f886d2b190c3606a800d01fe0a1c285811b160e2d1c1bb89e10f262a648d1818b07120a1457c820920162c54b108223061a4cec76442db8a060b6a08dc00d050e046c5a38b0d180e425208dc00d050e1b7459b80d502362784196879306ca2c941c48a7b0caa176c6f18dfb179a1ae4a4b87e094f7003414386dd11fb2cdc3c9847b20da2cea3f0c3e108f6371a36ec32d0bce01e453d85030e0e530c7f490028a170a1c00680ff0a162d1427b8b3c8a1713a4143800d01fe0b6c59b84f516790b6e2f384ee81ff0354006828701fe1b742e186570fc20b6c594850b11fa50fc58094671e9d23f659494370e9120be33192088a170b6c3f080ff01aa0a1c006850b068a23f216dc7e10dba195c2e180ff041203540068287050a0b6ca43882f16ea519c09b93d7204245347a74b759602453418e8b3316430a749bb4b01840212542958f88905f1f8436e85c301fe03540068cd90a16358c29d8201063a0e5c8eb849508f6120c41b873316ce2d7c44289f322fa353c5bd42db8fc21b7432b80ff04120034143828500f220bca1f87492ca614ac3488b010802364459081470642408416d82ff044212548a7831d10fa202483d4b21a29a1252580d4691a221dd40a381492cb120be3f080ff0a162c023f0c6dd01fe00343f089c709d2195c104800d050e0a1403c85e30bba20bc9f08b68905f2dd419847e181fe00344e384e90dba03fc104800d00f21f84a1f96531a2205245b447e180f2003406a84e9054e03fc104828519b2358c100831d09e20e5c5bb8837105e4f8484c888510121f8236ec0ff1ade2ca45908e9b0db935beaf086dc964303fc274800d09de271e75d84f509ee2d5236ec0ff01aa0a1c0068cd9138e142c1a28d63040223f418e8397092a20cc4608b010a76174c9b086dd0dbe1ccc35389f3164658641ab92769603003466c80d51ac60c741008397105e202441b8885092a0a1c1428dd7164242643f0c3211601142e07f80d5050e)))) (q (q (ReplayFast.packedGroup 6 0x51c0bc8679011e032420c8417072a51047c483af239e19cc3b3425384a609fa77ed2c71ddb517c0bc474d8c8e1d3407394589cd718cc5bd4b6596ca251a714c47301ca46c270bc7ab0b1537a696d83db1b0a16ec1824903815202944814ddb9cb609947b94db79b9609546db8efd048238a46ed4dcb9b9637a270ac75d1a1d372e70a8e171b9536ce3238db2957b2af4717c487124d38a673582631e35380e70183f71f71385611e823b1c29385e120823b1dd9376e7e982411c2d36f66de8ddb1e3a097c7c34ddb84ca098c7824dbd9c5e39b41308e4a9b6f385c6de82631bb536ce073827e94e336dc12bcdb3048208ec714425584de3e5414488cd04ae29c412a51e584fe0a228e5c08f2069331e6638f58a38b52c422e4f9584de3e528e0c43d0b6e1b1a7a5c55b19a9390e144829301b609fa711ce4d051936de7208db7047e388a715cf4b1c56390a345c11305691a1604680ca8ad71a2c2b586849ffb106c7fe4b2f965e454a671cce3024d2d962408b64a34b0a0c95b4e3f9c7e39128c9c2732739137e26f91aa89c300344a944dfa05e3fe426f84e10b7a18828bed17107f242d47ac5171a16a379a89dc0a11a71445630a8fd6a19b1e5486650fb81b64562866c79305250ace08982b295ab2b5487d507b9a9611b26bfc48d1261314e1a5834d04a235fa463c86d144a231c2e78c1c8fe714fc29e87f2983b41ec60e836518cd0a2e8668c4906ee2872144c28b051112de35d8c52895b12b425b9582895b12b4754510fa1ba11c2629c64518a5438e231845d0a3240d284acc470b9e311269bd0951a6e4a4462f50cd86d60da451b500ba0160f82859c49518852e865d0945317853526ab28d48918f21b451285cf277d1fde46387f7048942667c386511f09425692b8d3692f3121c23b897899ab52647e0844d1cb9269e66a847f091a269a843c8492a92173cad347018e022664b024f4f8b0a43f4ae64c539e9e131a5e5d5210cb12eae14491b3052527f66298bab13fa0dc45e5428b801a0a2a629d08718a60ddc50f508786d256c2842c85316e22cf41b889e8a0f74efc513504383460674754500ba16616da801d2c908e13ffe5f993a49c7738ec22e4ffd830614327f4c481167530360f18c0c9f9711c48a94f89a85e4ada66ac9bf090233525b1c47716c529167ff84e30806139a089c11314893e0622c84732a9934363b787610e1113e654a9553159112c627c8d0d097612c26fdc57d0b0e550a62ecc5d1bf50f0653383c114ea4d647e54f6394ce2d542e78b529ec3387c75684471d453d3e11685c099a73aec2184cb99972334a301cebb086d17fe2ff86030aba53a276cc78d0e05312e6258eaa9d9f1e4476c4ebb8bfe541a75cca4f091a244a568d42909122b4224ec49d2a493ad624a8bac9943144c2504997a10e265c2408ca09d37121c242892e9ccf509c9e74957a616123423f89569aa711fc57948e191c2585a5dac37906da2ed25e3cd53128525565e3848d12a9286e8c98a1a9adf35bca874e19abda389a62ec5d318ba318a6fdcc5d156d14ee29d8b369baf0e2cb0e4b079c9a2c1a6e3d4d5259136b687688ca9b2316142bf85891a61361e2c2857f0bd51b0e36186c52a6210941f14d6f9c9a18926b4c7630eb21c026b1d5af16b9354e2468b6c9a9f4b24a6a926a9a9355142314d4388ba57142314ccb8b0e332a69ec993091a32aa69bca1514a60d64510497b892a25ea693cd6914ae174c4ea4a499492120448c4d1ba5ea4cb424692f49a23352c2394cd995a212344944cd3957a31c42e78c6e98bb17442e68ab898973f1c25d8fbe96c3250c2408b60981b076c0df4bf78f2637ea320c38b0c812fc6259923a8a8f151c9a54bd1828e43321afc2bf2c1906a61af81a891a714d44694bcd83ba56a2566c089159926a610189a894df29bca4542ebac9a0baa152c71f054900de01b92f296f707ec821463f8c7e350a5bbc6691a4d0e361c68d4896eb051c69b4b598f064caa34ec2d50d39158611085608fcf07dc3f34b4b801a0a225a0c1f72401089e1078226967f063c8b84b39840651823f6c23f0fd92cbe23892b6964b312c4bb4b21927e12045ac4b15a3f62f52586d1d901d12c1e21d93969607326c240899296032c04a99952e96033edc7de84bb1d4d2be66068bf7062a317234bc0910d2d2b96b39845c9547110454b49d395ca36b44e94a9b863a2f9254ccffd06052a468ee93de94f74a7c30e44b189623ed2538c585003608da537c40329cd29965f8830b2745112e7ab844b1c7929765718a9b1569291608b81f4854b0a941a549db8f261c0a4ecca27062a281247ec13102ed21b647e886c93972a8c5488313155523f6a1c837106ae2ab2436c9d9282a272a40fc2a30691202e3a595f10aa51f862c486052cb210f23b3d1272c8913e67e1913b1a1908a688a82288787314427a84f907851cee4fd8ba906e22f0a36ec767182108a6114853d0a7e291230cd4950292140490a817a8acb1ae4aa3450ba24e10f2279d613087913be096855c89972c4c4ed8b06868b468c95242eb868a4da45a342db86ca1cea153d515041201546a48236850f00cc09b80ca850b00e416b8216823708d4938823281ff015411b40dd8bc6162a06ac5150aa102c61118b02801b0034142828701aa02c453280dd041203fc0a38a770f1e) (ReplayFast.packedGroup 6 0x29449cd878f0b0e32f42aa42bb8f061b6215cc2b9058e0aec74242b99d3e0ae47964bfb81224ea2551c45d1545016e7fd805a975354c446e4a958b6635521bfcaaf15922a5456589cd06fe2b025cdcfff276518864368d370c420c7418a8bfa951f04dcafe473b89161cea532cffb21ed1f8629f849483bf29940ef4523812234120efc5230309018e0ef80631fe51afea2e827e8a472e6c1898ba8816b005c05a41df8caa018c32b800d03be07748388599201e17b400a85b30f5611cc871898280c71f847ca902b1dda10043f081dd0bc62374a9886550ece0a240a5827f0c0e080c0ec86bf224a13a4a3484ff0bba195c8388b071a62148c16c8f1b0e9632b46268acf063a018a3f0d45f205651a432a86570bc6177477684ff0ece0a246af827f0fc22a3c2c54fff818602ec7fd4fd382b23f4a7f9d45f27b13f4e4d288fa9f2b517ca284f89a0e2118a7becf7d21a92fc6369859117e13e1e72d8dbb07f2397a29dd28d0a753df69e593328ff31fe48234f678f263d460068baa9c1f43b499e4c7f8f26383a499cc7f0902263a491c933124a0d644914f1da9aa154270dcf5b04ca38f24f3c9050902279a481c903139e02844944dd19c3608f46e84f1b89460a142584f0593c60d94593490b8de607b20a8c15112153bf60ff94809d9b403ca2f801727ed2546492954b1265242e07293ac8e774ebc4a8890a85170a2c39d4e95aa6e3a52762d2452cca350275ecf592b46379a741c2611df535de6bb902c9bd7331c6f592f91bf700346ed89289bd700346ed8495124936fe6df824104763af26f4c9d106f22b726edce3d01e2379a547c66d0cc60b92542ca8515760d9c5474d859c8e3c041318f78999b41dc9719444976f391c7bc844f1ee92c3632c863708ba2c3404b8ae4961b104c3b9800d176e020c9d08b0d03e932fe15f82c91d0530f62ad852495bf2b7c7ad4c1d81060082542c37506de2a125f9cceb006a343a5dbc6590826020ca904ab5892a2ad24e4c37906c62722594c361187928661bc836314312c966f58ecd047e3d9a56fcf5708863d42558d6590ee92a6e4cc849e94d7198ca6549b5936a3fca4bcc9791649298e54d9026947f2ca45578a8706322b2250dd44b29b9238624088e109ee13ac66649b589ee13ac4da48e1998a12042788cbe8a47154cb1585228cf350c47ad4621a77e3072309d14d156115862e88b7c815329cc53b861314d102962b080a9014a244a2b0ca3b0142264a20bc9270142273220ac56101fd0f06a458de8875305242798a1b0ed653241d441ed83da31a40bc41ed9dda07b4a958178854f2b7c21e41ed8c42318433c83c103da0a4c5f990eb1c86051c7fc847283db0f0433c86211dda0a9c861820b20fe0e7c87787590eba0d3c20a8a3f03da29d44e18a6714ee298c9ac83651f0907b615381ed18c2430c470963b20de023c2be8dfa882b19e4105839f0eba41fc1e08621054e2edc8cf8415123e12345394415884236f21e0c6790c423bb415384150526525c8758209028e05245358417147e0f0447090b52cbe41ba535d15314c33ffc72144158c423bb41538179023e430c105906520fe0e7c877817b0eee1d641a78a61082a28fc6c288e1216a42a483790d31eaa2b24563911515951056776841502f1298653a8a7314d6270c5308a7714c618b40fd86af0a8a479c89e46798c42318433c8f051bb607b463081792186082c83f839f02f61d740a28efd136600e410d937d0afa02646fdd62308e9376e33c86211dda0a9c7628ddb052643ac10481491b0a28fc1e090b51bf5376e33c86211dda0a9c0bc820b20fe05ec51f8d85078242d485480390436434c7aa8ac91bb63f5a762c6790c4231847628f05a0b60a4a762ceed02f2082c0bd8415a16a00e410d84150afa015a33ccc6102f219e404682092c7538363cb906c91c34fa46de462191c23bb4a538efd001a0a9c310891f0916299a310c621054e42d49f48dfa91c3238477691ba91c305e463488e09bf7376c7dd48e18ece003477682a702f22eac3c78efd213e416485a90a91e423d1456447678f2e4392310c1790c4218ec3398203176d19ce31d800d293623ea310c17918c2003433c8eed03da19cc383953d219e1d9c310958923c91d9e97086b70f26433ca9e8033001a48fc47d88e1011e09fc3b382892ab65792339c1790ce631a609b89b28ce700340bc88fb011e48fc63086791dda0a9c8618395288237ec1448bab0c7a1e3c13f834f10da19ccaf98bb31efa4e645578c69222119ce0bc8c61001a19e477681ed082e16fc3398ff89bf70034105907f0f2e2f2c20b8a3f1c1a40b26fbc3fd08b907b60ef81ed02f5372e11582888ecf1d8c35a87668cf300cc04692451ff619e2630c1dd223d2486490893090bb444463042a7854e05e4776952a8c4305e48618fed040604dc0bd885d1bf618826dbc5b32c450a9e776946902f2430c7828dcb13660b5c01c821b0afa0a9c1498df702f200e410d8f051dfa36dc8a689c71ea936de0bc89b3026e430ca348f051b9600e410d857d054e08e491f828904de3bb477e8db71e3638aa594cb29188e0c6c5d44dcb9dda3bf40bc90c31b9626cc16b8137224a271c78d8ec522fa4a3487893dc9e37300c27a8af89e0b05e4105906502f63c14310857d116d3c1683f8eed1dfa0f0c6e546739fda)) (q (ReplayFast.packedGroup 6 0x4e347bc4c2d86c20de46164ed3a11a0a22727ced31cc1292e5258e4ea3cf3c5c03f8e60a1a73ddc7e38f391e2a0d7c7e2505d9c1237fc2238dba8cb7196c4a44bb5819206ec8ae49f9976a27e2607c3cd20f5282e6078a0b19bd3b3e0108ecf01893afe869905c9cf339e41608ebe9cef0afc1648e76978b03240198bc4a39b449c14651b18142292a82ac32b052536e61948292949736e411f8e249443061c0e14939927224ec4a4955d128d282e82a906a9077282c5108a4b20aa20ea708d3fd1c222a8a1e8c013003a0f428d1c3a11f2d467e4d3867b1a29150e2a28543133540be2ee902e8e6f1de439b42318462419a3e7c1fd0f9e03d24cec477090e2672619cc331f7d355e0ee81eb1aae05da1abc48706ad45f60498d10a2df104c95b80629d9f47ec08e4e67a84e399a666c62519990d7e130835e86cf0d9c8d1460181ca488224ec3871d9d094e06f8252829b053424e427b8c0209ea39ec1670e791f9e1d09272870b0e143f34bfd840a2ff28a6c20922dd34860198d20a27b023caff511f8582578a467c4f7119d44561c395e49faf0c247eb47f38fe64b9a315d51502e518a6314862b0fd5345668a848d2b91400e3238e8587a2416a150c2a12a620c14322945487a30f448754c1fa67a2a8c11e914694934ca48e64a1586aa2852488ca49091a24445244671a3f607121b3c36706b60dd460f410f821e306433882ac9ac7363c1494a1394264f52051c0a3128529a60518a6886870d0c21e4d61a00636ca627cd63090e12144a2497d989e25f26a8c0e7051d09ee13d915898bf01dc60ec07300411dbe3ad876e930307fc9a746e1983a381215cc2b90dc1259618e831512c925ae08982ac86af26044b5897306ae2472321d08d22a609fa1e7c3cf0c8611b25d8cd511ca52ebe803846f0c860f8239dd0d518be2efa145c73b0515268e23892b713452e666b08e8490d32e7c5d88b9910d22eba1f6c3ed1ee544160f284732ce143be9718436a1d73a7c23950d58912122c4af50d387120ab2861c1951021416e0108e9f2c51288e64285cf190d17662ec81be940b28143588a22a0b358f41a6504789e22f7a09dc13b1c05016e02d802099c7338c0344c2f891a120461749ff920e12344ff502f879e104a7f0caf50a8a275a742ce85090a3f8236dc7830db53fd6adf8f6c9f973f2c2094ff38da21a0a7f1cc891ef53eb665684f1194d399e733848527d5268e237846d01ca500a4cbc9a3132d380e0f281dd037d0fce1f98e029f2b32641bb8a349e5b382c1fb8fc69e37249c2468ac69ddb122c244892e9d9b12145124e9b88d2104a66cce9b19b133de3c1877d0f0e33da74fc0e12bf53a166b08fe318dd244623f89109ce757641984c5f891a254a1f9c3f507e6381a4c8c1b9036607d2338c67120ed12a6254899098673ec42578fc6983b38042578e0a86a7515c62f8353186512a62548c1d09523ef26fdd51d205e0cc2279c14909c61d6c279466fa5c64ed433749919f6e26447e1466f86960d2433793149bd72b842428ace89e71d8c3b584f29a5f3fd4158814302e91dbe3b1876b0ede13ca65ece4d1ff236ca60ec4af1f5925564aa8b67890a54e259dc22b028e26a487b4b2b96ce2cec1ac8b2a8443088469781bb036a01545c24bf3a3ba43da5e2c1b722b92e160dd81b518ed2b7e1b0837918512a8e7e391391d55018e03194d115463d9a1a1c6050686564c5c240f3802e007c079821a9547018c0f686f30dce1e4ca39865528d22fdc766902a90231c7429442c78caa2fda0efd349178a0612031c063058e077cab68cbc8ee7160c14441df858e31a416381df07ca080c9ec41df858e018c5f98adf0ee604dc1ca88dd0ece077a3b9cadf17e6204403182c7040604bc09a8c1d001a1dcc20c815922ba1d9c5514adf858e2fcc09b869f026a04bc408820300c6003456f8c1d19123d7256fcdeb0896528456f4deb8d3e1f8c7ae4c1d8ee6104c23181b1017630725f9c2c7102244125cdce1f15f34f4473149d9887e3dba408c76710222764551c2c70406018c006839517560a2446e875d1546006409b86bf22c243724eccaf91022018c66389d895f320440f6876700c610ec2748dea90231d9c40882c7037a43dc0a18063001a2eac144875d17e520461638b9b21711b5e36b881094bb2be452e4ddb9a8a52d2698c50503d92ea65d48c029427284c9e98a1e961b42a454bd10b29ad28363c791b2858f0b1c3b382890f1e018c8d949d9a86a37ea494c2690fd9217624589288daf276418e831114190b4e1698ada8dab1b5436b8e72858f1d9c42e8d31058e018c2ad839519aa237454b485d858e118c6ed8d3100c60e5446e885d0ece0034245892090bb018c1ca88dd058e376c6988b0d1806018c1638ddb161a11741ca88dd0a5634c4006841909d21554211861320b22172586c00d04161e5c141906d161a40b26edc063072a23741638d311b9e29c43b3861304ca0e4a698c7671a6207b427482c7001a376c4a84d3180c6331a20bc41714cd3416a3493a8997b1e3c7a842c7801a032416384590db3023ca5542c7858e018c3b98033001a4dfc47d81ed01124ea2163c2c700c60e5446e8767001a2eac00c82890eba4e1435f42c780c61d9c9268d5f221605e400680b5019248fc0a78455288252d41638f3f27ba4e141a742c789fe) (q (ReplayFast.packedGroup 6 0x53c27482090476100485c828904d2099c12381a484cf56dc2c0906e848f02fc104902102fe0c241df9245048e027400680eb043e41bc2bf85811a820d1c0c791c11d0a1ddc3cc874b0a56099c6688d1f107650241b68c5484cf40fc1338805100e21ac41a83912306281211dc17d00ae02348c980f7248a2ef41bf8504829f05f402b924501ee082429381590eda04f40a782551e45053e104817d01ee015c9228527027a4ea4085873d0eda00cc1f2808d0c4208ec26b81512596053c1408d8f246a205c0cb93b0829f08240be8057248a03dc293810b011a00cc310816904764b6c1f28501249a1db40a8800d102e053c9f283e518fa3104516831306da2c6423e8b1e847705f407b820900ae4914293813d27521cf40b48d0b29a202348c9828701ee0f941ed8033013a41c426693e520de52349c08581015e466c879942d047630cc1fb86e0850f491437286ef050e32da266c08d208e333a1edcd8d099a401c2be83da8a4f05f402b808d0a4e192601a94068a4f0f9440b817d00ae02348c9924501ee00340d78bbd1ab252b41bf8035217230e483782d129064f94194857f0b0235041a3931518a614140a8852727fa0fdc551452787ca4e2c516836d28110e4e14390c4870f02348c98281073656ec862423b90a608ea1bfd2450dd61bf4a428287868e3b1211dcb71167a2dac90189e8834b00d4b16405782fa41c402b40b990be1f5a005cf471e4e3b5c7c7800b1f15015e0be80f7013a13a4104800d034a140c1bf803501720e1c14090b9187241bc85a8d8f0afa104c95b805702b24ea414289a50f6a05fc1cf9587224a4e9c3bb82870726149c6638dcf0c921cc46e8824104763b9a324cb23062a2e02293ccc71b7e09846e74393a82e37a44e48d5280e301c46f34287801a0e4c4e9955113a211fc4ea4057841205cca03805729361d741cf40b982fa00d41bf81a509fe140c1f28209001a192485490b5082642e409882d7050e02e43108e43180e44943b2834b0d7a283c46386131eb10a1e0ac962d050e1d841c48769011e1d142ad8527149a35947668a128d7b48c47bb464984120034a2881732c6e05146968a610825188602c802087bf2974aa886d686ff069427f850307ca05f407b84e904120c240b49469217230e483782d1216a0c84194858108263fe41bf82892b6e09fc134876506960f7c5518d371eed0f7e00680eb0c92421a1bfc3311ff2301a11ad2e307bd07e655b914313a906960be820906fe51a411a94d1051206940a3945122a251cc11581f8834b08d4a68828902fa140407b8c651c9a51a41bf809d04120034310811f02b234849d4938102fe205c6ac853b034918860068cbd2c6e399a11ac37f04124f64282823508f70a1481d4235a8d205f407b837f04124f640ac89a51a42141400686210502363c9be8c3920de205c142857d2b0e08d40a886bd15be4f9c0a78f2d18fa3c1419a847b1b9e0c543988bee88f7505c4e4847a8d7b00349f2925707270e4c79f4621a8d205f407b837f04124f649d4817f02b2269439e8d210262047c04e800d051232f461c8817050a1af40d2853b1ab2053c7968ff90c4209fc3b2834a83f32694019850e834b310451681f9034a1f7c4188bea8d7b1d2c89693fe86ff05f41bf832d21710dfe0b4817d09d2141485c82d1102e0c84194927124d60a2465e8817001a3de41bf8ff904ee3ddc35e8c5d0ca228b48a18c8486ff0a2465e800d180e0dfc6208a2d18fa34949338f76a4e30a240be8c39217203dc6ac93e51ff2135c13f8c070eca0d2c4368e111a6d49ae29d912d27b91af600680eb0d79499e2e793cc9d7f3afc1584c6398b211fc6314c5598aa11fc62d5257aa9e2b1a0bec2090202036406b817d27921ed2926c00d0bdd326e6358c9b08fa32aa91dc2651b9d365679d8fc91f8a3ba40058f5a9777056408593a91b2a2eea918ced11ef63c940058f3ea28f1bcc2f7451f8a3e10da7c8d2db28e61412603c00d1b1e301c7214f638afa575a290c7190a4105f6104817d06524252668caa30c934ff47088cd1228d0d0604a8113068254320bed21902f90f7e95c855482fb48841cd8281065e0c242748209001a04040be80d921820864815857d0c924e6c1ef8bd31ab2082408080d702fa00340758f63145a31f435e8d2521c60dcc3a28f770b9e3e42910c2092129409604a834125ae0aca7c9c2c11f25163e2c78fc70b263f122c7c58f0b223f22265c4cb1d590a9681282a489970b247e442eb85d6132a900c3f3246235f28fcd3dd21e214ea823cff124013b1e823818480e33d647ad8ec70ca201c2782cddf07ee3ce2265c9f909952ace6898d0105ca16045594adf9e0a2b7c51b836314213c167828b569d7f4dec75f4fdb975e026465e4f63801a3f6a2b0d1f91ec64d642b04df59f1637d411f8ed69ba716248e04c65a35609fc6d98c6483c307846e94fdb82fa399a7c8cc95275628ca227ce5f1f8a113c7df4eb79f223adc1648fdaa42b120ca1442a5854a162a900c58507b54256900810098bb317484a520181b60a228fcca7526b2299a3dbc7b700c929867fc8a6099a333440004b63887e499a56ed42b090a2d8a23dcacb08f62b720c9c19325d904760f5811d1d3d2ca6a1f944094b73dec79282c11d31286650c8b2914b52ab61aa836f155947ae24a8976a11b) (ReplayFast.packedGroup 6 0x3ab479d8f17074617f419a911e868f153c3a5433d8c0a0962183c9e3091227ba09ec08d1fe10306060813c85e71d4c9b54267a9d64b3a104c2f3204a07d20fcc2b3060d06be5848b57162e0b2c593419389b256da0a8d307069103de9278b4681b3067473040bd97923ba205bc3a1008a1e7a04ac5790ada188a03ac4a707c501be3798074801751a4005907100dd002e0378d93001501e68ee8176801700340378079001608249e481012352213406b8095035e2fca03cc00b00f24f248d4884d001601e48d48a02812b002c06b80d923ba46f203acccb241101be04a80fb012a01d4037800b041202dc0aa812f0326305205bc09500ea01bc00582092569025600581f9026e0254006815103f2002c09b8b750652488405e80c1016e082407b96070512057c268818d1ff2358473340f783f20ca400581372442054406091d5001a3564afa80f717ae4b9416f91d506520cb43a58cdd1ef23f14b28856083f342e400582090202035c8d480d91521072e5ed8f1c8327471c4c84151801608240a88137026a04bc0c9930f0395054604a800b0412054409b8157026a04bc0c981cba38e34820c9c2091ae505460a880f7001602dc06080bd29b60c24104800d1a5a42e461c906f261e581c2098b75065215fc2c092e509a22f5c27483bf1ff20a24adb84b10e9606347f5814f1bd62b7462b8a0b06de3de46fa93c50c2a32ea0a8c00b027b0824ad2409580160824802400ba8d202546c9800b0412025406d9071020102be5b4940c801702546c9800b03da02541c3902a8137050c47e4095815e01e440b80af001604f41a380952ab6340204ac00b015e026c0aa809501b608240378075027a28a4651847104ce0f9c56688870502344c0c9807927ba002c22e84411e8a31c204dc095068e0a0410480af00de036c03a800b027a28a400f8079001a05dc90f81491fb64bac07d81512a7a433c383869524ea072cadc8f4f067a026c85184630861072e2e082530d1d054697583e71806344c10d85811c1e05447ac4095815e01e403a83470396055409881f920c20eec2be91b7238e470c45788870116025c04a845f180e15520fcc347039604c40578155027a01e403a800b001a344c45b8285238e470c45787070afa1604443808b220646dc04b809508ba11046038559197212a486941cb815e01e440b80af0412002c09e8177029201e403781cb07ce340c1f041cb815e0d1c104800b243e04f40bb814903d601e403a800d23d2344c10d87070b0256dc4658ac1190e2ffc18a81ca8137155404d855a83972b045c681511d962ffa09ec0af00f2002c0ad813d068e0c841c880db071a064c0a78267102e0f9a09ec00d015e01e41a3832d06420ca40ad8391071a01d403781950326053c1c9800b01b6099c09e92b327ba0c240fc8c5103963e121c9cb4d145e32146438bff1886320c6118c751b3a1e241c186af0e2618b4449413d82b601e4104813d151a161c335923687230d1c1c3c32905110dfe1978288868f4134057426780f2435c2be807925d6435c2c28587027a13ca057c00b03da0d1c40b9011015d07e64e68ac127d2504c0fc40af80160fcc104837f065242541a3800d02ea59b41448175028a43248de91e306520c8461c803505a2099c7ed80ae86ff42e4005820917150d1e00592c685eb1a8c39f84aa850f01b469740af815e47e4a9a426785ba581a123c2f52cb108ee90a8ad083f307e48a18489155d072e0be87e118b9069e04b851f218906968598bff0622310a0becd27139a28d42e78a3281f31124657400b801603e40be8501001601e403a806f001a03eca3491751b26413468090b50afa15fc9ab925d296659c422e8e6682a30544a23417d801601e40b8815d0a0a05f407c91ff00de22bc0d282391ff2161c2de813d09cd06968ff8079041240ec05f8113229a57ca0bec00b02e201e47c8816700ea01bc07c946922ea3084559904c82a3503c511414fa21e32f209ec209115e4de205fd4ef207502be64d8c8508f231d2038d33f22e62c4a02bc53f0a7a27ca005c209001a05f407b8057248a053c05f876d02d204f4005850109fe493412a815125b6495c40b94830502300c663400b841205f407b8057248a02fc09e93a90e7a05a43b681590066053c046919304aa3c8c0388503050e51cc1a094d1051241c4a4680af23364e04a1688030a76002a038c0bf02b205f402b924501ee08243b6813d04aa3c8c9d4817f02d2047c0a7808d23260274274800d0a0a0f549d3840107f642a416b948320de0bfc14085810d8e36541c9877700e2331c36b861314ba0f7c1b681a718c501c600680eb0d7a01c436b8613260a0db40e540bf82fa015c92280f7041202fc11d8149202644bc0d283292171069604681a4847705f402b808d0c9205f402b808d2326491407b8bbd06fe08ec1928281070e53fc667423b82fa015c04680f7248a2ef40af80bf034b0034adc8f23006a00840c780f2817f053c0be8057248a13a4104800d15de08ec280814909fe136c26b912f035e06940a4912f01ee49141049013070e0034046919307261e64a5680eb017e0a241348309043e33443a5852b216508ee0be8057011a19240be8057011a464c92280f7177a0dfc11d832505020e6c66795bb1ba508ee0be8057011a464c07b9245177a0dfca56815f15de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a06ac9db0525024601b8221040602441ee84490aa21c9400585030a0203544718d6f20ed11260c5854d23ee06fca3e80fe87bb088401b85010a06062c1c4820307ba15443c6871b1cc90f7604885010406140c005803701aa1c9447194bd085e1dc47fd803522c108861018b9c81ab062c1c484a317b603543a284a121da1c9495d91ad0b0e588c6b740d589460e2406a85510a260d4423880ff2c46020c2c29159175d03fe236827b08dd024601b85010a06080c00580910946072c251818b03821d1494484a107ba1c9495d8d6f2359024601b800b0316080ca6881c3199a238c2a8850b052500de101800b012200dc3b88fff19fa03fc071829281ff02440058203006e1dc47ff8cfd01fe26a414940ff8122080c01b87711ffe33f41444037801600dc073959f001603fc01b80e704410b1e0c582032ace11548b0422193c20a3a07fc0370f2627840738b4a806f02440c58203006e070a071c6e7058d00de1108275040602440c581bf018608842c181eb0a022cfc251850301c60f7401b94d10a5603fc281800b040602440c581bf01860e244f140ff8a0613a4005830902e203fa110c2030122062c0df80bb0a0600dca68852b03d61404274838900162e1411095bd0726014c2518d5f061203fe37f86f71ab21122048c50303160e24097813527523a7c4f4854b037a02444f4854f026a062c1c493a9025e160c09b8169040641dcabc8759021e51cc4f280fe81234c1c048857f238927a609a818b07124ea4097858300163a7c09b81590406437c63b95bd00a251cc0878c190b1202424f3cfb31f9212cc75649e5a06245522ead4a30ba9278e4808d5e8a171e4c1c48f9b0e7e1a3434986e50a1527861978d3a841b08341cf40d981b23ab24efd6671b0920562fd90510c3d0bee3f488151a55044e08982fb214e0082345c2390b0e1a2a0e8c62f0c2a07424eecaad2321094e2c5864504a5274e39887d693a31d9c14644cf89d6124c29684cf229d27263c2831d2505270e0d0849493531e4c8d94987930e121c6354905821a25e418e892a91fb07748da48c7803e00541288d0e915f0b44178935a912717bc894806290bf0c8487e484d809a33ea0b1c1631099214e005812f016921360058fd29077002c146407b801601ea41ad0b51e7920ae85a80628f83135c59746ed84ca009c0788daf0f8a1f0437687b327f60492403c5990b66100496e48058eb61e5c73947fd8b2a1bcc3b494ca8faf369419a87fd10560dea3dac43d196e462a3cfccbf18363a5a12ec64504b91e661018a8c8f131d6cab847878e821cfc34a87ab0bd11db6a3693508ed31d0439f86631c2d1d86b25823900c51d4e24589928e8b005c00e928b2c011cf638d87488ddf3d8c2ce92a088873ab475484431d451bae687828c8dc32a6ca4846dda47247bc14c46c7926a2c240308a5e8d7b523c6b440a381462d6a351c02d02ed1a3e0aa89a88cd716042be8cf88c93002c316c02f289118161fb87ec83f31dc40fc451f830644c222dcd1303d90eb628a86dc860f192c066c00b0525015e005890500ae12344f74057801a0eb4183862d00ae279c4f283b1019a424c82d80b508b50f1e32f810525ed0eb600589e70c76191c7b283c6860f278c183848b0c09033606683ad00ae27bc24683c7801624121d6c62d13ca108c4f684250762114422989e91d0a00741d683fb080e11cca598e4d220a4564482848d13de51e4ae8906d13e227cc3cb870f13c24ef4aae82eb103e277a1d6c62d13ca27a41d7800b120a12344f7947913e213dc73480f11a02384a066d5dd08e211b448283bf03fe122c24689e313de0f3402b89eb07f60ffc1fe89e92ba213ac4f99481110221ac35889dd20ca0a2202bc00d120a122c4f189e70c7618b44f280cd13d20eb4295852d00ae27b459495ce875b278c28189f109fe27ac356878313d213a431d800d120a07fc4f29433110221f44608873055657444f98c7906120eb4803956903ba07ac070840302e623ec22e43ad8836108c4f6870f24090aae27490930b861774200840d0dbe3424184823700c5033631d800d120a07fc31689e5019a0eb42e185e713e20f1c2028d8908da106c2118425055627b21d6d0930c76103c1e689c3075a51e44f843ad93d6003448281ff09e250cc444883929e227843cb8bca855718ec006890503fe170c2f385dd0bc627c42c583c700ee101487583ad08e634244f5915909e20aaca1989df0a3e21f21e3c783082207b41e6830913d613c41e340cd8c760034295845b28d2526c47d8bd5237a40bc20c81d5296a178c8c684250b161e3c33180cc88b714ac31d86490846116c41283cf075e1c72324c9ed0a5a27a2316c485090e27bc302c00d120917f624a8c448b831e1c993433d867a10f2058caf70162297a127c5fb049d15b673187311c8d149e1c782888a3f21cc28844f38b26203c3d3880d114a15ec458861b09cf171434144d99ff612aa266c135025e00848fd8bfa8123056409a812f040612ac00d809113522eea255c25b04b2160c5eb44a7931a028451a447d8582423a23cc26f04aa485a224d0b31c2240b21efc00b1b710f6e2a781c687ab2d4c246893c8777005c00e807a87270124074439187ae139208ec1e5023902a656a80a8871b437423041e19bf2292c13181e11e0d0e1e2c78fc91f52) (ReplayFast.packedGroup 6 0x114c4f2865f042623dc9b795d10e62164c75183a30bf2369c328904f114e29cc44a85cb0d0527a6005902893cb0b741688e8685331cc42c985fb053222844c0d017101a26024f0c335206523de21d845305be0b742ef83990e62040c16889e11d56040c16f82dd0bbe0e6439882d1056e23dc4f1c65f1d0d23de2c98623114e225447c88f7209e1a0c2e58a7693c317cc2fc85fb1d6239fc328808d199e35045bf800d23663f94a5549818cbe4a9a221c44308a649e422c444385be114c16e8399020649e43a585df0e62110c5af445388a62604047803505ba41bc06380cb0afe3faca7e49b9806a50b24c0c2d108a6171c04795110696260401a82df05ba177c1cc8731020626e419a906f01962cd42bf854d20e926e66968e7c93030b7416884531a5a3a1a229c2dd05a2114c74382df08aa114c16e8981137241c462549b993020b7c16e85df0cbe11543a5845308760e64398810305a20adc75486510ad2228480b880d137239f42fd92a69373181c6a094d51981260616f84550e960b742ef83990e62040c5b849538b3e3f723f8c59314f61a222e3c6071b8e35021e2c3a107890e6616e829a82070b74081829ba16a3a62081c39905be0b742ef82d1056e099485a946908f239ec70f8e87290641c4837865f04d23aac2bf85811a820ccca6a89531b8626e43f887a70536171c08184a51d49254ea41827101f64e140c5921087330b7485a839904c23a621ccc2dd216a39f206bc0d707320a22167cded04c23752080c0350195035ea419217020246a416880d72a590b3612f8056852b0b3c166830905291cee005873a9283161c9898238806300c42f2428795ba003414347d9820a197c3ec48838592041432f8882927f06ec0c992e4923f002c0644537a93a549a28fc5370a3d1b06b2689f888b7267c22d43918d820e4240fc18f103d1926202864892070e8c8d148fb8402002c4c044b783ca3e021c5c38b096d238607588e08f2b16447f9477b8b66286a3bcd4c70f9610943b785e307291dce005891e8ee30f045e044e197722f4c24084e08eaf0e0c3bc86af0ead19c610186708dd71bac58444f989f22a1a3afc90300ae29a448f4431886e45f4218407589ae01d23a2d40b05110cfe1248361067d07463bd81d08e0b1e0c3c58c468de31e4c5e546eb92a602844fd46e19dda3c6a352c18d084611647bf845f201a1a9235bc4070d6b364c0f645e5809a01ea2efd0b51d5d176634b825b00e605ac0ad8d968b3727441444551808a4994919450b9e723f1c23e8eaa899b03c466b447787c211ca1eec93f09162d221c4c48b277107060f281dd03810c0699791ab0601058ea34838902c60f72224cd0100c50f761c488fb011242e4019937f05ba51a444381ec871304dc85c43679ebe3bfa1a8c57d046d0d267ae8f57095e3d4a0d7c1af16a90d168f990ff098d0a3e13c8d3b2b121d74375427985260a2431e827e84a7049c8ab922884a3080c0bb817904a25602110cd412c8206fa0f8c20327be458c62f90c8837b06f4035409186ce02445d340df8406070c0e390c90116061c0158c1c81231ca41a2836306de2e7a036d4d1052501ae00582030a0605dc0bc80771ff605240358d0d219e1c1ca9e9561006e0a4c1468795029e1c24331855f0d6e4aac2cd825280d701ac28186f520e25602035c503001601acad0817880d701ac2ef85e50406140cab0914900da002c2818705040601cc03b8a2925d2366435a8253051901b6005807700e647ec101815b24f607d2035c00b2c8e0cbc6a8820303ca07c428191bd0d0e002c03b80372ac2591c196832f00da00840f5840500d61bec2ef85e501d209e42ae871d0dc101b606f8290806f080c0058389031600dc048806d044205d45eb81770d0e0cbc37480cd0bce2fdc31d863d206e03a2110c06d006e024411081791c42024401b8221037a05e2110c03701220a3c0ad957502b6002cac0822120ed0a3e0368091006e062c1c4820300161bd40bb817922c200ac7ff918f20ee58f4480406d806e01b4a9e94a5040600dc048806d219e05dc83b817904a233f40664251801608860158fff231d01b6110806d02b62f5c197818b04a20d22036c037065e01b42c485810cd258c43c980cc850f2c842438477128101b601b822102b62f5c197806d1ad241dc128c271051101b610180910316088400580372ac20cb415883bb065e417c6fd815b17ae01b492890311da6103a036c18b17b601b40e181bf0562153c9454221865a00dc10180912ac208841438bda844300dc04894d9028605148de832f065a080cab0818b04422ddc12883510eca40c411c91e484a306f411086f1065e0a24139865884430cbc0058293006e4b4a0dec32f01990246097813501220cbc0ab877317ad02461c4818b037a221c0488203006e04bc09a810f01123f9a0dec03703d9043e3af93e2812304dc0978037031653441108091021e0a3c0de8135026e04bc0c583890406160c12885d927c50a3e005828e821f062c0878348844304d4097803703160e24101800b28e63fb46ae80550b063a7c9f891b9219e41da048c79301220d348118d788123378c867403783160e242808037012204bc09b81352752160c74f82210396333425188e30aa21e348fb850b099a0144a398ebe844300dc005809103160e249d48159178a)) (q (ReplayFast.packedGroup 6 0x1c74211858b0cea0ca435381fb1092569c4e49300834b13a456083290642069229cc51907be118c16e82df000a14dc0cd845d2a8a594c38a85388ad70a647164539883e542a29bcb9b033a14769c98f7a8a33104427482dd05be0b440f383df065a00342e1832906424f7c28c8a1d121a28d44e68a0703fa1abc4e44519a7be4d8c231845d0aaa535486e8057141e3612208c2dd05be012c2cc83df065a10449439127065235f420885ed0b624a1c1848411176653e48de877508c6117423985190a5640d400f8dad078642ca273c5931ef1136673787311cd9079e0f3809708b9079e0f285990096079c2c3858915ca11cc31d94bf0bd21bfc20841e788c6117428d81e703ca16640258d1115ca438c6b685850bfe15742f68411064213fc55844ab9f423c2c4e98e54888b061c28e95011fd50fb60ce8029020a197c19a90a10255094e1af88831f51091679a8fbd1f4a220c788413b8da2094a06fc00b1305012e0b880df009600bc10d857f216a0c848a0800505a20b7c005832902b605aca3480cd22ba0914222813b22b61a5c12d83ed29aa2f5c7cd8f7d1c9104ee06682890c7a09e468788d10276207c5098b2d2b1e12e4abb444586520334144863d0016056c025816b005e51a48ae821b0afe0c848a082df05ba111403992b507da343c40f8a0f0f1e202a1f6d46922b61762122c00b005e42d46c983e5048751241f340dfa16a364c16f82dd2a6a037c1968f731eee3dec3688b6e8323185c30788ff0fd5037e16f82d11b2642d4a34804b005e086c2bf800b065a056c0b5915d01be3de46c28e471ee63ddc7bd845322b61764b3190e681bf0f94a2483ec809700bc10d857f216a0c848a08d93000a0b4416f82dd056e064407d804b065209140b8816b02b603ec2c0857f07ca01cca34928104862f54767819b01be497c2a5849f098a531c5c28271095654d4221c4b50972110c7dd44ab8b1e049c86987d3217a21bc45c84ab09f61b447bd84b59e3209847e444ab9e6a3ef47b98fbb0cbe40f2221c2611e21012e0c880fb0095091603d90370776012491f84d904f1012e21d802f043615fc85a83212282364c16882df048a12d4025424583220274017821b0b0215fc6c9805d05a20b7c16e830906520cb40ad807302d651a4940824317aa3b3c06792f1068e497c2a5849f298e03a4066915b236655e43bb8b6112721f3c7f44243a5022c540fa419186520b7c168802f0642450485a821b0afe10ec22184e700964ba416e802f05be0b441909141216a086c2bf843b0886139c025807302d64ad40ad845d08c642dc1448ca32ca60642025c32100ba0c2403d8a6711e22c5c00d801d0096002c194893d166e0cb40fe8b550f0a0e5c419883710621fd441688ad048609142d482230ac2173c57d863d1a1e12ac12d805729aa3e6c5a88b570a7614e489b8739234e3a747bc44e7805e42d46c9800b07ca12d6a24817107cd110e16f82dd05a242d41ef802f0436117423190b70886594c027832902b605ac14492b5194606462aa954503220082222c00d005e086c2bf832122820b7c03d8329009251a490882792c823e6c8e9444388ba02544ef43ef865214ea18fc31f0506046a1ccd35309a22ed21bdc5cf1315001685a800505ba3ab20d1d4b720dd040e173913e800b0b74002837b216a387a002d0b5000a0b7c16e85df07321cc408181a31d5611343288569115605c46e183f70011068e22682dd000a201c22282df0bbe0e6408182d1056e110c04ad0dd2a1e5354aaf400585ba001485a80951b263aaa04ac2dd05be0e642ef873106f642d425a8ea705a23a1c0d1844502060adc3ca88b1116a405c42d88a51b4a39f430380990ca215a421d8d8b25923a9446592a8800b0b7400290b51b8500160d1844505be0b742ef83990e62040c2c982d1056e0fbc85a8ea701e211342218099000a1a2427b8682801303c401287bb0f9201940049052800b113445888b9116a1f1c4528005012a188c2b78cfe896b071c3a58b012086294a229d2c929aa43721f7c2dd05a242d474341a3888a0dec16f82dd0bbe0e6439881030b260b4415b85770cbe387422686231152229c3dc87c7112a114c2b586c91d0e00f42cf81a31d161b4474792250b2e3704744802507de01141dec0f100c9068e91583bd1b823a340d18dae88a715dc08182df05ba177c2c983990e620b441bd865f1c3a113431188a90f8e1114743803d0b3e205c1de8e8d096a068c7458daf08123702222c2df05ba177c16890b513c60b741bd90b51ec20b7c2ef83990e62040c2c982b7088a1a2445a88a50c4617e4751444585ba0b7c2ef83990e620dec85a8f610206164c1688e1f1d0e3a8c8048213074617e4a7d8467209e22a475085a10f8e496c6e181710c92217c77185a91d55110e74382991cf90dee93c907108a600d416f82dd0bbe0e6439881030b260b4415b88f7088614dc74382130cbe139c0468ceb20de032c006857f033635041998bdb06f629dc47c8b7f104e183422244e78cbe1cc42c982b71d4639f444c83351302200445088b109ce524a221c8f708860b7c16e85df07321cc408182b713d239f414c89e493d300d4168906f26a62d7c2bf90f11a8123de01a82df05ba177c1cc8103056e10ec47b834713ca0a644f589e91d0127ae15b82df05ba177c08183990876) (q (ReplayFast.packedGroup 6 0x15a430d8265059e15bc2bc8dbb0ad7023467f40079bbe197c08287310876118c22c8e05011e12ec45e83c706be22c445a80071baa229442a8cfe884f205c00282d11e7604140258e09004e0bec1fb8f79084e010415b856b02561f44406847d06c62d322b5c2fb084e3de43998005097219ec0258e0907ee0ca4184832d0a171254623442785f6164402080b90096001416882df05ba0adc18488171c123cec1fb80270f7a0f1c7d984bb0972109c1958a370182263c078848d1cc2125464b948305063122195c30926de0d1cae8817d0656125450e44279ef23c5c337833514220d1c61442fb81720bec40b8fc485f702e402582fb102e381a17dc5930172010400282d1056e009c40b8f771e721cc4082865f05f61a0c68388b885f7109c40b80b906120adc16e82df05a2001421d804109723ddc2478e5f0b263ce439884bb1f7e11547d389e11e2a17e41d1865f020a084c2598fb1004e15ac28586af0d560bea2b5c4551f4e17e479c81050876186c68388a88a1700d46bd82d1061219343299639117e223410d870d0afe16046a093150699123e79c865f0e6235ec2c982651b5e1efc3e287c9101a2254455850b1a521a0c852856906721abc3c086df0bea327a213c005004e164c02080b905a20adc21383c70e62205c7bb4427902e3ce220fc2651b5d10461308335010a093a020c81700810bb6398865f0d1222c421388b481d7084c32e81070b2222c445a880d10b61fac4528d2908fa126417685a90b46186c389872d104101a608292628083066c05c843b0096001416882df0b1e107c20881a100823cb47e18fc71f92382c73184550ca2009c7d580691dd6268caf98fa318f6510423c965306962b7a034c65103363b6c2d4823f01d63f7c9c2889711363c6480b88a525090106002819b083e10440d082df0172163c21d804b05a201047828f371c6e3ce46ef8f3b08aa19443988f310bf2186c45088a911461e7442388590f42489c797806908ca522c177cec1047e175a034cb63091e3bd40759384808300140cd841f0822068416f80b905a20b7403a80411f823f1406c8ee908aa57cc7d085a708f20e1a020c41f0336104403a800503420b7c05c858f08761cc40208fbf1cbe3b9c22a8fa713c211e478a40418336107c2088731000a0684109865f00ea035c01382df0172163c21d82b7061215ac2b785730b4a168c2798d2908fa0e0c1b08339214a22a445387b9112a1a0c36785c90b96223c034881d00820bba2b5c19b083e104439880050342084c32f807501ae10ec15b85771c4e11e4b33856a8aef066c20f841105be02e42c7843b0aee023c22a874b0ca20fdc64b800d295515de0028105056e16ac2bb83a3120657cc76f45ab8bf2226423c8ede8aef084c2bb40d785be02e42c7843b009638147048e071b76372422a86510e6257cc6ff8dfd120617e42d380d680eb197c109800503420b7c05c858f0876012c03a8e051c12381c6dd84550ca21cc42d48dff074617e406bc7eb1142186a03ac65f000a04140d082df0172163c0cd82d105ba0adc013804300ea3f047e280d907ee11542d4823f1f520e1c1d1808d270a33fc075924680eb00140d082df0172163c0cd843b00960b4416e87310a723efc72f84551f4e0e8c2fc89e11e2a02349c2906f01ae15f42bf858108e2096c19994d50a16447c46d880d0b563ee44588f9f1d6601d47d84539887616a411f85388aef4a741b0904e8a731cc43288fdf112e226c213c80d114a11f41b0856888230b7c05c858f0096001416893e51bda3c947bc8f7b1eee391c013865108223b4442b860519ae175c0758897270a20347808a67049211f2208c0b91eee3de432882df1ef60b44792865f000a04140258ded004e391c9f2858f08760adc1258f6d29161044af9842701d652aa125c65104260e8402285a708f23c042fd88150fd24a741258010883f0b7c05c858f0876012c00282d1056e0274014819d27ca37b47928f791ef63ddc0788213020a197c32884cd1da210447b685a708f2361478083a1102910467fc948b05ce119495743fd8fb60492191ceeb21c2520a0f3c213078e197c00380270d1238246ff8e07112a0d7c2fc8dd50af616a423c8dc8817302e440b81e70b3216cc05c85ed06460cac208800d20e2388422e90dd1ff20a2413c8cbd273d0a960a782888173166483782b705ba0b7c002804b03ce0ff440382a52a6a3dec208936308c6136486493df0aaa55142838f71020e02e2152c32903ce0ff416f84110b66201c2cc804b05a20b74837936308c6117420f94d5054a43d48df8554883f118c9b1841f181a536228cc65f22d11366014851888ff3f2473186ed1c15107e69b9545119510460f385b3100e1664025800505a20b7c16e82b70bd217ac364832b06461db41f283fd1ff2104407580c120de46a420f905908fd107ea9a841e88ff0ff45128a0f08fe13644658d3689b30ff437d86e908ba420c2ff870108d22caa20fcf7b1bda139c0138f251da248a402187b68823079c2cc85b320aa17a20f3c59920de079a1efc4d91c95079e85a846308220f7c1f282dd0b32079c19693df0bda16c49fa841f0a92551220fc3e5250e107c2524519804e36ea1efc51908220b7c168859907be0cb429c819b09d200342e1830908c6117429581a526c61774aa285550852) (ReplayFast.packedGroup 6 0x35c2c8807501d649e47928f750426197c22a841908263dbc32883a30bf204547b884b305323b4442b83aa81d73de422b8f8c80eb021c93c80eb1f820b4479b804b1c0a042406b8087013a001c05c8005056e104c0768075063e3b92075c10901ae1644043809d000e02e4025800505a20b7c16e82b708aa106420980eb1f52382479d83a3004e041432f811513ce3ecc14c8ee900ea16a409583870ad61f4214ccb2f1ff2131417392d481d7042439880070172012c04384130832115406b843b000a0b4415b8309022a0bbc44c829901d63ccc77a86510966197413087f081d70e8c398859113c23c3c32884b301d63aca14ccf0d1e62098414c42efa0de15fc2c8847929063504134833308220bbc6ff83ef1dbd10466ef8ec107df194430242ef8bf20e8c109865f09e611f206bc087013a042400380b90876012c00282d105be0b7415b80d724f2163c7df8fc51e721154398841908263e9c4f08f1508f204547738aa300ea079a06bcf7708ae3e2a043c0b9010e035c1778337a16a3dda177c0050172067485a8e5e81af021c06b90b505dd0cae25c8323804e1f62177c005033a012c6dd82d11c6e0bbc0848007017214e42098e27063f0c847fc40d7810e0bbc084800707ca02e40258005216a13646f680d71c8d0bbe17790b51ef10bbe16e90b501b1021e85a808682334a6c23e4087810e001472380b91eee3de40258ded09b2042400383e501af104c32880f119ae3b4495b826921a211e47804087800a012c26c82df0172163c084800707ca10ec16882b701ae38dc72f8dbb1cc2397439887bd078e396425c8e5b08ba104c26b8651010e32849378cd7003a250471340d7800a012c084800701720b4416f82dd056e035c7048fc11e76117408284d90b1e10ec20c841301e20c7c39481190256418c3e88363101a11f208cd46913ce144c26b849f1942162400f811905de352218fd4690f7a3ecc28984d7093e32842c4801f023210e4177c46b1779035e002804b09b20b7c05c858f021210ec16882dd056e0c2439880d71c0e3ce41e384b9091d02ce13285f9010242948f780b281af099416f80b90b1e10ec002804b09b2042439886dd1b6251a4003845d0832104c23180d71c0237546a1851309ae11ac0b78a8c8213001c1f280b90876001416882df106a010401390b50b1e04247bd8fc71f92398c0ce87ff1e3219440788edb05dd0bee0ce841e821300d416f80b9216a0b4441a80070096104c06081090a56116404782fb0c4214ac3a58f7b0e6a11e478c84b5103e48f217dc10901820b7c05c90b50082001c1f2852b08b21d2c2c78f7b1f8e3bac39a8651047e1fb4134950f096a29da084c0c105be02e485a858f0082001c1f2810911423dec7e38fc30ca211547d58da7096a11e4a4189291dd504260608007017242d4025841308320b7c2c7804105a220d480b90011ef63f1c7e184551f560e8c2fc84111e3204247da84d7165e0c8a084c80d05a20b7c41a8213056e198408487eb05ce16a47fc8eea822b135c83794690b02127c876854b0a2e045426880b4818342d416f8fc880830b7c02580c0800f012c16f80070082030685a8e0a8083010405c800705be205c7e34041902e0b7c05c8041000e0fdc18f82fb00960b747bd8fc90e6a19447e183ef01820cac4c5898501e215b422a918686570b7402580c1000e0b7c7e48f7b0656398c13280f112790cae05c944105be001c7bd82d1106a06d483790390afe350478c84b524d90c7e9b783472ba2205c51986511f910bee1fb800705be205c7bd8b57159612d411f82ef88f23baa003c817000d069636883f9065a3262003c2b7000a012c02082fb05de0b44792813b084e1944003872f0172069209dc591097204ea0d2d3e51ee60c7c33d81a4863f0c2419485fd0a160a2437e91b2800f0bec21382ef0ca202e402593e505a23c940028007004e164402082df056e0c241e384bb09720cac64b8acb20e6215c18f8c4885df15dc2138731000e0bec2c880410876001416882b70ca203b417785690c3609842f98ef5199e11e413486051d810bbe15b800500820bec21380070aee03b432883f70e62164421d82d111461e840938f37066e11541998f3120663bd423c82ee824f22a485e84bb024d0cde45490bd11421e741688005000e010417d82b7084e15dc0768f3708aa3cc49138f2f024e0b4415b800500820bec21380070aee03b401385910e621ef479983f701720b7c25c8f35065656fc1948ec1189208fc4ee40ed8ca21cc40138591020a0f1c25d81250e621f443ea880d114a11f419983350876186c2f985f91a823c3422a8f12810f0414013812501da197c08282130ca21cc401385910fa21f543e990bd101a22943d088b908fa186c341838106720cd419b856f0af217e42fa86cb0d9e3f7c448805f010e1e6a2bbc4270e620014003802705f6164402080b905a20b7c15b830908c614ac06b8e37078e0fdc25c832b092a0ca462440d78e6210ec1328651283a36ba003c42705f61644020804b000a0b4415b88171bda377c3988651000e15dc450880d08fa0ccc19a8dd5213a012c17d8591084e205c6f687310ca20adc16880050082001c2bb88a10a56377c32f8213013a115406b8dff0b520e8c3d14577887615a430d82650bf236ec22a8dfe8ae737b445888b5114a)))) (q (q (ReplayFast.packedGroup 6 0xadc20c80eb1cc6067423f40eba8d20004003804b05be0b7407584b5001633aa075c00b065a43248de80c925862d3a032c19d1b5d00fe6968fc880030b7c000803d1ef50006025803d000251bc00083bf0229000615b8005010e0104076803d0cbe009c08282df05ba00fc0328f7701d6201ca9a916902561f4c3d980f1000103ae0028007010e0104076803d03763db4075803f004e04141688453008a0e8404e8d851e02206c3df8dae81d70adc0028087008203b401e81bb007e009c0828f6f07fa214494780eb08ce3db2075c03d056e0014043804101da139c0dd8f6f020a00fc0138213074602041fe8851251e197c2fc87e90c6222ec0328f7705be0b741df88072a6a3dcc344922922d2460439586cd0eae010c2d64065807e0adc0028007010e0104076803d09ce06ec04e865f004e04140348f73211a19442668ed1049604ec7b68f75256e0b3c13484b321a23dc478084d702122cba01fc0ed007a027484681e7007a0adc002804b000e021c02080ed09ce06ec0cf8f75013a009c16f82dd0fb254d429b803f1eee139c078865123e203ac2668f0108263b4408492b709ae3f2a01fc2dd05be001401e80ed013a139c15b8041004e079c04387d90a6e54d400381bb033e3dd40828213100e3db41d0804501e201948f887b11e021e6c08480811edd0006173800100ca089401f86651da1079e394803d000a001c076819f1eea066c2ad41bb807a3de2076c0ed1ca249e47bc80ed83ce03b209dc593004e12ec39787d881db001c69680ed0336164c043865f0082001c0028e471eee00d409d9177000e0a642fd8e47006a51a40028041004e021c08282131ede06ec76885bf05ee032407e962c8533391c07c8f008277164c32f8027020a084c7238f77027603e42fd8f008277391c7b68035074201142d387e50f5201f406540ed8b26021c32f80050082009c0828213000e012c15b80ed0bf6079c14c83b71c8e3ddc9f2813b0ca23dcc177812b059e1f4492a8f6c85df0edc2fd85930cbe009c0828213097612cc7ba8f7105de3dbc4ec81bb1da2092c7fa42ef811e144ca5784331eda119402285a70fcd0a660f380ed0bf6164c043865f000a010401381050426001c02582b705320c7c3de83c7097612e46968f731eee0bbc7ba431f800a012c00380870082009c07685fb03ce0a641f285930cbe0414109872f007a3ddc20c8f750ca20b3c25982ef9ee2135c03a8f6f165e06ec76842cf800a01040138087020a012c15b916902560b9c3e98ff90f423b4442b85d6853334b420941e7800e34b48388e4683770e8c042896081db00140208027010e041415b80ed02561f44406847d066600f472381a31e0103b60038005097612e42598d2d1eea3dcca348e471e023dc48378ceb01f215fc2c080ec824f13c4a1941158082001c1f283f507ee0edc7b98f6d100e3dda076d0fb127d01060258041000e34b47044041800e34b40258ded010e001c0258005056e03b402085930e6204546968dbb033a099405c87d709763754702810920ba02cc6ff4115800a01040438007009604540cd81a11a5a381407c8dd5059e220c4dc8dfe822b010439880ed010e012c00282b724f251a408a81271baa0b3c0d2c3350231049e01a800705a241bc67581a301f215fc9a9834d03763f9487d8765075904563988593010e001c025800505a20adc70284bb06be375483885c703cd03e601a868481db001c02582df01da34b470540ed85ba0b7c025800701f2021c00282b70b261cc405c80ec81f334b49fe40ed8e62164c16f804b05a237840438005056e0d7c34488b1101a11f419980ed216a36ea076c04b034649e46ea40b9805206741e34087800e012c16880b9000e34b4002802701f2021c16882df106a001c792907101da067471b41098a264b2207cc2d1010e001c79d8599220d03b639885931c6e577c13286dd01663bd42298f30810f0b4416f8007000a021c3a580ed1a5a20d479b8f2509761ccc07c408785a2001c04380ed9a5a3cea043c2d105be20d4003804b000a164c0438d2d28d23ce46ef8f250ca21cc4076841302123cc421f85f90166186c71b88a7006a41bc44a83990b023acc0ed81eb09ba56dc79941099a5a3c942298ef504c217eca4988a9114e1f1c44a88771d6638dc799808f295d03b616882df106a001c6968f250e623ce4328804b1e0a03ac21f8f312bbe171c047803520de3bd42bf826120ea032c2a68b5681d731cc63780d7a6de5742043c0070096035c04383e5076e0fca06bc2d1000e34b479a408785a2001c0438d2d1e49021e168804b000e021c05ccd2d1bbd021e16882df106a1cc402580b9007b00f404340b9906a3ce420c86510da206949b787892ba234fc64a4087800e406a03acca1003e52ba003c1090172012c00282d105be0adc00384bb00ea42d42c78f791c123cec39981a1004e0f1a03ad0b5000e4be408480070e5e164c00284bb017210ec02582d1056e01d40d08087020a197c1e388bd004e381c3288572810f0adc1688005009602e408480070a5601d40438459011e1cbc2c9843b1e721944af7861b04c217cc77a825908f209a420840878342049a03acf771e4a197c45e88b1116a2034452847d06661cbc2c9852b08761164328861b0bf6437478040078212001c1f280b90096001416882b7010e) (ReplayFast.packedGroup 6 0x2cc695881310861ea41e483cb00fa119435684351ae246ba059c383016502161d083a300eb0214785400f8e62164c32f8261066a17ec23e8981101e22c43fd8683049e1b2400785e90b42447a034c03f0002021c15b806904c217ec4c0813a80d300f415b8005010e010401f859300021cc4195802700ce170c32f8105061201a403a819d04ca04641c08339024a1f443ea90bd101a20a445288b91a520df430e86830f0a17d4059c6af235d02167ce8f9702123e6203ac067056e0b7416f8005000e021c000803f0082164c398832b20e202b44039469004e04040828e5d1caa02140cd83c7173601d472b85f9024a164c32f82130fa220341e28d290206389a056c5930172396a042c06720e2000401f8087000a010400382d105be0b7440387310b26009c15b8085078e0bb42208b071a9d021639880ad02120214220855929aa03b2056c53715f209946d7844d283902163c4936f021211042a994d5093a284a034d469056e00140438041004e000401f81010b26001c16f82dd1e2601a47168db1016602e47878f0d0a26154c03ac00705ba380c2228bbc80d341c4033c087007e197c00080050082009c00382b700ce01d42c98731010a040405680c100d20f1c344819b116203e4406885b1e2611f41b086510fe217cc44c9075011e362c283849b1e1d030639885930cbe098419a85fb08fa260440788a111621fec30e8683049e1714007911e80d301a40cd8067000e247a034c0c1000a00fc2598069010a0adc0208087000201d4a3480270202019c01a800701b63c3c789812b26a60324065808920de160426880fd032504ae0608085000a00fc2598f0f28d2019c01a8007025607ac1cc412b80ce01a4a348035127e160410d40db8e6209840d240c1800a00fc2598069010a010403a80ad28d2019c00382d105ba03e467581a320de0034102818b17b646fcade857d01522e7406d823f25ca24fc17b8ee080d3021415b8005008200fc043800100ea1cc40568069004e0404033800705a20b7c7db80c10256066c0cf81cb0345067e7888443034904ae07c89b908860912060c7310b260d7c1e38f11033603e2056c2b7000a021c0208027000200fc03a8101010a1cc42c980ad0182236c7dc41018e62164c25d81a1078d03060428001007e01d40338035010e001c00294691f7e02b423e880d11623acc7d8906f073216040ed81eb032502b604280670002021c199833503463c52042d27900cd01d6033927905be163c0338087007e197c0208213000e001416e82b71f8a01a47dd811508fa204c3d380ad293e279c04280c1011e01d46c58fa10be6169c1d0857a818300140208027010e04141098fa907461ea402180451dd21f047d0408585ba0b7c4f3803f000a527c043811508fa204c42182b7008201a47dd8007001e01f408081b5010a3e842d392bf223e17cc20e925f1f51021600382d100ea135c7d49401010a0d3406040ad800a00fc0438067022a11f440682df0b1e00040208007056e02b208ac001010e0ccc19a80c183463c5a056c0350cbe009c08287d1116204ac344819b03420de407c8fc11e2e50b41294067810e00fc32f8001000a010401381050426001c16f82b7007a163c0608e61033a3f1408a80ad07da04ac78b87d10f3a019c7d083a1008a169c95f91810fd6119420e86251f51019e0028001033a010401382b7010e041409587d30f6600fc28c82e71ff23ba40788043047e019a056c0c1056e001400380870082000401f803d05be3f140348fbb1cc20674013810504260b74a4f89e7033e06ec7d0807509ae3ea41d18b2f088203c477480ad008633b20ddc2b71cc2527c4f3819f033a009c082821307420114a8187a4833f479c04081091f5104560608041007a0fdc7e240c185be00f42c78087007e00040208007000a0b7415b80c10172396c0348e5e81731cc40ce826501721f5c05984b91602232c7d281091e210306000803f0e620b7c01e858f010e001c00282dd056e030472f819d04ca02e43eb80b32272312c78a81091f4d0306000803f05be00f42c780870082001c00282b7018204547168e4f0bf626044508651292504563988027020a06741328db101721f5c25d8f0f1e26045478680b3888e02ca08ac65f0426144c03a84ab022a1314650849f003e162421b41158b4e0e842a8923300fa20fc844843680eb135c03a40c185be00f42c78115018104ee4509492822b0adc002803f000209943988087033a0464199865f0082009c0828213000e0b442298479248609a408a80430b5208fc6ad88eb0fde089c445807d2835045670c80b31dbd0306000803f05be00f42c780870cbe00140208213000e0b7415b80c109762e6c72e81091cae0e8c2fc81150fd2447c3d78333008211e492190e11c4d04562d385a91caa1f0471340c18e620c8a01fc00705be030401f40ed8652284a075c26104ca38ca060c2df007a030400080050082009c043800705a20adc07640c180160304003803528d2031c04580891779030600382df018234b47de40c1818200040028041004e021c00382d105be0adc07583e507f20edc08a8fc681d7001402080c10002021c00382d105be03ac6968027056e045683880ed820a398c0ce8265024a1f443ea90170f86369478c84531f56563c92c40eb85be00f4000804b000a)) (q (ReplayFast.packedGroup 6 0xe661c78b2d06da28521c6cbd919e6339a1c5c67d1ed10e1e4898481148d0df647d88de86f73fa449d435f8f1e012a1a2c089011608121a1cd6d04fd0d068f990ff08da1274118433da8d2484219dd4690d15043ea34810e822751a40894339a8d20d1219ad46921350ccea348522865751a43774323a8d21ed218fd4690f310beea34876883f351a40fc42f5a8d21ff2177d4690f0d0826a348208854f51a415342eda8d20d02173d46920490b7ea3482f485bb51a44b542d1a8d20d0a167d46913210b36a348a9a856751a453542afa8d24b92154d46922b90a66a34841484f751a48054253a8d20ea2127d4692381092ea3482b2848b51a46db4231a8d2180a113d4692b6d0896a348eba843f51a46694213a8d213ba108d4691461083ea348a50840b51a48ba41f5a8d24b0a02ad46900a9079ea349308810751a404141dba8d216da0ebd469055d072ea348c10837751a45de41a5a8d247b20d1d46915190686a3489a4833f51a44cc419da8d2198a0c9d46912010646a348b1082fb51a4809413ba8d2221a095d4690f5504a6a348774824b51a43364119a8d21a1a08ad4690ae1042ea34855c821351a42634107a8d2042a082d4690879040ea3481f48203243c2408a3881ff060c6a340fda8d21e3c38c87aa81f303e4981902681f3122c81340f7809e33ea077d287299503b63f985330a7e151467240eb80164e1206cc00b0dc10356000839e819735041c640c181960c9c35d80d91db21a4c8a8866901821904a3995470a0246ac1c594d10511032e06a91510196030497f801721b1036ea6880cc81ab534419386bb0016035406cc0c12055032e06c94d1064e1aec00580d528e6534435d800b222e032a06cd15105520304a3f40d1805a213a065cbf705250306a6894690d764c4ca399151064e002c06687932c0603045f082d9102e2dd46af910b0e06455468e85e1291e41c48d584a3224e15c475d847510221554230898281830b5c8a840bd941e015c58580f6817316f411840b39e0a02b615e82bf0bbd02ae0058976814b1a4434c858a814751a42918a28810f51a4101912a810b051c5e740818cee4ae203fc9af091a339a03ec203256901d600082e480d300048c240679c9a0a22032ce4d2a1e03fa02fc63b1c9a38a2025d469105d011e2cf8d00808b0f54244894480871d14146404181d63c7c12f8e74807f18ec3bd9568807b15840be80a1082e0dec2534029814a028c02b4027800242e2012d46904f60cf2011c67f0d5e1b6a007c0012181001e01280070316003cabc9011000242e410c8e0319fa44043358278800f003c78b8f79000242e4730825f001e3c5c7bc8309000200148088025007a00fc79d9019004e010419d8fc91f661974756810713ce066c1088fc500fe00a46d480070fa21f5485e900110b61f0c45c84990156494c0688fbb02e2382402f80ef0046075c540404193ce2e8a01fc03d001e3c5c7bc8001066a42e4b348b04804b40440078f171ef2000401240278002009a01ed0111d5a3de400082bd09963cec013c21f002e4bfa012d0b91cc20364166402385ce0bc405e400fa0220044704800f1f52000485c8f79000a3f1406c802321ba11e4774823f004a27140e38cfd1a9a2a12011cf79133e132a007c00f00463eea012cf790002404490c84cb14bd008e00090b91ef200147e28479209a404410c821724323ba47048ead01b24cdc01184cb008608fc1fc84b919c5003e00090b91cc202047bc80051f8a003c0088e0908f2404410c82172432485c77480d90b1a15fc00a84cb04d208fc12d89c50fda458467e864b040a0a4a008c0012099003e000904d07ca0014916800f1c1200047bc90b91cc2067408f802508f2086410b92191dd215f400984cb041e010c1f084d7000d003e8088eac800f3ecc4f383a5020e4602002d02b00030adc16f8005000e021c0828041000200fc0338011004e06741b2847d102642f4464800f076a41c41ef400f8002009c007806705ba41c406c4027801e019c01f80050082009c0438105056e011401e8fa1100e3eec25c88c911b204a43e982e7022a1ecc7fc8e611dd2010c02583bc808b001c696806720e2010402283a10022003c01f8001000a009c04381050426001c1688e61008e1e6c3d287bf0f4e11f41b180f10155011e73091e70102114c7d44011800e34b4025800f00ce00fc00080050082009c04381050426001c16882dd056e41c406c8e6100ca114c23c8fa91dd20e8c04080432302004425c88451f76201c0238fa08097001c1f283b7001e019c020804b2c6a0fac4038fa080cb3c5c19a811904be41c4727400f807a021c0008005007e01d4458880d08fa0ce469488b5114a22e43e382b700ce1664034864b001e01042c987310656009c080865f0426001c168830900fa021437f85e90b4241c4056819129f601942298e56815b0bec7164085856e00140438001007e019c02085930e620cac00380ac80fb192c2e186c90f0217a42d980b30c520e940424075856e00140438001007e019c2cc80690c96003c02085930e620cac01381010b86197c082800706123acc34186c90f0234b42f785e929d20f942d085b3010a01f4326807480fb164c19c85f7223d01d604285930cbe084c0598d2b0f4e15ec2fc807d00e902b616f82dd20e202b203ec0450426) (q (ReplayFast.packedGroup 6 0xe7c3ad959715be00f40178192807b002c81b8bd50bde05940cb813910061554a248bb3078639a401e8fd0826b5344acb84ab04160e7c3ad87672b2e12cc0058135095d12ce5e189fb06f22c22257c4af06ee24342468a32895f2b2c18d8c8f076d12ae7ca818489330f0c09ac14902221392097c20b073e1d6c09a8499025e04dc00584ab055a062c0c981ec895753443b385ef04160e7c3ad8135093204dcacb869f19123f9427c81ed026a002c03d9449009a2ecc1e18eef076e08f47ea44a18de63554077954101fa17ba1ccc3991659127e37984071aaa16cc2d893f488cf16cc233449bac5e3c6224cd0650bca2372247c14722d911fe4838963129e4cfc43a447d9b664e7a23ac48d19290b1634f933f0bbd0b0e16282c30bbd119e200926888cb108ca6342cf8df21b9c16744618016265a1dcc3b90afa497222bc4831c5d0e661cc8c1688a7039c146444592422594222444d869e3bc2223c0b52052343a222c93112fe0c444b3444388ba110408043a3874601f221fc00b21990fe627f92d887eb081c5ce43dfa44e119c425884087a709742ad4389819214ec7be90b51c8d079e2d995ea80b316fc02c81e685cb00340b190b918720b921a6c1ed080e018a19cc73f0e820412191c0130036372c8e84299830209248ed42238eaa09aa080c29907be0ce41118a3d001a243c0808a1f0646120451c906b106621ac24a93b7051234241df93c7095e28ea080c299001a1e5c1a685c320da04021a6c299050627d400680c9121e0f7c3c18339139e0c8c1118a3d091635d45158481141228e4192834d00ba03c483283ad1c810d361ef8783139e088c51e833906461ab43fb86de8673088c1e98a3c86470a641918a1f06121d9a191c32307bd088e1fa8389069a0a643cb8223041626ec19c43f58016243a1efc3f507be03321fad4d114850f7e1ef8a39001a243c52195e707110f7e0068481121d0f4e2758a3a875346ac02f4397825a40721c4c48b14550d3650f800b121e05241a689cf090228e48348a4303e628ea111c9cf00e613fc1e9835f14860a6414189f5046e0ea4aaa8a09062a088c9ed8ec886bf082c0a4832f20d2186427e434d939e0d34184831d148644cc14c434d8016243c0fe8149090228e483487cb0f16290c353839710662304246856314821b7c2e18394867313fc8de84ff0016243c0a48481232a28e2191c31d139d0a66520800b091a243a0b2c1d92afd05567d684f709d632ca09dc7590699034606883032281034602680d102aa0c8c09d4155809a059c0b2815500162f3c4e840d1809a00b403d816702ca055410580d105320f7c8fd8089038903460b280d104160e7c3ad91cf2281034616b80d086470594005827513a104ee01691150276363c0ca85548607082c0a38d228223002c0a4907d219605dc02790370221089e11388ca82c33f141fc8e088147058405142cf820a1c74118425da2d61552127c2eb20ee0242117cf191e1e12cc73e41bd871213820dcc02b07e906de206800d0de635541dd80ef0b6216cc07e954127e906ce1af869e83131d34146410989b6093a07dc00b1ac5010e01b84430f1a1a54349868d2ada010c07d8c0d038e1cfc701800b04064f7cafe9581049606243728323060609742af827881f7010c221868d0d261e3407d800b026a042439f81050c8a4732084c2032ada1e343a483390ce2071438b9641045e0a2207dc4430d261d8c3b586e528ea47cc0dc81b3025e04d4087953f02ae0b3a021c443008606dc0d8956d01f60464347828881f707b4379843e808703ec021804d19f606f42f38c7e8087110cab68447088a110c006868d0d261e3402181ed0c8a1b9408281090e7e08bc5fe40fb888a110cab6868d0d2603ec223800d008619147214447921631fc14940fb888a110c07d956d088e153c9788278888f03ec015904925160224147444588861a3434986950f1a48d46a0808d0c8a161438b8323067207b42a7904888871bd421fcc7f01b5055e0ab815502b207b221ec73d1d8910ce34886991a95012e848804a87ab143c54c4045808a122c1ea44278942482c24f4299826a021a13ec27d0531015602a8238883f051c043441d930e120c3a9438382820e0c440887d10d61eb49a086b2882b427c0068d248823526c82443fd86de03e21fbc595033a162a1fac345018d0fbe09585ec87db002c0b143eba90e4a1ca658595241232c417d43df80ee01cc8ee90448797165437985e887933d44066435386a62eb45d1835917b90f1e0fe89c8878b34b403141f1a7be06240f843bd805606d40c943a3826a05540434079840607ac02480e100f10dfe1bf83a2875700acb1d43a18292080c04386a320f90dfe41d83a10f26179c281839506fe1c221d0c527171220ec57e83a30f2e002c4a6848709022e3c5c8863b07420ef4194817107560f14ae8804b26c50f162938b8906522e0c5ca800b129a2e5cae5867d21722ec21dec3a1074620ec2938b890f2e41b41d6c401080e017c206806287430e8c41d8b950ef22e4c27883a1075a0ede7aa8d0103d90eb62938b8907460ca4815800f21d10eae5c1883b0a4e2e243cb837506e60d6c5cb89f7170e57442a7870b0096444a1d4c32920990e963b3883a87430c2441d83a10ece2e221d0c3a117290e8e5c6800b091625321d0c31d14f9) (ReplayFast.packedGroup 6 0x2d1207bc00d006a02740638089231e4a2485c800102f6562483782790afa107c11c40f5ab122eaa04ed071217200047e682ff021e41bc2c0857d001a058c85c8c3900ea42d431e817b01760004ac49071006a0e545d594410eee0274031825520ee03d467782b481eb0c8c833409da0de15fc85a8035040602740c980f7077a02be0c684b6813b080c01a815d00ba13a4837857d02c630e403a90b5017610ec000809d07ca01cc20184ff0042419c11c80872176128c0798133019e14ac22a80af088a07fc2b387cd01e902be99e8f3f015e3a0c1b3410f82f642e40008035021d0bfe0bd90b900020b96ac4828882f742e40009071006a003406480b5247e03149bf82c7011205ec141906f216a15f41a88063206e0814105829d82fa4aaa0bdd0b920e205ec93c8035001a0314044808f016a032491f82c708764dfc81490b900020adc838816305ca30e4837828904f2163c2be863d04720bf414e86e313b602f414d84590a560bfcabd816d07ca54d49558f45098a3ddc7b984fb10e221bc44e88b30baa52a47bd42ffa7ca07b49cd84e9291640b417f8a631e910bfe17f8de51e863be41ef8f4085ff09046f78df12222420217dc599000a42d44494151aa9a0542163c63b20b501e603c8c60826f04dc16342c385861e7a0d3c225034d04be000812e828b10340a242ed87fe0ee2173c0050d690b7e2cc9118834b07940d2417583ca05d2155c00d09310a6620382aa852f152c3524247853a0c02121c59505f5087616f9208834b0764176417583b20b9a09ec29d05fd04962408c9c81ff108c4d140d3957a115c42e404b8016012c06f852b173218ec06987190f1e20942169057033a53342c580fd2ba1034e069848b090e31cc29e8c6a81a7034c2a08483131d034e4cd853d1325012e069800d0096120c2448cb481a7012c241848b132a14b44c9404b809631b42968c6a8097121c242852f131200346484025804a2ae426c80ff001a2b4c2438930804b012c57a829713ae135c578800d126229d405083791fc20a0c53f80d3004a2aac98f82990fb90096105802509ae2bc4006893109022b6c3cb848715a6122c56482830c760494a87813d200e526c0f2952c824b135c578804b15ea0a5c4eb800d126229d4050848115b61e5c2438ad309162b241418a7f0c760de43be8fe125762bb40c18d3923420e143ee887302ea4f0c38f81a509922ba2012c4d715e20034498848115b61e5c2438ad309162b24141863b024a009409e81758c7641b406e87232c8504f6a8780651bee41b2012c4d715e20034498848115b618ec3cb812509162b24141949b02ea04f4667950f004a15fc1cf906d181e091a0bac29709ae2bc4006804b15ea275c4988a750142120456d863b29362f54339828314fe0de43be8fe125c62bb40c191a1070a13a409f817481ff0a5c0258fe115ea275c10e84db15d9012e26c800d12620d54006893109ca29d4006893101fe0d6c1418a7f0f1e41b431d800d12620a5c4eb80a11652178c08294f315da090c19f8aab1f36012c34882fb119a1094607849681ff24c414b89d714ea028455c828901fe466c5764297852e0c1c578800d1262121c245848115a62b2456d90930c760dbc57a854f0f1e5744144873d165204a42f184e086df0c1c578800d1262121c569829706de2ae2183c307052f002c6bf8af1052e56221b7cae30a7a0dbc26e4297801a24c414b8355890e2b4a14bc355052e0a241848ab9001a24c4571835b09721084a3584e589022b6a25cc495090214ac2968adb23322bb21adc48b15910d5614b8a7515722aac1aa84dd09ca2bd214bc297050600344988329064a2b8cb058aed0a5a12e214bc2830f2e0ca41928aab030a2a7c14b8a7506b629fc124800d1262120456d863b270e075c77944b994ea0a0c2728af503fe2b8c1948325030a4cfcb05837515da1c3c25c8ba489cb267c1a344dd95c614f426e436f89ca2bd41b78a7489cb13743c7800d1262122c5648b290e92153c4eb836d14e9137626e911089c3053c68486c308e1137600689310973120456d848b15921de4210421d83061e2c006893103fe0dc410e9111168212e457144db801a24c426d8af506e24444245848115922b6c31d842308da0f3421044db8a921c6490644d995e2135e246800b126110f690c936e80971d8c025878883630a4c3c891f321fe071c978843d04fd043e05d9045040606c4429810e81bb177406e44d1805e5132266c65507ed0cd619a8daa89673a7c01084b3200d132e333961e853320244118298898f037c00685c30bce24148eb810c8977002c4ab44b5a3b212ce04b8102895f267458144ab8a06498224cc63d0c764cc20e5c017039508763bf88d70e71078690b821d217200140f0407180e2488a1d5d2b70b7211ca121cb29215906de005898482f74fccae84145836e451a09ac00b17c100f60bd820b007a04d41218145003604640d89044848705ec67d803c82f700f4005816302f1051600a83aa807b00f43b394d1001604bc0a285ef04850516105817b20fe051440b92008487011c121412f805e00e40bc403d807a04bcac04135a9a21d9c0f6803d001618b42f790b507cd00f63b394d1001600f409a83b70bde3e1406c823d04823b545f08df2826b082c1cf875b29a2126201ec1ed001653443b381350416))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40ed807102f657c425282d5004a38445b742d58cfe2d345368b1b0ba63b0a0edc835015a3dea058c18514be2c2405886c70ba63732041c01101061e5c1948219042e001485b80131c1a083a041cd2d065242e4808801101060014a7a4083802200143cb820b1c1a510432c81db0c6e376427f83fb1796006c572808285572cf45b7831d14d90a5623a898c83570b54951413780823c22088ca8314f22a24124822e81530aac0eb4023819a2b840d58aeb0a5a002c49781ff29a2009446184f7110223040548af32b2e363c18483251516008c54e40a995c204444ea81ab15d614b4005892f03fe534401288c310fe22b402285c10e521c3c33d947b277a436c054836309022a2c5548ad9065204dc23883a48357002c08889d5031a0c042a58cd882232b84005892f11de23b40fb811115ce0b7401284ed05d22aa429f88c310fe1f7c7d781ab052a2a2a174c2dd004a2b841748a8b0cfe048c0888ae709da002c49781f70336170429f88c3262e0af44408ab7061e218c54e84bf2b32124424982ef15d50ba60888ae715c2002c497819b01f62bcc6d08aeb23920ba4a6942dd82222b9c57084eb29a20b7455b42ef832e1c9429288e305d3156c211932c852b2bcc6c7914b156d0446005892f03ee2b8429f829515e60bbc54582e9022200942e088c30cfe4c5c4408ab711821e441059599073e2a74184922e82230ba41778a8b0a021ae4185820b02210c2e570853f156e0da488842ef852a2bcc57082ef09ee0094196835085df0a545798d8f156e0b745704295852a2a2c1748b7b111220e4177830906524c4455b42ef801624bc14a82e911da07dc4778b7b10fe1f7c0d58aa915162b849978a9d05de1244a8e802524fa4c14105839f0eb6531437042ef96f622044318ae10a7e0bbca6880250cf612f2177cae10a7e567455b42e995c2052400584f509ee2b1c1778024852b2b840a4800b052a0094a8e849105d213d456382efa0d2346a174cb7b10c2151a14acae10d02048c1bb853f001624bc0fb960f11860c3c4408a9d10321b1414a406b98d201aa16ed14514e50b0e567831d195906e60c095508313002c0c48293037235641f381711f9a06241f28d5907ce002c0b8935d026a0e5446e848b088906e68268d58831306e43cb818900160f9c6ac83e5005e05b481b8193043641b42bf8ae501bd06e60058e231ad5062607b83e5001635641f381b9068a00ac062816d077621341de819308b2062c0c690dd051a160c0c48342855b165403782ef030d0aae15682ab05b9088e281845b0e0d070e12d8d0e836339141328f4c8353011c7e441a3817a2fe417541878de659e41e5414189fe128a022cb6d001625140c38b7303fe13ac627804516fe4c9443e888910e620e40a0805703462cc43a890b116f22d0c2a581b08347050402b8b6d001625140ff818716e613ac0228b7f264a21f4439888110d62924627803716fa1ab40e18b790a9646620a0cb6d001625140ff818716e613ac0228b7f264a292462788f511e605045bc84230346534c59841a38efa07fc0d48632808b002c5248c4f030e011402b814116f215242118a010a424b3433392bc82832db429f800b149225142408487030e2dcc27581ff0306068c5be80c1163e0504ac6874f10ce21f488d41a38306061c5b984930a7e13ac5ac86ad039a43e4440887d077e21ac40488731c9a134c286851f15fe074c43d8222808b002c5248c4f008a061c5b98b6d09d625140ff820306ce2f9c41d854f16f239340738493077e068c87c8fcf0a062df20e1c49309d614f4ac841b1a9a22df46348b6d030e2dcc1fa8301166206340e68b78830f0b0c5b6818700ae14fc0e1831316860d5418482e916fa13dc0d8831922962c7c587938f16610ba6060850105d22c7c1858b0e8627070c105831316fa140408843138586363c5878123038614fc005894516b213dc33f888110c612fc24894c509162d4a0e1c53f05861a9c36286b9163e2df45ac84f7110223040d88b431b1e2c3c187867f0db506c61898354830f0b0c0c3854f16ba002c2438944830f0b0c41d8c6900162514066956d0f220c940e183010362061c2458ff90e8e55ac5a942c396fe0b0c29e8b6c85872db45bf836f06b6015c3be800b128a07fc1c2835f16fa13dc33d82c30246130a1afc149001641a452442c3961e0c24005894511ea23cc5bd8e6b11122cc441c932f1b362c7c5a1835f05862df21adc05716fe2db41c2835b16860d7c27f8b7d09ee4d0c1db8329161d0e160058044822352541af832f02210dbe005894503fe0dbc184835516860cbc1928b7d163e49f45b6436f840631a4005814902ee13fc02243678a7a14b45bf8be716f10d6e2a28355892a0d545b984eb16d90d5624a835516fa13dc5b64355892a1ae45b684f516a6002c3e58a4886a31e3434a8d1c85870c5453942b985860ae219fd0b500c645bcb2d900e860f4304826889f00c50c0663492128387081c0c68c69038506ae2a28e6b014206aa17fc32120cd0b0600784b0857f06149dd81852782319a147d48722522ea2128c12f0406487c00081792282080c04d88fd0016094414742bd89e2459488e812682f702b4160829a82c7058c2ef829b057e3a3a0b1c1631e520b2441a4163857a3e4a00cc019076d04ce8ce8fd7076d043e513897f0142) (ReplayFast.packedGroup 6 0x2d4aa040c981c20024065800700161bcc2ca806d249610040328d43011a199c30390f501ba16c4064406d819610040708009000e01b4156845908c60194965406d8196177407e858900d903f606585dd01c200240a2800b000e1bcc2ca80dd224e43d46c88459043a1a6c08a854f04aa443407e834c819705142ca86f301c2224c6aa80070012521c2f785af250e0bd4065869d152a025422c40ef823a3442065c5af0b621c2c06540e1880e0b2a004c0ef0802002c00386f30b2a002415683cb030e16c422c8463011e0382004c0071f121bcc32a81b30cae0acc07780070016177403687170c1205140958115033a0fe45ba8ddd1b1e1a9c394864b07ca10ec27486770b8614ac22a810f058638ac004410f821e0e646c282aa821f0844723911106fa043a108c37d166500267ad85691156002471e412b8de6195432b82b30bba01b408a819d036605140b480fd82de40841fc40ef800e1bcc07783eb08b2118c0478145000e1bcc2ca85ef2096224c038824905110386064943f025103269b694e9051a0a4c726849d0871001e0038d550de659e4064800701bd03260038d550b0e1bcca438a950b2a17bc83d80fd086101be6d58d5e800f100407080c9000e08442ad85530e7e1d04289863f02560fdc052863b00dd084607082110de64a4cb3c806d0559084620080e101923934144956d01060ab2064c0c9000f001c20390710881032606482112481032607082ad0016001c20684070de603244cf833f286a0a0c482421181c20ab42ee86f30a9a0842070c0e1030e177407086f304210386070943f2419038600580e1001610041488e4d132d001e00582a905aa001c20682c501c20a0c19f40e18f2210041e58997297203841a042c5800e0b5420086f30b2a19dc16e83cb26da53a466589970b620b1216ec40d080e13a41d6806312f2546c263823b11f50aa600386f309d219dc2e1852b055a0eb40068767021a241415442d58de6061c2ee8211a52601b2003c007030e001c1e585b10de6332ca74859526da100400582d4800f05a420086f309d219dc32a86570bba0fdc108852b001a0c242e18007021a01c4154d1eb289e25e2003c655001a3934239846d085a07740f585531c060a2400382a8842319542ee865707ee165410891f302290b564cb82c59c9a0a44236849d08610b0e0f682c3058a3e2435b82cba3c2127c00b84a0858b07b43798de70d6e0faa161c3b51bcd097e031951b047509261cb94870f1e16540368243152a0fbc07e84591c9a40d20fbc5b3001a0a2423e8278825b04b484841f1aa7645ea0e7c373008902ee05d812718b505fe63481f0824f002cab940fb829241a205dc00b135a121c0ef8127149e03ec0938a4f01762f640bf8c69001626b42458c851a2a53446738045090e077c0ff8ce903ee152c670870f071a0dd45d281cf09e230c466d8cfd08aa531a05dcc69001626b42458c85090e077c68a820b28860ca43ae80bb22c62a3c03b8e8483ef33a40bf8127149e31a400589ad09163214a688ce7008a121c0ef83f518620d8c0e78bd9065202ec0e341cf99d21c4400589ad03fe33cc1658ba5181613a4181417f824e293c634800b135a121c0ef852b01f633a42988ce1031a558a093c1270a8a14cc674825f19c1049e022817f29a2339c162812682ff0de41b982c319d1049e00589ad01424c7c618848703be34540fb8d352276073c0bf8ce10e4a09242118cdb0a521ab409384f122410b163ef887f0fba21cc00589ad03ee121c2458d1503be3214a688ce72866049c2748cdb079a52ec12494c709223ff467042c39b1e2f62124c00b135a3454245824881f70b0c07d90b8858731a41ed425f801626b424381df0016097c2118d1484bf15249668719001626b42458481190a330c2328a0109964af205dc00b0176030c7ff8a6500e6021c2298d1484931194642423b98d243da03ecc6900f9084637b821081a7034c006823a822f1ca4162406d8cae1332021c06d061a010c06b410783ca0764083811700e9077e081800b0839040e0818c4d0016077c0818c4d041620ec3cb8083073d077e1418d3c8207077c00582c3071e12bc08182d50929040e00584af0492077c656899303fa0b0c94b883310d60e3c2b182291952080c0c6828928d639340738ca7077e4c74081424980160e3c1498249180a077c656800b132607f4161929710662304257838f04be0b560aa8299a8d60a2212fc63b2ba64d82124c1df195a002c4c981fd05864a5c41988c10f0a1234655824909fe329c25786ad0c760a64ae84249801612bc3c78cad132607f494b88331182508c0aa8ca7092a34cc295867716521d0a0efc38f0016077c119c00b095d07866348b3883bf579c14941db80e601dc1d1413798d2536a059c471051102c613a8d5d00a901c61948007042d014611980510755001e0088283064a004c119801701061e5c194832f001603dc17d8219133e404490b8581056201c40588007008304dc0208e52800f005c10c8581056215fc90b9011133e42d40098233016607846da800682233bdc12f8e388167077c9bb95f1094a0442058c2190afe485c808899f05f642d40ed817b016200949a4867f26ee0dfc5608aa70166092477940b1933e40440bd921703c236d41648e9080e3005c10c858105620bec85a80130466)) (q (ReplayFast.packedGroup 6 0xf1c4bd412380e20cc2072c147001a08ea03cc4592396118a025c04b039e02ec03c800b026a31144c280e5192e1e340218a330fc213a42758c8b029215941c88d1d1b0e07c2072c079026a31148358837105a221441988630016012c4c28b99131602ec0e7853d1dfa13a42758c8b292a54741ec8491049228cc0938bbf02461a0426040798096073c05d800b01ca00dc6348043184a325c29e8135188a0d644c2911109d213ac03c816503ea322a09ad4d10095039602594d1017628cc29f800b131607fc622878b1732261407291111fee13a42758837191620b40938bbf062e008a093c1cf009654745e6849106a2235464b81d527863242072cc4501ca28ca025c127017632540258a3309ee04d40bb8bbf1b1e325c33d8875184a233412d4177992a04d418d8022826b073c09a9597192d04d664a80bb0cf6012c51984f703f631e49a1887524fa1a9c5df8c2514aa3002025cc95039e02ec0058c690406262c9ec81ff09ee120463d8177009655b409a8c9724fa3002025c0bb0bfa14f4296804b192e2f9c6484177992a05dc12dcc01062a008a0bbc1cf18d2080c9ec8135839e080c634814702ee04d47c841cf839e0ca4093c1271889073e0e78a33177e0c2405d800b131607fc06694d1064a3254600867f09ee49f43578c970db61e444629079110a481c64841cf977e073c5df80bb0246404414d425980162472128c50304010036006904c8403179c8dd4193994a12044cd40859c1a019a03dc37b16ca2d8432d9297106e2214aea400d83260214ac4800d04b201cc03b825123f601ec07a84e908121034201820523b251041ca8f5105120aac17f878f1a1241dc309865b06f62d945b08201127219ec9db8b1d253101ee12c8077040631a40c9807b2b120034143863b04b64584148840d080a026c8754291872a0a2446e814e84b300340c9909f0c7601ec14884732b660962148c00d0326427c07382e484b302140c989c704b20edc0ae800d213e56245eb82a484b3064c1018c69010a562412c921f0c2509660c9800d010a562400e807b09163e44855425189fe094206ec43b01b90946634807304b1064e148808500f656240068c6900e601dc8fd8193072a0a2446e82ab04f236cc47e84e9051200341288445055b120416980b5816a0c5418e8bf4855701dc03991fb04e2081407a425185220edc204820504e2069607b937483270a4420680f481bb003406e9109286903d66348250810b1e4c0068d9301e901eeac4804d051209d403d815d005e021a03dc04d2b120a2404291408093059c0b68135005e0a440068d13209a01ec0c98049258a00340d282790f2e41b484f41a5834a01d2148c7671b260a440a5904d1f9a0072154cbb304390a4607b8e2b005e364c1548291216a01ec31a806513520e546a18c8104390a46006829101bd0aa6006862c814712b40ef402d805a028a150d06d01bd0a4631d84d08297011c00683e502950a3e3fc824c851b00142cc90b5089216d489f80c10bd9073690e832a829718b40c4413d99aa118c0ef40e586da0112069c00b173102e638883a680df0074066402b81ce36cc0ba8d5c803b0c24037800d003a25d46238c03147e0e5452a8c1305122834015965118921c449de8c4280df1664147402ba8c6299a00fc63b1b1211cc072806e803b300c184800b147e0a34148802b17ca121c31d8c71003e004c00e950501ca43ac646916b077e324c2678c86803f002c5f2863b01a6005c00f83bb0262052c14f80b91abe40ec23b40d380162f9431d82c70272034c09e84730a0a23f209ed1ab07c216ec46e40d3827a309c989814725b61b1407f89a31926106c64384a50a5a138c28884e910e621f48a7402b80160a446018a3f26260a340a3870506120c746bb80d3027a073481d92db2a0a0a7c07f82c7017e04e44d18425083603fc5628aa507ae162c1d982a10056118c295851110f220e4a3b8a668543002c11d8179139a50ec20b8d16839b2b0c0e695b52356018c46e85970729073609e8aa52ad2108c56281cd158104f60a38a55265e04f41d4839485230a5418e86e0851b249c18e898c850331a49aa40f1a7fa03c45cd425584aa08ba12dd49b2211096647e83a084ab0ff484f424980f20e82122cad7090224b2117d01f126501467268050844b080c0fa82448447003c11186b7102d088e1118816843b0f0c28283b68423147414d420d841a18f414194412ba205c41378275082616fc84582f7000205c49fe84b10c7a09a427f834b0c8602441e9829b1ef20abc57c90d1045d083631e828302e25294ae8839527ea09d40b781bb1ff240840c393e51fc5079ea918fb883bb012c88841b384ca04420c3c2eb031602420a2c5cd0ba20092095c2b7122d0476171869e822b0bcc1d3410fa056364c00294d105be1664838945f201e01d4a748ccb283217a400b85b1021e0454146820d23524f243ac844c822b0a8413f82b503ba56142f8410f8b3253446c9800503da403c00a81e7216a53a4a2f907104b2096c032828119fa4ae47f78a491222269c1bc919f1ef503f652d80ad106a0b2474340e184e60b4206ec679011e50d2065c22508b9032600280070d6902d6604831118b101b61ab8a12801316242128c0e800f002c00386f30b2a038400480cb080201b492580651a86032422c854f0a92) (q (ReplayFast.packedGroup 6 0x9c47ac8f5d0ca202640fc8044813350d41ca800d294a00ac14195d101320434143834d02021b4413280a10776444204cc57f0afa11746a18099148a2b9410292aa841b03ac02483eb055641320fcce3d1eb6099479f41e1808e45c20e3c2b713650306060804929c1030623d80c10a0a00f2055c0ab038e07820f9c09306790786055848b187d071eb08802b074106f663481c103b607820d1c62704d9064698d806282930524177418d9d6a125443440db825a4dbc0c8818d01b50646a68812d268a1c5c38a86bd019906361cb95d0825b036c3468693224e04b4ae841878f060af20bdc307107502e61b280b882a353540a8417980920bea01fc02b007d05ae63495fc82ab19dc0bd410998d24f7a082c79120f102a60848104813b31a45324061804a2a4c17b93891575010e0aa806104461e4c1018c6900860ed46c9835127be0a840c68e3a808701841938037065a080c3c980a902aa088c021852b18d201c4184809d01be06f407c822f0a960dac18c870f23be19dc07e409d8f2631a4ad6863b20da11cc37f90c904490186000804f82aa14ac63480710612080c0b5854f0a96013c04e91611c0601841a982bf1742122c1b781f3212e03e2030c52b0612425c030409d8a96153c29584552ad20954030c1bd07ae03e418c8e93045d013e0b5809d024605540b5854f0d3e31a410193df22c6380c40b81550a9e31a403881870a9614ac18481790422013c274817121660d540308ab4809f051c63490c9009e555c0c84179894a160410c406180c22afa0b5c07122fe05ac0bc4191840637ec26f83e10b0e07e20bccc691c064f7c06f81551bb631a49ef80df0c760554a4395d1258105ae06f815500e256ac157415598d203dc0e34149891a01120a1ccbd036d040e225834903bd03b671f86d52c4d039e12983c281470e9c5aa40519ff20142035c25100d502162018e4c80770c84072403380560da46a494c4805700cc01d802b029213fc14c919528e201c4b23403b8c7604d4ae882891a121004173402b806618ec1e8803b010a028c1ca94411c1a00ac0bc8d5f212e52d4a5c83fb00c633c4315820307a605e48858239239e068c0a0852501da3dd2015c0010286028c706828901ce06ec68483fb02de0c2431d8659007600ccaf389170662061c01582f101ee085c10c908d002e1604876820d0206118c29580fd1d6900ae01588048287028c01d80850273003c20c40a3807602140028033027102160198011010a1014b239096810b004400680770066510470682891a1211c420183ff2492085c03a8083017a3dca041d2ad0546317a01dc63b07a20b1c03b808520b6050c0aa8083007656ac043403b858e02140aa808300ce18ec163803b014602120aac63b09d200cc47e800d212e00ec051c3ff215d021616395e70c76104404280a302aa00347a540a3858e021431d841100ee00cc1e8808302d6056c25995ab0322021c781855719aa028a042c2ed08160212163c4e9006605e400784e905ce106209cc3ad02f100eea4d9040806700cc696803a806700ecaf383f50f1e1e5c019863b07a20b1c09890c080770fd43c78c69007619cc857403babce0fd43c78797006631a431d81392c6600ea09ccc690ab500ee854863b07a20fd43c78cd50272579c3cb80330eb61f2c01d8f74827331a4114403b98d227f403681311b0647240ef8e9f1a0a4bbc254403398d200cc01d8139215e08a42ad869f19aa1f8c4fe8f8e87eb18eca2f86588017002c353812887df117425a8ae4824f120c1ee400b8016049a0c9c00b032501ee005807a87bb002c1ee425580160952117c00b045d0916005824487d7002c2cd429580160a52036c00b00d90f9e00586d88087002c02143df80162d821ecc00b0dd50f5e0058be48797002c23f43bd8016111a1ddc00b0a850e260058388837b002c0de43b9801633121c3c00b070d0ed600583bc8053002c014407f801601fa1d9c00b0ebd03e600580f88757002c48243a9801647aa13cc00b04f10e4e0058392874f002c25343a58016467a1d1c00b178d0e86005897c8733002c4ff4391801626aa1c7c00b21a90a2e005828a871b002c4aa437f80162d9a1bec00b12a10dee005844486e7002c6bb436f8016248a086c00b02190da6005892a86cf002c91f435f80164c021adc00b1d710d660058b2086af002c68a4355801625ea1a8c00b206d0d360058978868b002ca5543438016346a1a0c00b26450cae005937e8633002c4d04317801635aa189c00b1fdd031e00580c6818b002c06240e9801603a2188c00b11cd0c3e00588e4861b002c474430b80162562181c00b129d0c06005896285ff002c4ad42f78016249217ac00b12850bce005894885df002c49a42eb8016251a174c00b126d0b96005896e85bb002c4b842d5801625ca169c00b12950b46005898e8597002c49e42c5801626c2161c00b12d90ad600589b48567002c4af42a9801625a2152c00b13810a4e00589188523002c484425b8016246a124c00b1379090600589be83eb002c48a41f1801626da0eac00b12b9073e1758abe82ef0cdc1208abe82971f840ef40498296364c0b88049036e002c3168e22829741340058001007a0a4c0008d93007a002c0bb862d02960e5400e82a882ef364c000800b1f9a0a4a09ac0710ecd049e1228cc52602) (ReplayFast.packedGroup 6 0x1400e86b7003a179c2e1800d008600ac07b845d08c604d417384e928be13fc003801f001615242898030801704d417384e9003a010ca2f84ff000e007c32a865701ee118c29585e70b8600340158555059a2ca499e800a803f195432b804301ee0074231845d0bba178c006801f00764d8c2aa403b8e3a10a46eb4031a67a084200fc01d0bce00ac156837a801b42d400f80050019007e021801d001a03dc22e802b08c6152c983801f006210642098071040604dc0af84b52a52014c13c403181ee007403b807300f9007e021801d001a03dc22e802b003e013410181db02b612d413a80e8803f007401581e10831003600e800d03da007c20980e50419007e006825e803b0a34024801d00a2205c0318ff9009e00fc021811b0506007c01886131d7a1052018c051003a018c7fc811b050611e401f80f707e201bc715401d803a010c07b881708c500760278031007601447c8801d00be0f0495b94df141a0f4a02fc051007e013c01d821d0d8a010c07b91fd017e152440b954480630074028803f0086087481d92db0d8a1dc486580ff2769007601f801d026a1e3c83680f8803b0144072813500da014402f95b5007e00740288395031200c446e406d80be014401f8d3080bf017c028804f007e010c0a9903b25b61b14036809123124ed428a8517003e03e43cb820b04f9024602f806d00a24b6c027932f007e010c1e092b7234a11c403780bd08a24f92036c05125b6010c03683c129be0972036c05125b600c407b95452311017e02180f7216a118a028c001009f00fc0bc813500da085c00b82190b0215fc86092190b1e035c02f9441072a0124028803f01ee192c7398289009e2f4413481cf051617c419b93e5034a1fb40b78e251dba3b5436880a280db430490c80d71366017ca208049007e03dc4578479113e0d2c1418091009e4f9472380fd07b1019e71a90d11de5017ea2090c1009200fc0318479243205ec06b8283049e4f9400e8f3e80a300fc0918049216a4d6c031403fa9a23d9c32a82e71b261bfc41590b50bb6178480e871d0dce2fdc37f839701ee364c01f804300a21c9c871801b2a361d82028c6e70f26010c07b80ca807f1e4c31d906d0bb6178401f810b0e3a01440368067007e01443c9906d0bb6178431d810b0e3a084c710879328ca004ca8e827a80a3019c31d8793008641b407b845d084a523c0cf803f1c42437437f84df03ed00fe07b8793008641b46c985e10bb618ec01f8397203a038c38e809708ba018c212805f00a21c9c23394e2812f025c01fc793008641b406485e12c1207bc212803e812f1e4c83685db0bc218ec80e871d01c6517c1cb80c91b2651940098d1d1abe09ec239406d83965192021c097001e010c27480dd00da00440cb87970512106423880de815706740e680db28fd010e03680f70182025c0218793025d010e04b807101ba0c2407b8043075214ac05582811ea21e3c1c840ab812e01c40558309024d010e04b830900e202ac021802b021a049427f81fd252e20c44568833118203dc0de819302fe0454080412782960402092c0430056049404b8071008600ac09481930f1e049a0dec78f032f025c097c071024d04a604b807101560c249db867b03bd010e094809700e202ac184804303ba040208ac371022a077a094c1292022025a094c129025e025c03880ab02020db414d412f812e01c40558309286e31a404b804301ee07040de828109fe0c7c0ef8d2d133e12c2094c09700e20a24036847106b1049e7a880dd800a025e3b38127001a23ec07b806d01ba34b422180ab012e00ac12883ab021a4a5c41b888516b208ca093c09703da00ac12883ab012e0f14696802b09fe454c11984132a36001ca2f823b1d2a195cb3040dd80da03dc060cd2d0881025e03680971346037a04bc049078901b604b802b00da0f7409384870595025e0368286812707cc62f406da16a065c03692412a2e037400a801b0126025c924821b201e15f41ca80c100920cd410292ab219608cc2898b00818300047e690b501ee018c11b8283018103760369517000249040cb90b5086a16142bf8721043622dc2248013025e08e406e800700ea0bf409440dd8b0a15fc10d8013216a00042248237050603dc7e680c1875638aa036c197216a03dc015863b009201b4000899f000a41b4a5295d10f2e010c360804127ca3222036c02b009218ec0cb90b503da018c02880c1044a0e54a2094a52ba20a241918e4d045a0f84adf9269207642fc142822f048e07e40f4855700da0372123ce4d2b7e2cec8858c3c845f393402882470432085c2bf801521dd08961118178832f42d43128d6f21ba543c964802b08d6065c1418049044a09bc03142258056012431d90b5000a574402181bb07e60e22111c5b5201e166400a82ce83bb270c0ee4211877209141c3835f06820f1c356958b19bd0186012806109ee4442106c3fb1ff2018a0f0c1e1082503e61eb80f906e5031604e80c481f30c7407c4209812603a20fcc0430475078627f9152834b0bc4104827881bb2afc19b8f471f1e0a6c5f88f82813307848b88f5b01323bec0178d9304363d642c6865103f203dc06e81a51c7a187c4509017049a09a409a828883f33d6c6c98f590ca2026477d804504c23cfa04cc02f0092083471e8f5b07d634046c9924904e6)))) (q (q (ReplayFast.packedGroup 6 0x1cc246830b0092075429680d701821b2422a8007001a1a7c18086151fb101e604a809280e71234185804903aa14b427b80bf0126033406b80d916b207ec440887d10d62024439805d083611c4169862f298e0bfc356849321f2134c1df81d308da068c80a826a80bb060c296809301ae367c28682ff09220f34ab54049891a0c2c27b809301ae03043648423009211642a585490796531ca69404981ae024c06084230c020f3c27b86c907620ebc0ca82971efe430c9a680d90a5612441808b59267e220443184bc808f4cd42a783470e2a00348fa845880230044024402f8876247c5db402d8ba60292012c5cf0715004668980251b260044026807d005a247c076802900ba0eca016c011009a00946c9801d003e00bc10d8581209a04cc02380731aae082c6c780d1013600b4801816502fa089c05d83df0c2a032a012c079009a00446c98707004a017600e801f1b260044023804d00ba01cc068802d0132079c11e9166805b4134008820b0136355c017815701aa00b470a407d809a03d48264079809a00446c9870700fd013603c801f08063934680857f081201f4043845d009a118c2c08d1302ce05c420684ff24de0212026c02f009a09d4b388204810f00bc0ae904d1a26007400f8091009a450413a816d119a081404381a1032a041c0cc4091a09a01e4689840902ce100c00f8e4d02e2103403a8141010b307c048407980f2020a03ec09700f3021400f400d803a1e44082800d068e1e249b7821f04620f4400a808f00f9003600e81052ada081c00690ad21fe1c5407180e712a6030c634807914423a12073c0db2a320f6c17091f481c747cc87f81050f22081c89e81a70389032e05d848d058901c60718070815700049ad404b8152185402540a98096123416840a5828a008a04ac471003d00360068d8f0039003606480a5025a48742a48741001a02540e6846925fa359a04ac01f0e8202942a4800d08a220f439f812d243a10641e480950c8e0674acc80a8812b10e400d820e801b20f405284510312153c22a873f0e82104c025812d243a167435081c90cd2199c9fa809501ce00346de9099164e015c1ae8b08814b0324084812d014a48743a080ef086a34b4055883d1d36032a077c42f012d029634886990212144c1718d2d05b2032c04b8433085a0ce412180a50b76104c01780ee821304242a98741000234ec00e4109825a48746a290750212154a003c0070291043600381428097001c025410b800e043a07fc007052902ee00380ba8047001c0114045800e011203fc00700fd03e600382de81ef001c1c240f1800e3712074c00704cd03960038ec681c7001c1d240df800e158206ec00707450366003839881af001c39d40d3800e30ba066c007071d032e00380d28183001c1c640bf800e0dfa05ec00719ed02d600380d88147001c1ad4097800e1182049c0070975024600383568107001c1a1407b800e0c5a03bc007036d01c6003831280df001c172406d800e285a034c007186d01960038c3480c7001c1594061800e0a4a02fc00717bd014e003824880a3001c120404f800e2fb2021c00717d100fe0038a588077001c52b4033800e30aa018c007187500ae0038be2803f001c41d401d800e033200cd2b90f220c940eb400d81b6167400682d92259003686386a0801701949834007800e002c3c781351ea1002e0058071003a002c141833f216a010c00e800700161e5c32c8637005603dc00681d903c60fba006c00b0086007407b845d000e1e5c32c8639050600ac10580730412081414e400b808603dc00e90b508c6117400685550a3610acaa2800b000e0e5401594c5003e140c0188309003200fc1028275072500c600e801f0a06003402180f7216a118caa28007072a531422e85550a3610ac47d802b006200fc102839304e238ac03d4031803a007c28184e9001a010c07b90b508c655140038395298a11742aa851b0856002c0158171037605a4209805301d209d41f196791c220e1c108834107be42148d8401f801a010c07b801d216a118caa28007072a5314005802b0832103c955807314de15f4378801900d2007401583b711c20ad200cc007072a0c2446e801e801700c4005804301ee007485a846308ba001c1ca800d005655142aa8245006610ac01d8419119601dc039915f1b560f5400c403b801a010c07b801d216a118caa28007072a00c400594c508ba155428d802b048a00942c7843b0c9600ec01f816702da04641028aa317364cf410486d304d209c40d4828f093500fe003801d0056064201dc031001642d4019801d0056010c122800d01ee118caa2830902e205a4078837c8067010c00e80f708ba00342318555085610a4003839500661082018c04301ee007485a846308ba001c006802b0aaa146c01894790c7200ec100841925560534049403b8a060072018c01d0056010c122800d01ee42d423185552a8a19dc00383952cf25314955803f0076051c018403f8d3e59e4021801d01ee42d422e800d08c61554215802b048a19dc0038395255600ec018961906420c1414f915318be104a01dc69f008603dc00e845d000e51041ca8a5529aa06ac041820d082500c602180f7216a118c295800d10da0184012800d0dae2a844e584f710e9007e00e802b06f6120405a400b803a001c1ca84aa800f) (ReplayFast.packedGroup 6 0xc9410c82170afa15fc2c0801707f20ac4006815126cd00a686082290ab64724213810302d20b04014401980120c241058049002601341cf802d0032002c0ac80312b0e04ec199803903ca360c0c7805b274e0fec23180968063002c009820b073e1d6c46e85088017002427f91c904160e7c3ac804d002a442c0a0834f0012012401883fb1a5a002c22f4031896204f200cc02d00120c24acb804909fe006c026855b007a00d40178019010500b6184802d0a06565c08e402d84160e7c3ac80090a06565c34f804d152d00660168176801b4b8ca6a94d301c2543a004c009001a363c001959726de05a400c90b501f900366c79218801313fc00d804d09d2140c05e8009001a00fc02880bb006202841b081b8801b013427f8503001202f41f284e90066123418682a503e20b541628b590d5a0d840c088812aa24c3489a886b1182027c0538003023e04846d194e1027e0aa426a8abf001a02da019c01b0081002600d84e9001200cc051848d0a7a0a4412d81f507021c441b1867b0d5a193a019c61506f207ec24682db07d20b0c33d82dc801302ec29e803b16f621fc456800900a602e4037400996f621fc3ef81fb06f20284243913b035a45e4069803300d2047c032842329c20024027403b80da00ec030871106c64ef2020c04304b100f62aa82352a1e534a016c0132476095a00fc1b11ed5006e002801f00360134194816a8037007c0018207243208644d9857f0b02017c70182210496006c020401f805a007a002c005003d00d672683fb215d00b601a8013007a0ef43b2875d06ce0014016847124f241c4008820e807b009c0088013003a42e40358d3b0eba1afa016c027006a004404780c4800b0074002805d0d9205e4016803d0096015419b8001004e267c80880031c623ada025c05d000a00f400886c902f2009c85a8062807b01743648179007a00140098db300f5001605a801d00b2001400980771b6611c486e8d8f2435001602580050151016600980591b6601da02cc05d0d9200740bc803d807a0156033830900aa0074acb805880ab019c184801100ba1b2403a80b500260154132807314e100b6364802c80eb0cdc0bb80a480e700d404680c480cf0074138806703760ca40b48175000642d490c80fc80cf0074acb8073216a0164035806680e70074acb90b500b242e4033ce1b00cd01ae139906f011a012407980130afe08540e1406780224f92031cf871e4209940b08fba802b0ae400a405d806e0174244848b00a5017e0248cfc800b0044002405d81fe036c054804b003e01dc05a8e4d0022001402c85b301e1001600980050002000c1ba8df880b3004402580b500ab004c6e78b248037055400d81b31e56098c779401b82aa38d41648e1c8027006c00985750026268c04b401b803a082c837857d003e007401a83ed216a004c00d80b1036a0caa00dc459018e247c04595628027004c85a801d003e09dc13a801b011e11541f6803520de0f9c02e857f040e0164057401b803e42d40088cf100be01543ad843f01f2006c0318285239d018e008807880bf007c134801119e2267c457901100020104001815500be0b2408882651c39017e55f80671e550156872801c805f0324085401b9ff2104c086401580ea000a009c015133e006c00e80152432167492482d90026363cb3c92932c9208e200dc01d087e0054854806a802b007c13b801505ce088c07c4015802a085c000801d21ca007400a82170002018c6788e2b0082086c2bf857d00be007c13a875b073a006c1158113239d006e00e8791087e0e7403190b519e208e402a801b1a8a10dc971802f020230b46c2402f805e113c3698a18802b007c13a801d002233c40098015007201cc1ce807926b608e403a858521de0cea03cd4e1003901ce01c801d00d70044a70820b01560e7a014c02901d239c2031c08f006a031a02fc01102d60074103801f04ee009c1cd80ab05f240440d381be80bb484c1f34049a0de00d485c857d119a01241b380eb068a0cac11c834f01121d9413f801e809342e401388cd20de15f401a8011040e062c69d80550eba007c463809c808f0ca40014043891a00fa015c377066d003635783150b9e58e2004c88110d61ac41df846f08da033c3b283828007007400f80930006018c0ff80d700123934238946b00560efc02f94d1030a03940238043001a565c06c8309064a14cc0c38081029d011e03181ff2246124c05d4037a9a20072004d19b0181001e00881ec800712341858003030a001c06d8300800f001c0ea80d70006061406080930846002483481eb232d0026060800703aa024c211800929a60c0a004c00703aa0304049919b0a7a0b4c0e882ee800f035c00181850a0e14d404980fb05fe13ac6d080d900d600dc184832f064e0632001c48d01ae0304364830b09ee01240ea852d00060ebc00383010e1e4cfc00482ff0d5a124c46984bd0e6e219432888c50575002604980d701820f34004876f2729001e364800701260c2c06c8b5910fa21cc02e841b0129001e04980d70182011c00680b28007035c246807300f2000c00683008007000c039848d06161b246348116800701cc0cd848d0092075418584f7017e0304188830f0f021b2400395190d3e0c04387933f1f92194432686150c22182c6c08e6319921aa4001400780f2)) (q (ReplayFast.packedGroup 4 0x5a002c037008a000c00680b502f22d54000831b19ea0092001c01d008e000c002800b000d000e00e802f008a42d401b800f0ee60bac2e7800305d20c547ac400f891a0112001c01d0416004400194e10eb626ea001c01129c2003c0014017856e123a001d6190005003e16b80028003003400e800f0002009c00c801701b6001415b8c69064a33f4907921901be058a00bc019001e001400e8001056e005a00cc01d0036036c00780050736000415b8325243226cc06f801880370074197800f01520004002805701be00aa00bc325065e006c0d7400f8022267c00081390016005c00782b71366007c01081411c220372010c163004202b441a82c91cee08fc6e04021957e08fc73c8edc803f007400082b7064a4d6a000c0010005006e634805e8033000c0b1936f2572075a00bc023091a1dca009c00501ed00361f2800509120112005c01d00130064281820b00120124009804d001a363c1948e2b073e1d64586801f0016056401c8131066600849d38070801700240248019001a0ca4026820b073e1d64586801f1b1e140c27f801b0016156c01e803500e10036281800909fe00343c892b90e36566421e82a6801b430400c85030012012427f801b122e00a4857800d00e2007a006c01b0012012486084ff0032245c01490af0736) (q (ReplayFast.packedGroup 1 0x1c00e800f0ee60114001800505e655b402b803705d60c6c2e788cf05e9002eab78000800b0074002804d0006071c394820b025605cc68c80150b02) (ReplayFast.packedGroup 0 0xa0004ab78002800b007400280130012001a002c0030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34191 : (runProg 6 (evenMask 217) (s34191,get4 s34191 0) p34191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h82 h84 h86 h88 h94 h104 h106 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5113,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1852,Z5614,Z1852,Z1852⟩,⟨(R u113 Z2739 113),(R Z6842 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z5222 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5768 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2984,Z7079,Z2984,Z2984⟩⟩,⟨⟨(R Z401 u104 104),Z4637,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1389,(R Z5325 u86 86),Z1389,Z1389⟩,⟨(R u76 Z2278 76),Z6020,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3118,(R (R Z7434 u34 34) u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),Z4858,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6565 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z7710 u94 94) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3579,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z917,(R Z5141 u106 106),Z917,Z917⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨Z2777,Z6917,Z2777,Z2777⟩⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,⟨Z1265,(R Z5246 u84 84),Z1265,Z1265⟩,⟨(R Z2131 u106 106),Z5793,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3015 u106 106),(R Z7128 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z466,(R Z4771 u84 84),Z466,Z466⟩,⟨(R u76 Z1423 76),(R Z5350 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z7567 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4878,Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5522,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,⟨Z3320,(R (R Z7739 u34 34) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z5162,Z990,Z990⟩,⟨(R u40 Z1928 40),Z5709,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2847 127),Z6979,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1298,(R (R Z5270 u84 84) u106 106),Z1298,Z1298⟩,⟨(R Z2161 u34 34),(R Z5818 u106 106),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u127 Z3061 127),(R Z7322 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4791 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5368 u86 86),Z1490,Z1490⟩,⟨(R u48 Z2362 48),Z6348,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3215,(R Z7634 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z719,Z4903,Z719,Z719⟩,⟨Z1770,Z5549,Z1770,Z1770⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3373,(R (R Z7764 u34 34) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨Z1085,(R (R Z5195 u84 84) u86 86),Z1085,Z1085⟩,⟨(R Z1975 u118 118),Z5746,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2932 49),(R (R Z6999 u34 34) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1330,(R (R Z5295 u84 84) u106 106),Z1330,Z1330⟩,⟨Z2237,(R Z5844 u106 106),Z2237,Z2237⟩,⟨Z3097,(R Z7356 u34 34),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z602 76),Z4824,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1508,(R (R Z5390 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6504 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7665 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5077 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨Z2684,Z6812,Z2684,Z2684⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5118,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1859,Z5630,Z1859,Z1859⟩,⟨(R Z2750 u118 118),(R (R Z6846 u34 34) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5228 u84 84) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5773 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2990,Z7098,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z426 1),Z4756,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z5330 u86 86),Z1394,Z1394⟩,⟨Z2300,(R Z6064 u34 34),Z2300,Z2300⟩,⟨Z3122,(R Z7443 u94 94),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),Z4863,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6588,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7726 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5147,Z941,Z941⟩,⟨Z1905,Z5671,Z1905,Z1905⟩,⟨(R u63 Z2808 63),Z6929,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨Z1274,(R Z5255 u84 84),Z1274,Z1274⟩,⟨Z2137,(R Z5797 u106 106),Z2137,Z2137⟩,⟨(R u63 Z3019 63),(R Z7133 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4775 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1432 76),(R Z5354 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2347,(R Z6164 u118 118),Z2347,Z2347⟩,⟨Z3177,(R Z7585 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4883 u106 106),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6696 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R (R Z7746 u34 34) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5169,Z1025,Z1025⟩,⟨(R u40 Z1938 40),Z5716,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2855,(R Z6983 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z297 u86 86),Z3866,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1307,(R Z5275 u84 84),Z1307,Z1307⟩,⟨Z2193,Z5823,Z2193,Z2193⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4798 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1494 u94 94),(R Z5373 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7640 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5061 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨Z2655,(R Z6769 u34 34),Z2655,Z2655⟩,⟨Z3380,(R (R Z7768 u34 34) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3718,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1129,(R (R Z5199 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2015,Z5753,Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7027,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4045,Z349,Z349⟩,⟨Z1343,(R Z5301 u84 84),Z1343,Z1343⟩,⟨Z2242,(R Z5851 u106 106),Z2242,Z2242⟩,⟨Z3106,(R (R Z7360 u34 34) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z607 76),Z4837,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1512,(R (R Z5397 u86 86) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R Z6524 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7686,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5081 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),Z5585,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2695 u84 84),Z6824,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5128,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1866 u104 104),Z5652,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,Z6873,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5235 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z5780,Z2083,Z2083⟩,⟨Z2998,(R Z7105 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),Z4760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,(R Z5338 u86 86),Z1399,Z1399⟩,⟨(R Z2319 u47 47),(R Z6096 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3128 63),(R Z7448 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4868,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z5481 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),Z6612,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z963,Z5152,Z963,Z963⟩,⟨Z1918,(R Z5690 u106 106),Z1918,Z1918⟩,⟨(R u63 Z2823 63),Z6943,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z271,Z3842,Z271,Z271⟩,⟨(R Z1285 u81 81),(R Z5259 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2143,Z5804,Z2143,Z2143⟩,⟨(R u63 Z3036 63),Z7149,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4782 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1442 u84 84),(R Z5360 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 Z2351 48),(R Z6256 u34 34),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3195,(R Z7589 u34 34),Z3195,Z3195⟩⟩,⟨⟨Z702,(R Z4888 u106 106),Z702,Z702⟩,⟨Z1751,Z5537,Z1751,Z1751⟩,⟨(R u113 Z2622 113),(R Z6712 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7756 u34 34),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5176 u106 106),Z1063,Z1063⟩,⟨Z1955,Z5723,Z1955,Z1955⟩,⟨(R u40 Z2871 40),(R (R Z6990 u94 94) u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u82 Z1316 82),(R Z5282 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2211 u47 47),Z5831,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3085,(R (R Z7343 u34 34) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z556 79),Z4815,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5377 u86 86),Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6456 u34 34),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7644 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5065 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,Z5561,Z1798,Z1798⟩,⟨Z2666,Z6778,Z2666,Z2666⟩,⟨Z3412,Z7843,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,Z3729,Z174,Z174⟩,⟨(R u88 Z1158 88),(R (R Z5203 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),Z5759,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7032 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4273 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,(R Z5310 u84 84),Z1369,Z1369⟩,⟨(R u48 Z2248 48),Z5866,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3110,(R Z7395 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z611 76),Z4847,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1516,(R (R Z5402 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6537 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z7691 u34 34) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5086 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R Z2699 u84 84),(R Z6831 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5136,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1870 u104 104),Z5658,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2773,(R Z6881 u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R Z5239 u84 84),Z1259,Z1259⟩,⟨Z2107,Z5788,Z2107,Z2107⟩,⟨Z3009,(R (R Z7118 u34 34) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),Z4765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z5344 u86 86),Z1407,Z1407⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z7452 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4874,Z669,Z669⟩,⟨(R u88 Z1649 88),Z5510,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6628,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R Z3316 u112 112),(R Z7735 u34 34),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3619,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),Z5157,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1923,Z5701,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6969 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z277,Z3848,Z277,Z277⟩,⟨Z1291,(R Z5266 u84 84),Z1291,Z1291⟩,⟨Z2152,Z5814,Z2152,Z2152⟩,⟨(R u127 Z3050 127),(R Z7296 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4787 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1454,(R Z5364 u86 86),Z1454,Z1454⟩,⟨Z2358,Z6328,Z2358,Z2358⟩,⟨Z3200,(R Z7594 u34 34),Z3200,Z3200⟩⟩,⟨⟨Z710,Z4895,Z710,Z710⟩,⟨Z1761,Z5543,Z1761,Z1761⟩,⟨(R u113 Z2633 113),(R Z6720 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R Z7760 u34 34),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5191,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5730,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6995 u34 34),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1323 82),(R Z5289 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2219,(R Z5838 u106 106),Z2219,Z2219⟩,⟨Z3092,(R Z7350 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z595 76),(R Z4819 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1504,(R Z5382 u86 86),Z1504,Z1504⟩,⟨(R Z2399 u106 106),Z6480,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7649 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5072 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5569 u106 106),Z1809,Z1809⟩,⟨Z2671,Z6785,Z2671,Z2671⟩,⟨Z3418,(R Z7851 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3741,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1165 88),(R Z5208 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2033 40),Z5763,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2968,(R Z7057 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z385 88),(R Z4311 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1376,(R Z5316 u86 86),Z1376,Z1376⟩,⟨(R u48 Z2259 48),Z5942,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3114,(R Z7423 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z615 76),Z4851,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1520,(R Z5409 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2519 49),(R Z6556 u34 34),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7695 u34 34) u94 94) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5104,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1838,Z5606,Z1838,Z1838⟩,⟨(R u49 Z2706 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5114,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨(R u113 Z2743 113),(R Z6843 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3761,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1217 88),(R Z5223 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5769 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2987,Z7095,Z2987,Z2987⟩⟩,⟨⟨Z406,(R Z4751 u84 84),Z406,Z406⟩,⟨Z1390,(R Z5327 u86 86),Z1390,Z1390⟩,⟨(R u76 Z2288 76),Z6028,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3119,(R Z7435 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),Z4859,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5424 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6568 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7719 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨Z922,Z5142,Z922,Z922⟩,⟨Z1899,(R Z5665 u106 106),Z1899,Z1899⟩,⟨Z2778,Z6920,Z2778,Z2778⟩⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,⟨Z1267,(R Z5247 u84 84),Z1267,Z1267⟩,⟨(R Z2133 u106 106),Z5794,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R Z7129 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z478,(R Z4772 u84 84),Z478,Z478⟩,⟨Z1424,(R Z5351 u86 86),Z1424,Z1424⟩,⟨Z2343,Z6152,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z7577,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4880,Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6680,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3321,(R Z7740 u34 34),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z5163,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1932,(R Z5710 u106 106),Z1932,Z1932⟩,⟨(R u127 Z2849 127),(R Z6980 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1300,(R Z5271 u84 84),Z1300,Z1300⟩,⟨(R Z2162 u34 34),(R Z5820 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u127 Z3062 127),Z7329,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4792 u86 86) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1491,(R Z5370 u86 86),Z1491,Z1491⟩,⟨(R u48 Z2363 48),(R Z6412 u34 34),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3224 u118 118),(R Z7635 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5057 u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1782,Z5550,Z1782,Z1782⟩,⟨Z2647,(R Z6738 u34 34),Z2647,Z2647⟩,⟨Z3375,(R Z7765 u34 34),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1086,(R (R Z5196 u84 84) u86 86),Z1086,Z1086⟩,⟨(R (R Z1976 u104 104) u118 118),Z5750,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z7000 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u82 Z1334 82),(R (R Z5296 u84 84) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2238,(R Z5845 u106 106),Z2238,Z2238⟩,⟨Z3099,(R Z7357 u34 34),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z604 76),Z4825,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1509,(R Z5394 u86 86),Z1509,Z1509⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6512 u94 94),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3253 127),Z7679,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5078 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5578,Z1817,Z1817⟩,⟨Z2685,Z6817,Z2685,Z2685⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5120 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1860,(R Z5635 u106 106),Z1860,Z1860⟩,⟨Z2755,(R Z6847 u34 34),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5232 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5776,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2991,Z7102,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),Z4757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5333 u86 86) u106 106),Z1395,Z1395⟩,⟨(R Z2316 u47 47),Z6080,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3123,(R Z7444 u34 34),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),Z4865,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5464,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6592,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7727 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,Z5148,Z960,Z960⟩,⟨Z1906,Z5677,Z1906,Z1906⟩,⟨(R u63 Z2811 63),Z6934,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z268,Z3817,Z268,Z268⟩,⟨Z1280,(R Z5256 u84 84),Z1280,Z1280⟩,⟨Z2139,(R Z5799 u106 106),Z2139,Z2139⟩,⟨(R u63 Z3023 63),(R Z7134 u34 34),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z484,(R Z4776 u84 84),Z484,Z484⟩,⟨Z1433,(R Z5355 u86 86),Z1433,Z1433⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3182,(R (R Z7586 u94 94) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z695,(R Z4884 u106 106),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6700,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z7747 u34 34),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z5172 u106 106),Z1031,Z1031⟩,⟨(R u40 Z1939 40),Z5717,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2859,(R Z6987 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z298 u86 86),Z3868,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1310 u18 18),(R Z5276 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2203,Z5825,Z2203,Z2203⟩,⟨Z3073,Z7340,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z550 79),Z4799,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u94 94),(R Z5374 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2383,(R Z6444 u118 118),Z2383,Z2383⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7641 u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5062 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨Z2656,Z6774,Z2656,Z2656⟩,⟨Z3392,Z7788,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3719,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1153 u24 24),(R (R Z5200 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,(R Z5754 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z7028,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,(R (R Z4191 u84 84) u86 86),Z353,Z353⟩,⟨Z1363,(R Z5304 u84 84),Z1363,Z1363⟩,⟨(R u48 Z2243 48),(R Z5852 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,(R Z7361 u34 34),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z608 76),Z4838,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1513,(R (R Z5398 u86 86) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7687 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5082 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),Z5586,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2696 u84 84),(R Z6827 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5129,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1867 u104 104),Z5653,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2767,Z6874,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5236 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2084,Z5781,Z2084,Z2084⟩,⟨Z3002,(R Z7107 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5339 u86 86),Z1401,Z1401⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z7449 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4869 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z5488 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6616,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z7731 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5154,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1919,(R Z5692 u106 106),Z1919,Z1919⟩,⟨(R u63 Z2824 63),Z6945,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z272,Z3843,Z272,Z272⟩,⟨(R Z1286 u81 81),(R Z5260 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2146,Z5805,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z491,(R Z4783 u84 84),Z491,Z491⟩,⟨Z1447,(R Z5361 u86 86),Z1447,Z1447⟩,⟨(R u48 Z2352 48),Z6280,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3196,(R Z7591 u34 34),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4891,Z704,Z704⟩,⟨Z1757,Z5540,Z1757,Z1757⟩,⟨(R u113 Z2623 113),Z6715,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R (R Z7757 u34 34) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R Z5177 u106 106),Z1065,Z1065⟩,⟨Z1957,Z5724,Z1957,Z1957⟩,⟨(R u40 Z2873 40),(R Z6991 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1317,(R Z5283 u84 84),Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z5835,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3086,(R Z7344 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),Z4816,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R Z5379 u86 86),Z1501,Z1501⟩,⟨(R (R Z2396 u106 106) u112 112),Z6460,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7646 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5066 u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,Z5563,Z1799,Z1799⟩,⟨Z2667,(R Z6782 u94 94),Z2667,Z2667⟩,⟨Z3413,(R Z7846 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3733,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1159 88),(R (R Z5205 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),Z5760,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z7035,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4301 u86 86),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1370,(R Z5311 u84 84),Z1370,Z1370⟩,⟨Z2250,Z5867,Z2250,Z2250⟩,⟨Z3111,(R Z7412 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z612 76),Z4848,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1517,(R Z5405 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2516 49),(R Z6540 u34 34),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3261 127),(R (R Z7692 u34 34) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5087 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),Z5599,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,(R Z6834 u94 94),Z2700,Z2700⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5137,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨Z2774,Z6882,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3795,Z244,Z244⟩,⟨Z1260,(R (R Z5240 u84 84) u106 106),Z1260,Z1260⟩,⟨Z2108,(R Z5789 u106 106),Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R Z7123 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4766,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5345 u86 86) u106 106),Z1409,Z1409⟩,⟨Z2330,(R Z6132 u34 34),Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z7480,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4875,Z671,Z671⟩,⟨(R u88 Z1650 88),Z5511,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),Z6656,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R Z7736 u34 34),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,(R Z5158 u106 106),Z978,Z978⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨(R u127 Z2840 127),(R Z6971 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z282,Z3849,Z282,Z282⟩,⟨Z1292,(R Z5267 u84 84),Z1292,Z1292⟩,⟨Z2155,Z5815,Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R Z7297 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z502,(R Z4788 u86 86),Z502,Z502⟩,⟨Z1455,(R Z5365 u86 86),Z1455,Z1455⟩,⟨(R u48 Z2359 48),Z6336,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3201,(R (R Z7595 u34 34) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z712,Z4897,Z712,Z712⟩,⟨(R Z1762 u106 106),(R Z5544 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),(R Z6721 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R Z7761 u34 34) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,⟨(R (R Z1074 u81 81) u86 86),Z5192,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1972 u104 104),(R Z5735 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2912,(R Z6996 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,(R Z5290 u84 84),Z1324,Z1324⟩,⟨Z2223,(R Z5840 u106 106),Z2223,Z2223⟩,⟨Z3094,(R (R Z7351 u94 94) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z599 76),Z4820,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1505,(R (R Z5383 u86 86) u106 106),Z1505,Z1505⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6488 u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R (R Z7650 u34 34) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5074 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5570 u106 106),Z1812,Z1812⟩,⟨Z2678,Z6788,Z2678,Z2678⟩,⟨Z3420,(R Z7852 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3756,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1171,(R Z5212 u84 84),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5765,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2977,(R Z7058 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u88 Z391 88),Z4416,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,(R Z5317 u86 86),Z1381,Z1381⟩,⟨(R Z2266 u12 12),Z5960,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3115,(R Z7424 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z616 76),(R Z4852 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1525,(R Z5411 u86 86),Z1525,Z1525⟩,⟨(R u49 Z2524 49),(R Z6557 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7696 u34 34) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5105,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1846,Z5607,Z1846,Z1846⟩,⟨(R u49 Z2707 49),(R Z6838 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z5116,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,(R Z5618 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2744 113),(R Z6844 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z5224 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5771 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2988,(R Z7096 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),(R Z4752 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5328 u86 86),Z1392,Z1392⟩,⟨(R (R Z2289 u106 106) u112 112),Z6032,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3120,(R Z7439 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),Z4860,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5429,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6580,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7724 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,Z5145,Z925,Z925⟩,⟨Z1900,Z5669,Z1900,Z1900⟩,⟨Z2779,(R Z6921 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1268,(R Z5248 u84 84),Z1268,Z1268⟩,⟨(R Z2134 u106 106),Z5795,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3017 u106 106),(R Z7131 u34 34),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4773 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5352 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z7578 u34 34) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z692,Z4881,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5530,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z6688,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,(R Z7743 u34 34),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5164,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1933,Z5714,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6981,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3863,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1301,(R Z5272 u84 84),Z1301,Z1301⟩,⟨Z2189,(R Z5821 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7332 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4796 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z5371 u86 86),Z1492,Z1492⟩,⟨(R u48 Z2364 48),Z6428,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7638 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5059 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1783,(R Z5552 u106 106),Z1783,Z1783⟩,⟨Z2652,Z6764,Z2652,Z2652⟩,⟨Z3376,(R (R Z7766 u34 34) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3713,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1096,(R (R Z5197 u84 84) u86 86),Z1096,Z1096⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z7008,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3993,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1337 u94 94),(R (R Z5297 u84 84) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z5846 u106 106),Z2240,Z2240⟩,⟨Z3100,(R Z7358 u34 34),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z605 76),Z4827,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1510,(R Z5395 u86 86),Z1510,Z1510⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6518 u94 94),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3254 127),(R Z7680 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5079 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨Z2687,(R Z6818 u94 94),Z2687,Z2687⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z5125,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1864,(R Z5636 u106 106),Z1864,Z1864⟩,⟨Z2756,Z6851,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5233 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5777,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2992,Z7103,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z4758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1396,(R Z5334 u86 86),Z1396,Z1396⟩,⟨(R Z2317 u47 47),Z6088,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3124,(R Z7445 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4866,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5466 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z5149,Z961,Z961⟩,⟨Z1911,Z5679,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6936 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨(R Z1282 u81 81),(R Z5257 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2140,(R Z5800 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3024 63),(R (R Z7135 u34 34) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4777 u84 84) u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1436 76),(R (R Z5356 u86 86) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 Z2349 48),Z6246,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3188,(R Z7587 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z696,(R Z4886 u106 106),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2619,(R Z6704 u118 118),Z2619,Z2619⟩,⟨Z3327,(R Z7754 u34 34),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1046,(R Z5173 u106 106),Z1046,Z1046⟩,⟨(R u40 Z1940 40),(R Z5718 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2862 40),(R Z6988 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z299 u86 86),Z3873,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1313 u18 18),(R Z5277 u84 84),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2204,Z5826,Z2204,Z2204⟩,⟨Z3074,(R Z7341 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z551 79),(R Z4806 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u94 94),(R (R Z5375 u86 86) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2384,Z6448,Z2384,Z2384⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7642 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5063 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,(R Z5559 u106 106),Z1796,Z1796⟩,⟨Z2664,Z6776,Z2664,Z2664⟩,⟨Z3395,(R Z7794 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3722,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1154 u24 24),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2024 u104 104),Z5756,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7029 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4241 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1364,(R Z5305 u84 84),Z1364,Z1364⟩,⟨Z2245,Z5854,Z2245,Z2245⟩,⟨Z3108,Z7389,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z609 76),(R Z4842 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1514,(R (R Z5400 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2512 49),(R Z6532 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3258 127),(R (R Z7688 u34 34) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5083 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,Z5595,Z1826,Z1826⟩,⟨(R Z2697 u84 84),(R (R Z6829 u34 34) u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z910 82),(R Z5131 u106 106),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1868,Z5654,Z1868,Z1868⟩,⟨Z2768,Z6875,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3789,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5237 u84 84),Z1235,Z1235⟩,⟨Z2095,Z5786,Z2095,Z2095⟩,⟨Z3004,(R Z7108 u34 34),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z447 65),Z4762,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5341 u86 86),Z1403,Z1403⟩,⟨Z2327,Z6108,Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7450 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4871,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5492 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),Z6620,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3617,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z965 u81 81) u84 84),Z5155,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1920,Z5695,Z1920,Z1920⟩,⟨(R u63 Z2826 63),(R Z6960 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z273,Z3845,Z273,Z273⟩,⟨(R Z1287 u81 81),(R (R Z5261 u84 84) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2148,Z5808,Z2148,Z2148⟩,⟨(R u127 Z3045 127),Z7164,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4785 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1452,(R Z5362 u86 86),Z1452,Z1452⟩,⟨Z2354,Z6304,Z2354,Z2354⟩,⟨Z3197,(R Z7592 u34 34),Z3197,Z3197⟩⟩,⟨⟨Z706,Z4892,Z706,Z706⟩,⟨(R Z1759 u106 106),Z5541,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2624 113),Z6716,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,(R Z7758 u34 34),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5186,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1959,(R Z5725 u106 106),Z1959,Z1959⟩,⟨(R u88 Z2892 88),(R Z6992 u34 34),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R Z5284 u84 84),Z1318,Z1318⟩,⟨(R Z2214 u47 47),Z5836,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,(R Z7348 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z593 76),Z4817,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1502,(R Z5380 u86 86),Z1502,Z1502⟩,⟨(R (R Z2397 u106 106) u112 112),Z6464,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7647 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z5070 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1801,Z5564,Z1801,Z1801⟩,⟨Z2668,(R Z6783 u34 34),Z2668,Z2668⟩,⟨Z3415,Z7847,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3735,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1161 88),(R (R Z5206 u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,(R Z5761 u106 106),Z2029,Z2029⟩,⟨Z2961,(R Z7036 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),(R Z4303 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R Z5312 u84 84),Z1371,Z1371⟩,⟨(R u48 Z2253 48),Z5868,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3112,(R Z7413 u34 34),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z613 76),Z4849,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1518,(R Z5406 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2517 49),(R Z6548 u34 34),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3263 127),(R (R Z7693 u34 34) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5093,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),Z5600,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2701 49),(R Z6835 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5138,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1887,Z5661,Z1887,Z1887⟩,⟨Z2775,Z6888,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1262,(R Z5244 u84 84),Z1262,Z1262⟩,⟨Z2122,Z5790,Z2122,Z2122⟩,⟨Z3013,(R (R Z7126 u94 94) u118 118),Z3013,Z3013⟩⟩,⟨⟨Z455,Z4767,Z455,Z455⟩,⟨Z1412,(R Z5346 u86 86),Z1412,Z1412⟩,⟨Z2339,Z6136,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7481 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,(R Z4876 u106 106),Z688,Z688⟩,⟨(R u88 Z1652 88),Z5519,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6660,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3318,(R Z7737 u34 34),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3642,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z979,Z5159,Z979,Z979⟩,⟨(R u40 Z1926 40),Z5707,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2841 127),(R Z6972 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨Z1294,(R Z5268 u84 84),Z1294,Z1294⟩,⟨(R Z2157 u34 34),Z5816,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u127 Z3056 127),Z7304,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4789 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,(R (R Z5366 u86 86) u106 106),Z1470,Z1470⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3203,(R Z7596 u34 34),Z3203,Z3203⟩⟩,⟨⟨Z715,Z4901,Z715,Z715⟩,⟨(R Z1763 u106 106),Z5545,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2635 113),Z6726,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3363,(R Z7762 u34 34),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨(R Z1075 u81 81),(R (R Z5193 u84 84) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5736 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6997 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z1328 82),(R Z5291 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2224,(R Z5841 u106 106),Z2224,Z2224⟩,⟨Z3095,(R Z7352 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z600 76),Z4821,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1506,(R Z5387 u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7651 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5075 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,(R Z5571 u106 106),Z1813,Z1813⟩,⟨Z2679,Z6790,Z2679,Z2679⟩,Z3451⟩⟩,⟨⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1174,(R (R Z5215 u84 84) u106 106),Z1174,Z1174⟩,⟨(R u40 Z2036 40),Z5766,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2978,(R Z7072 u34 34),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z393 88),Z4557,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1382,(R (R Z5320 u86 86) u106 106),Z1382,Z1382⟩,⟨Z2276,(R Z5992 u34 34),Z2276,Z2276⟩,⟨Z3116,Z7429,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z617 76),Z4856,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1526,(R Z5415 u86 86),Z1526,Z1526⟩,⟨(R u113 Z2525 113),(R Z6560 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7702 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z766 15),Z5106,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,Z5608,Z1847,Z1847⟩,⟨(R u49 Z2719 49),(R Z6839 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z5117,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,Z5623,Z1858,Z1858⟩,⟨(R u113 Z2745 113),(R Z6845 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z218,Z3763,Z218,Z218⟩,⟨(R u88 Z1228 88),(R Z5225 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2989,(R Z7097 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4754,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5329 u86 86),Z1393,Z1393⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3121,(R Z7441 u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6584,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7725 u94 94) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z5146,Z940,Z940⟩,⟨Z1901,Z5670,Z1901,Z1901⟩,⟨Z2806,(R Z6922 u34 34),Z2806,Z2806⟩⟩,⟨⟨Z264,Z3814,Z264,Z264⟩,⟨Z1273,(R (R Z5251 u84 84) u106 106),Z1273,Z1273⟩,⟨Z2135,(R Z5796 u106 106),Z2135,Z2135⟩,⟨Z3018,(R Z7132 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R Z482 u12 12),(R Z4774 u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5353 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨Z3175,(R Z7584 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z693,Z4882,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5531,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6692,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R Z7745 u34 34),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5165 u106 106),Z1023,Z1023⟩,⟨Z1934,Z5715,Z1934,Z1934⟩,⟨(R u127 Z2852 127),(R (R Z6982 u34 34) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3864,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1304,(R Z5274 u84 84),Z1304,Z1304⟩,⟨Z2191,(R Z5822 u106 106),Z2191,Z2191⟩,⟨Z3068,(R Z7333 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4797 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,(R Z5372 u86 86),Z1493,Z1493⟩,⟨Z2367,Z6436,Z2367,Z2367⟩,⟨(R Z3226 u94 94),(R Z7639 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R Z5060 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1785,Z5556,Z1785,Z1785⟩,⟨Z2654,(R Z6768 u94 94),Z2654,Z2654⟩,⟨Z3378,(R Z7767 u34 34),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3716,Z164,Z164⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5198 u84 84) u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z1978 40),Z5752,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),Z7015,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3995,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z5300 u84 84),Z1341,Z1341⟩,⟨Z2241,(R Z5850 u106 106),Z2241,Z2241⟩,⟨Z3105,(R Z7359 u34 34),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z606 76),Z4836,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1511,(R Z5396 u86 86),Z1511,Z1511⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6520 u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7685 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5080 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1823 40),Z5584,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2690,(R Z6819 u34 34),Z2690,Z2690⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3557,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1865 u104 104),(R Z5637 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2757,(R Z6854 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5234 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2053 40),Z5778,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2995,Z7104,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),Z4759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z5337 u86 86),Z1398,Z1398⟩,⟨(R Z2318 u47 47),Z6092,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3127 63),(R Z7447 u34 34),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4867,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5474 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6608,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7729 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3614,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z962,(R Z5150 u106 106),Z962,Z962⟩,⟨Z1912,Z5684,Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6941,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨(R Z1283 u81 81),(R Z5258 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2142,(R Z5801 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3025 63),(R Z7136 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4781 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),(R Z5358 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2350 48),(R Z6254 u34 34),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3194,(R Z7588 u34 34),Z3194,Z3194⟩⟩,⟨⟨Z697,(R Z4887 u106 106),Z697,Z697⟩,⟨Z1750,Z5536,Z1750,Z1750⟩,⟨(R u113 Z2621 113),Z6708,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7755 u34 34),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,(R Z5175 u106 106),Z1048,Z1048⟩,⟨Z1944,Z5722,Z1944,Z1944⟩,⟨(R u40 Z2865 40),(R Z6989 u94 94),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R Z1314 u18 18),(R (R Z5278 u84 84) u106 106),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2210 u47 47),Z5829,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3082,Z7342,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z555 79),Z4814,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u94 94),(R Z5376 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2394,(R Z6452 u94 94),Z2394,Z2394⟩,⟨(R u63 Z3232 63),(R Z7643 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5064 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5560,Z1797,Z1797⟩,⟨Z2665,(R Z6777 u118 118),Z2665,Z2665⟩,⟨Z3397,Z7833,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3726,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),(R (R Z5202 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2025 u104 104),Z5758,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z7030,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,(R Z4243 u84 84),Z364,Z364⟩,⟨Z1366,(R Z5306 u84 84),Z1366,Z1366⟩,⟨(R u48 Z2247 48),Z5860,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,Z7391,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z610 76),Z4846,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1515,(R (R Z5401 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2514 49),(R Z6536 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R Z7689 u34 34) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5085 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1827,Z5597,Z1827,Z1827⟩,⟨(R Z2698 u84 84),(R Z6830 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5135,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1869 u104 104),(R Z5656 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2769,(R Z6876 u118 118),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,(R Z5238 u84 84),Z1236,Z1236⟩,⟨Z2102,Z5787,Z2102,Z2102⟩,⟨Z3006,Z7117,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z4763,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R Z5342 u86 86),Z1405,Z1405⟩,⟨Z2328,Z6112,Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R (R Z7451 u34 34) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4873,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5493 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6624 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3299 127),(R Z7733 u34 34),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5156,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1922,Z5699,Z1922,Z1922⟩,⟨(R u127 Z2834 127),(R Z6961 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3847,Z275,Z275⟩,⟨Z1288,(R Z5265 u84 84),Z1288,Z1288⟩,⟨Z2149,Z5810,Z2149,Z2149⟩,⟨(R u127 Z3049 127),(R Z7170 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4786 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1453,(R Z5363 u86 86),Z1453,Z1453⟩,⟨Z2355,(R Z6312 u34 34),Z2355,Z2355⟩,⟨Z3198,(R Z7593 u34 34),Z3198,Z3198⟩⟩,⟨⟨Z708,Z4893,Z708,Z708⟩,⟨(R Z1760 u106 106),Z5542,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2632 113),Z6719,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R Z7759 u34 34),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5190,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1968,Z5729,Z1968,Z1968⟩,⟨(R u88 Z2903 88),(R Z6993 u34 34),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1322 82),(R (R Z5285 u84 84) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2217,Z5837,Z2217,Z2217⟩,⟨Z3091,(R Z7349 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z594 76),Z4818,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1503,(R Z5381 u86 86),Z1503,Z1503⟩,⟨(R Z2398 u112 112),Z6472,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7648 u34 34),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5071 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,(R Z5566 u106 106),Z1808,Z1808⟩,⟨Z2670,Z6784,Z2670,Z2670⟩,⟨Z3417,(R Z7848 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3739,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1162 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5762,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2965,Z7055,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),(R Z4309 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1375,(R Z5313 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z5872,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3113,(R Z7421 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z614 76),Z4850,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1519,(R Z5407 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6552 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z7694 u34 34) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z5095 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1837 40),(R Z5601 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2705 49),(R Z6836 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5139,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1892,Z5662,Z1892,Z1892⟩,⟨Z2776,(R Z6891 u34 34),Z2776,Z2776⟩⟩,⟨⟨Z255,Z3799,Z255,Z255⟩,⟨Z1264,(R Z5245 u84 84),Z1264,Z1264⟩,⟨(R Z2130 u106 106),Z5791,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3014 u106 106),(R Z7127 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z459,(R (R Z4768 u84 84) u86 86),Z459,Z459⟩,⟨Z1421,(R Z5349 u86 86),Z1421,Z1421⟩,⟨Z2341,Z6140,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R Z7488 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4877,Z689,Z689⟩,⟨(R Z1655 u94 94),Z5521,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6664,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3319,(R Z7738 u34 34),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z980,Z5160,Z980,Z980⟩,⟨(R u40 Z1927 40),Z5708,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2846 127),Z6977,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z286,Z3858,Z286,Z286⟩,⟨Z1295,(R Z5269 u84 84),Z1295,Z1295⟩,⟨Z2159,(R Z5817 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3057 127),(R Z7321 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4790 u86 86),Z512,Z512⟩,⟨Z1471,(R Z5367 u86 86),Z1471,Z1471⟩,⟨(R u48 Z2361 48),(R Z6344 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3209,(R (R Z7633 u34 34) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),Z4902,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,(R Z7763 u34 34),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3706,Z147,Z147⟩,⟨Z1084,(R (R Z5194 u84 84) u86 86),Z1084,Z1084⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5737 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R Z6998 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 Z1329 82),(R (R Z5292 u84 84) u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2236,(R Z5842 u106 106),Z2236,Z2236⟩,⟨Z3096,(R Z7354 u34 34),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z601 76),Z4823,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1507,(R Z5389 u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6496 u34 34) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7658 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5076 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5574,Z1814,Z1814⟩,⟨Z2681,(R Z6808 u34 34),Z2681,Z2681⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z5220 u84 84),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5767,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2981,Z7074,Z2981,Z2981⟩⟩,⟨⟨(R u88 Z396 88),Z4615,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,(R Z5324 u86 86),Z1388,Z1388⟩,⟨(R u76 Z2277 76),Z6008,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3117,(R Z7432 u118 118),Z3117,Z3117⟩⟩,⟨⟨Z618,Z4857,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6564 u34 34) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z7703 u94 94) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5112,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1848,(R Z5610 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R Z6840 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34191 ok34191)
