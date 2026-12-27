import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s37309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 129754989428772) (lf 57349)) (node (lf 1269911) (lf 963880282359513160) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 8855364995867386429492) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1099000918181838922) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3539321) (lf 8117450191423830261802) (lf 11476770955)) (node (lf 59926403964965) (lf 7379481334988652527632) (lf 59926403964965) (lf 59926403964965)) (node (lf 647241) (lf 14966128703) (lf 647241) (lf 647241)) (node (lf 7986667575) (lf 882798990016725000) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 129754989428824) (lf 12013707411)) (node (lf 1098981675319574676) (lf 7896107267041817853976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426767385) (lf 105015978131476) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056879) (lf 103363488546828) (lf 1056879) (lf 1056879))) (node (node (lf 87971199107220) (lf 963865988708352046) (lf 87971199107220) (lf 87971199107220)) (node (lf 1135011022429913244) (lf 837768490630152236) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315693637) (lf 122608164356138) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 1062930883167961108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3211601) (lf 134148203937828) (lf 1335431)) (node (lf 270361) (lf 981897979403911246) (lf 270361) (lf 270361)) (node (lf 57730333745161) (lf 8855301948771138011194) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211053) (lf 120959097700444) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652997286160605194) (lf 10939293740) (lf 103366039240754) (lf 9887652997286160605194)) (node (lf 16040452239) (lf 9150449830861283524624) (lf 16040452239) (lf 16040452239)) (node (lf 16309215443) (lf 122608700391432) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710259417176) (lf 107764756545544) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10182836929063844724740) (lf 878307490923020316) (lf 1098986069003272260) (lf 10182836929063844724740)) (node (lf 12953510041) (lf 9298239960631389061144) (lf 12953510041) (lf 12953510041)) (node (lf 1810525) (lf 12818104356) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7231889365801174908940) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 1116999922052169780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581245) (lf 981890277923356716) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 1004413779524010034) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 909830488754569236) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1062947375842476070) (lf 4630814725)) (node (lf 29140078338053) (lf 1135039058432458864) (lf 29140078338053) (lf 29140078338053)) (node (lf 13893197963) (lf 9150512907644345892928) (lf 13893197963) (lf 13893197963)) (node (lf 16846332147) (lf 76971719622664) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 9002956961756329164850) (lf 3154239495)) (node (lf 63225610018867) (lf 9150666003643397701648) (lf 63225610018867) (lf 63225610018867)) (node (lf 134155184259268) (lf 105012755988492) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315707) (lf 108857557303304) (lf 16846315707) (lf 16846315707))) (node (node (lf 6641530511650192507012) (lf 1135014318951071772) (lf 1062964968028831826) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 7379517370382741323804) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 122610311200804) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 103363489103884) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940559313576148996) (lf 1135026961187029036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 14966816856) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 1062930883168370708) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 120953259130918) (lf 9739988966106397196292)) (node (lf 1400875) (lf 702640709660016656) (lf 1400875) (lf 1400875)) (node (lf 129755929673868) (lf 9150566955237920948296) (lf 129755929673868) (lf 129755929673868)) (node (lf 139104933028083) (lf 93461307228168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 1062957276816310340) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 7379481339386699038744) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419557713690646) (lf 990896930777956364) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304224719085) (lf 129749620686856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 119857706909740) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 9150512887853136592924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 111063492804646) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 9003074034455920082956) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 927847087293972544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113812943986823) (lf 9150666020136072118318) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 122608700686404) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 882798990016725028) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 107759119400996) (lf 90119)) (node (lf 1237135) (lf 981894675969933379) (lf 1237135) (lf 1237135)) (node (lf 57730333745223) (lf 9150566944242804670516) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 115461539561554) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3391869) (lf 990885382684606506) (lf 13624369291)) (node (lf 1351139264859291684) (lf 9150368766067990708240) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 925769) (lf 122605478772744) (lf 925769) (lf 925769)) (node (lf 16577880279) (lf 93465468026888) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1080953530968047640) (lf 1098999267974873180) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 9298059816646293913624) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 67626072694859) (lf 1004411578487455764) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 76972793561100) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 1116999921649516590) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 837769590141796396) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 122606955724842) (lf 6778560549) (lf 6778560549)) (node (lf 3326231) (lf 765693306419363860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3277139) (lf 134148204068900) (lf 1597587)) (node (lf 10805813401) (lf 1135020366734786638) (lf 10805813401) (lf 10805813401)) (node (lf 1646790) (lf 8855337977568157040698) (lf 1646790) (lf 1646790)) (node (lf 13577380161132323242088) (lf 129755190755432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 113260637044803) (lf 7748515314347014651954) (lf 9731940491)) (node (lf 1433745) (lf 8855337954478412857360) (lf 1433745) (lf 1433745)) (node (lf 133605092909203) (lf 12818513928) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477940) (lf 12617187336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10268876947) (lf 900827138327379996) (lf 9003074065242245660740) (lf 10268876947)) (node (lf 16711606425) (lf 927827290380140572) (lf 16711606425) (lf 16711606425)) (node (lf 8389369885) (lf 105015306240036) (lf 8389369885) (lf 8389369885)) (node (lf 9445859000902036996286) (lf 9002776796880513089548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521685) (lf 878304194132918326) (lf 51129505521685) (lf 51129505521685)) (node (lf 565315) (lf 927851479636181036) (lf 565315) (lf 565315)) (node (lf 135255904018630) (lf 1004423675128807474) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522847) (lf 103364025974804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 107762072780933) (lf 3539297) (lf 12617187366) (lf 107762072780933)) (node (lf 10773348927599370608674) (lf 684626311150501904) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14832722117) (lf 9150666030031676768320) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 1098955282677071880) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 900809545336029200) (lf 1098976173398622258) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 7895909108658213191704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269451923604) (lf 860280996711710732) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9298289549712696230074) (lf 111056580591624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 98960543219756) (lf 129749620686936) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 7379562406379015110684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585337443753328672) (lf 129757338239012) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249018049) (lf 882782499758440460) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682645) (lf 900827140340645946) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490495621) (lf 9150395804158429397038) (lf 13490495621) (lf 13490495621)) (node (lf 16846266603) (lf 14966816872) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 1062930883168501780) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143287027277830) (lf 3260781) (lf 1099008059235991590) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 8043483056850111528976) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 16980582645) (lf 108856349065224) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 107212584615960) (lf 990900782289879110) (lf 1204243)) (node (lf 1387172460461703204) (lf 7896017195049270280216) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999917328870719638) (lf 1062954524816015372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 666609713215078412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1253401) (lf 136352529055788) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 8855419025868775440412) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 12818513958) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 81369766330388) (lf 3227913) (lf 3227913))) (node (node (lf 270351) (lf 981890282822516800) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 7379562419573154644020) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429734148749317144620) (lf 1099000917779185732) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 1098971775351734308) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 108858631045156) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1080973869248479299) (lf 1826959) (lf 1826959)) (node (lf 7047028805) (lf 7379562420672666271798) (lf 7047028805) (lf 7047028805)) (node (lf 16040943823) (lf 120959097602136) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3539325) (lf 990885383489945642) (lf 15944059559947)) (node (lf 25841409253391) (lf 8855247882485865283600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271052682723344) (lf 14965587976) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577650871) (lf 882803388063301640) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1134996726496591896) (lf 891820484265033796) (lf 1220629)) (node (lf 16577388723) (lf 9298086838244058185752) (lf 16577388723) (lf 16577388723)) (node (lf 12765696388745191309338) (lf 122605479329812) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105583) (lf 801717702841647116) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 900818892459933748) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1080963973643681836) (lf 1564859) (lf 1564859)) (node (lf 134156258156740) (lf 1062972119015325738) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522841) (lf 9002776801278559600660) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 93464394285094) (lf 1409359877)) (node (lf 864779649611399312) (lf 1117010368419266646) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 50033081278475) (lf 7600959383852160712768) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 1099008064269221996) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 878285499884830736) (lf 9002893911361545863218) (lf 10537279629)) (node (lf 1581201) (lf 8043708236831480463376) (lf 1581201) (lf 1581201)) (node (lf 14832787605) (lf 12818645000) (lf 14832787605) (lf 14832787605)) (node (lf 8255332411) (lf 134153036005384) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 108858631192646) (lf 86321931657349)) (node (lf 1482905) (lf 1116978477548273692) (lf 1482905) (lf 1482905)) (node (lf 16980353243) (lf 107764957872164) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 801717705391882252) (lf 1056893) (lf 1056893))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 1117002666804314156) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040712) (lf 1098983324385181746) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260709) (lf 882786896731209748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 134153036005414) (lf 4764803079)) (node (lf 30239724199943) (lf 7084234350616960499728) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722061) (lf 8855365006862502707272) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 801722100888010760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 1098976173398753330) (lf 11745222791)) (node (lf 133603213598867) (lf 9297861658262689251352) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254355) (lf 882810539720867852) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025499227619436) (lf 1098993765584617480) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 102259078152236) (lf 1098999263142936668) (lf 5838921751)) (node (lf 103916399583387) (lf 7600959364060951412764) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 122606955348006) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 945832894541742092) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 981886984287633466) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 7600959373956556062766) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 134155385405556) (lf 16040943787) (lf 16040943787)) (node (lf 3506479) (lf 12616777764) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 909830490230964266) (lf 1812045835)) (node (lf 129205167055019) (lf 810727101253910544) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556239) (lf 9150566958536455831630) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980549813) (lf 129749620129800) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 878300893584719896) (lf 945866985039347786) (lf 5570207763)) (node (lf 16443154611) (lf 7379535382582227583000) (lf 16443154611) (lf 16443154611)) (node (lf 5973401673) (lf 105013292859412) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 666609716570521612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945329673) (lf 837765199141748782) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557138589) (lf 9298275991627431346204) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990851) (lf 12818645030) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 1098959680723779604) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 1080969471201927232) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 7600959377255090946100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 122608834904134) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522875) (lf 945853783786012708) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 115455700910116) (lf 1335429)) (node (lf 4362346525) (lf 1135017068199903304) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 8855337975369133785142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 129755190755416) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957888517) (lf 3506559) (lf 9003074050948594499626) (lf 24740957888517)) (node (lf 11142328850567594819598) (lf 7379535378184181071888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 122607492284424) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950943320) (lf 990889780730806280) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 945863679793578052) (lf 29139004465157)) (node (lf 1499317) (lf 8855419023669752184856) (lf 1499317) (lf 1499317)) (node (lf 8191345281055680184474) (lf 1062954525352886292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 76972793577484) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 981883685752750132) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 1080966172666970156) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047274567) (lf 122608164421682) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 801722104512135188) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 103366038798374) (lf 2483134469)) (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 9150485886046581620800) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332435) (lf 801717702841434120) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973575) (lf 79169333854224) (lf 9002902918560800620594) (lf 1140973575)) (node (lf 131954281660560) (lf 8855401004873196158992) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482309) (lf 134153237331976) (lf 16443482309) (lf 16443482309)) (node (lf 16980599019) (lf 990899676335603720) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626117) (lf 1080949679992627228) (lf 1098989367538155594) (lf 99516339626117)) (node (lf 16711688345) (lf 7379508363183486566428) (lf 16711688345) (lf 16711688345)) (node (lf 1810589) (lf 122609640030244) (lf 1810589) (lf 1810589)) (node (lf 8658034753) (lf 891816089708183564) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875768844) (lf 1116992774085738550) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 1117005965339246636) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 108864268189759) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 909808495569223700) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 120952453791782) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 8043465042451602014224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906414733) (lf 8855401035659521736776) (lf 15906414733) (lf 15906414733)) (node (lf 13724936103172250681444) (lf 81370839941128) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 945863686504464452) (lf 1187857)) (node (lf 8929061900174174208146) (lf 927825091356885016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 945860934504169484) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245805) (lf 134148203937800) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282175639) (lf 109962102112300) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109979) (lf 9150485866255372320796) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 14966816806) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 1098955282677694476) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 1135009371618508858) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 9150485876150976970798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1004418178778546244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391797) (lf 129749620146212) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885902347) (lf 3375481) (lf 103365502369834) (lf 2885902347)) (node (lf 1053937981793255562) (lf 981863889644126224) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 9298276023513268551766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147507) (lf 107756703236104) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570256915) (lf 878307490654584856) (lf 990907379359645778) (lf 5570256915)) (node (lf 12685058197) (lf 7896071238244798824472) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882073) (lf 860280997248581652) (lf 66526426882073) (lf 66526426882073)) (node (lf 9335178535360133824700) (lf 9002677717688710758412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573015638421454856) (lf 900815593925050414) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 864795044787683484) (lf 864786790262095916) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7852597349) (lf 134153237332006) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 882786895388786708) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 1135012670153392192) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1004423676739420234) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 107764756545572) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 134153036005412) (lf 90117)) (node (lf 1269903) (lf 963880284506996808) (lf 1269903) (lf 1269903)) (node (lf 5973286983) (lf 9150512901047276126260) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 115461539430482) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 3187075) (lf 882798992432857130) (lf 13624254603)) (node (lf 59926403964941) (lf 7600842263873569800208) (lf 59926403964941) (lf 59926403964941)) (node (lf 925775) (lf 105012755791880) (lf 925775) (lf 925775)) (node (lf 16712130803) (lf 945849385739436040) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 134153036005464) (lf 14161191059)) (node (lf 1499191) (lf 8043681219631762702360) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 122608164175892) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 882782497342259212) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681500) (lf 900818886352863276) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 1098959680723795988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3293521) (lf 120953259130916) (lf 1204363)) (node (lf 4362346513) (lf 1080977171206242382) (lf 4362346513) (lf 4362346513)) (node (lf 13490503876) (lf 7600959380553625829434) (lf 13490503876) (lf 13490503876)) (node (lf 7584211049) (lf 122610311299164) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887652997285959254020) (lf 95668450910254) (lf 1062952878098710578) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 7600959357463881646096) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 111063492804616) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710125199448) (lf 108864268189704) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10182836931262867980292) (lf 900805692213190684) (lf 9003002007648207601732) (lf 10182836931262867980292)) (node (lf 16711688375) (lf 819740897712635932) (lf 16711688375) (lf 16711688375)) (node (lf 8389369947) (lf 14965588004) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 765688908372852748) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 1581217) (lf 1080969471201902636) (lf 1581217) (lf 1581217)) (node (lf 108203214782563847118569510) (lf 1004418177570586674) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440927) (lf 945859285773598740) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 1098976173398310950) (lf 10000375941)) (node (lf 55528894341157) (lf 1135043456478969976) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772377291) (lf 8855401031261475225664) (lf 15772377291) (lf 15772377291)) (node (lf 16443662547) (lf 990868890009567240) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 990889780731117618) (lf 5301985295)) (node (lf 32439150206995) (lf 702645107706527768) (lf 32439150206995) (lf 32439150206995)) (node (lf 120960373522580) (lf 122604942032908) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846250203) (lf 990900775847247880) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 95668450738220) (lf 1098993765584666706) (lf 1237015)) (node (lf 67623924949035) (lf 8855256896282189807644) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 12818645028) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 1062952875548573708) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730843) (lf 878307492936286266) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221259480481796) (lf 1117024657037197356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 120959098388572) (lf 8255266891) (lf 8255266891)) (node (lf 3375405) (lf 1098959680724205588) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760533807327459983364) (lf 3178861) (lf 1062970465587003430) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 6420169578360718196752) (lf 32438747504683) (lf 32438747504683)) (node (lf 129757137682572) (lf 9298140907827865796680) (lf 129757137682572) (lf 129757137682572)) (node (lf 16712114419) (lf 97859890610184) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956877) (lf 878287699444989976) (lf 1098986073835339844) (lf 9731956877)) (node (lf 64324987412501) (lf 8855220865286147522584) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 1004423672578670604) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 134148204068872) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429642887) (lf 131952334995500) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 122609103093798) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 765693303332306964) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 927848738507571264) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 9298239972726016966702) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 1062957277017636932) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506487) (lf 93464394285092) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1062957271447273508) (lf 155655)) (node (lf 1564823) (lf 981894683016511560) (lf 1564823) (lf 1564823)) (node (lf 48933166964745) (lf 9150666023434607001652) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 122609640210514) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3416479) (lf 93465468403754) (lf 13624500363)) (node (lf 1351139264859291660) (lf 9297942718657935556624) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 598033) (lf 12818087944) (lf 598033) (lf 598033)) (node (lf 16577880247) (lf 1062942977795899400) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 129754989428840) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 8043708241229526974488) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388745191374922) (lf 1004413777510744084) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 14093889000144529899582) (lf 1062926485121433612) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3959644171) (lf 1135002774548742190) (lf 3959644171) (lf 3959644171)) (node (lf 516151) (lf 864791188308672556) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1004423674591936554) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 8117333085738890510356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 1099008059235991588) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 1646788) (lf 9150485882748046737466) (lf 1646788) (lf 1646788)) (node (lf 16175194349) (lf 129757338239080) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246859) (lf 119857706909763) (lf 882803389405626418) (lf 10537246859)) (node (lf 1974447) (lf 9150485859658302554128) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 14965997576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 120958896275464) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626131) (lf 927831143905607708) (lf 909835982286176326) (lf 99516339626131)) (node (lf 1581237) (lf 963856087935975452) (lf 1581237) (lf 1581237)) (node (lf 1810651) (lf 122607492284452) (lf 1810651) (lf 1810651)) (node (lf 2105473) (lf 846774595876175884) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 864791194952532022) (lf 51129505521677) (lf 51129505521677)) (node (lf 581699) (lf 963880277192015916) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 122607492726834) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 1062952876085444628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3162467) (lf 120958896275494) (lf 1105927)) (node (lf 10773348923200854310916) (lf 6641512492847125954576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 9298239982621621616704) (lf 15906463941) (lf 15906463941)) (node (lf 16846315731) (lf 81366276538376) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 900799095143686160) (lf 990889781536456754) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 8043483061248158040088) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184144532) (lf 1004396184787566604) (lf 134155184144532) (lf 134155184144532)) (node (lf 2072701) (lf 111057654333448) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 100066497314860) (lf 134148204068952) (lf 5838675991)) (node (lf 103916399648939) (lf 7600923335263932383260) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 134153237332004) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 8707745985290935238668) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638221) (lf 927843788759089210) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 7379517380278345973806) (lf 13490495621) (lf 13490495621)) (node (lf 15906726091) (lf 129755191410796) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 1098959680724336660) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143287027277828) (lf 3342701) (lf 846774597889441834) (lf 9740205143287027277828)) (node (lf 90068884478223274941366282) (lf 9150287701274697891856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8855401038958056620110) (lf 5302214727) (lf 5302214727)) (node (lf 16712114405) (lf 5905874952) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 108864268468294) (lf 1543675923)) (node (lf 1387172460461703188) (lf 8855247886883911794712) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1108007568553951382) (lf 1062972117002059788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 6272559594774731063308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 138549404860460) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399665309) (lf 9150566931048665137180) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 14965997606) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 990873288056274964) (lf 3260681) (lf 3260681))) (node (node (lf 516129) (lf 981891934036115520) (lf 516129) (lf 516129)) (node (lf 127007486173319) (lf 7600923348458071916596) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314407980) (lf 1004413780866187334) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 103366038798372) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 111056580591652) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899512329) (lf 8855301946572114755638) (lf 4899512329) (lf 4899512329)) (node (lf 16040943791) (lf 122610311200856) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 3359103) (lf 8707854088174666743850) (lf 24740957888523)) (node (lf 61026049810471) (lf 9150395787665754980368) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 105014769303560) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 891810587452260360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29138736029715) (lf 1135014318682636312) (lf 891820485338775620) (lf 29138736029715)) (node (lf 16577388695) (lf 8855401009271242670104) (lf 16577388695) (lf 16577388695)) (node (lf 138003407855819) (lf 1004423673115541524) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 103363488563212) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 900827139937992756) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 864793387331960876) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1098983323848310826) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 846774596413046804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 93465468026918) (lf 2483101701)) (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 7896107289032050409536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 666609712007053320) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 734172510832263184) (lf 7748524321546269409330) (lf 10537246853)) (node (lf 1974465) (lf 8855364976076177129488) (lf 1974465) (lf 1974465)) (node (lf 16443400389) (lf 14966128648) (lf 16443400389) (lf 16443400389)) (node (lf 8255266875) (lf 891820483057057800) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537345173) (lf 981891931620196380) (lf 1098987168514900038) (lf 10537345173)) (node (lf 2039989) (lf 1134992876326191132) (lf 2039989) (lf 2039989)) (node (lf 14832853149) (lf 122608700391460) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 801717706465624076) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875818004) (lf 981884785264377910) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630403) (lf 1135017065582231596) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004680) (lf 1099000916571226162) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309861) (lf 882786897804951572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 107758045659174) (lf 2617368583)) (node (lf 56628540203047) (lf 7379382255796850196496) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 9150512912042392404040) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 103364025286664) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 9003074055346641010738) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 837753097467297816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587159) (lf 1004410478438940684) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227619420) (lf 120952453791752) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84023517546404981246148614) (lf 105564055535660) (lf 1099008059235991656) (lf 84023517546404981246148614)) (node (lf 138001394393259) (lf 7896107269240841109532) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 105015306240038) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 990868890010189836) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 1080966176089964602) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 7896107279136445759534) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 909834889686761540) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 107756703236132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3277173) (lf 945859287249993770) (lf 2885787659)) (node (lf 129204361715851) (lf 864770297587662864) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 9150666037728258162766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 134148203511816) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422740499) (lf 878301993096364056) (lf 990902981313134666) (lf 3422740499)) (node (lf 103915996995733) (lf 8855274908481676066840) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 122605478903828) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345131196) (lf 8117234002149041668108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48930482233353) (lf 864786796906020910) (lf 48930482233353) (lf 48930482233353)) (node (lf 139101174472885) (lf 810743593928343596) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990819) (lf 14966128678) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 765693303332323348) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 1080971125838446656) (lf 516111) (lf 516111)) (node (lf 8486430125394151096454) (lf 7896107282434980642868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177963) (lf 1062972120894373958) (lf 16175177963) (lf 16175177963)) (node (lf 3350935) (lf 97862440861732) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 120952453791780) (lf 1597573)) (node (lf 270365) (lf 1135017070347386952) (lf 270365) (lf 270365)) (node (lf 7047159881) (lf 9298059833138968330294) (lf 7047159881) (lf 7047159881)) (node (lf 8855513644349823500462) (lf 129757338239064) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 882808893003563058) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 9150422809263519252496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12470512451469747699730) (lf 12819333128) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515496) (lf 97863514603528) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83417800140907063963435012) (lf 878301993364799516) (lf 990899676335767620) (lf 83417800140907063963435012)) (node (lf 12282405017) (lf 9150566928849641881624) (lf 12282405017) (lf 12282405017)) (node (lf 9224371956933029675162) (lf 1062972117538930708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 1062926485121449996) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 981891933230809140) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320480) (lf 1116994970222805036) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 882803388063301670) (lf 4630618117)) (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9298059838636526469184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 103363488350216) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 783715955024183312) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 1466419) (lf 9150548910053085855760) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 134155384815624) (lf 14832672917) (lf 14832672917)) (node (lf 16980599003) (lf 107759119400968) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 1116982328255512604) (lf 990902975675990090) (lf 10537312389)) (node (lf 2039961) (lf 8043591149838238384156) (lf 2039961) (lf 2039961)) (node (lf 16980353181) (lf 12818513956) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 945859285236727820) (lf 1056881) (lf 1056881))) (node (node (lf 86322065875085) (lf 1116999922186387510) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259681833026) (lf 1080981565829988396) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7449976939) (lf 122609104027722) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 945837291514511380) (lf 3309863) (lf 3309863)))) (node (node (node (lf 108861718642823) (lf 3228009) (lf 6980042790) (lf 108861718642823)) (node (lf 10847144912193109418018) (lf 8855121781696298680336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906611341) (lf 9150548940839411433544) (lf 15906611341) (lf 15906611341)) (node (lf 13724918087124272316468) (lf 1062930883167813640) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973581) (lf 1116982327450206224) (lf 107764756709444) (lf 1140973581)) (node (lf 8929061901273685835922) (lf 963853888912719896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419557713788998) (lf 1004418175020449804) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139105067245757) (lf 120953259130888) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429659287) (lf 109964249595948) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 9298059818845317169180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 107764957872166) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8707854071681992327180) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 1135014320964337722) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 9298059828740921819182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 122608700555332) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 134148203528228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 5033517067) (lf 3424633) (lf 1062952877561839658) (lf 5033517067)) (node (lf 1053944578863022218) (lf 1080943082922672144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 9150666044325327929434) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 5905891336) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570453523) (lf 900809545872900120) (lf 1098993770416734290) (lf 5570453523)) (node (lf 16443220149) (lf 8855301930079440338968) (lf 16443220149) (lf 16443220149)) (node (lf 8120901705) (lf 1004396185324437524) (lf 8120901705) (lf 8120901705)) (node (lf 9445872510601273245884) (lf 76968364376076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330573015638421438472) (lf 900815587818102830) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1135012671898730676) (lf 900815587817930796) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7047258181) (lf 134155384815654) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 81369766346772) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1135014321366990912) (lf 1319055) (lf 1319055)) (node (lf 4899528773) (lf 9298059832039456702516) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 111063493050442) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 12617187364) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 107758045659172) (lf 155653)) (node (lf 1564827) (lf 981894675969933347) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 9150548929844295155764) (lf 7047028807) (lf 7047028807)) (node (lf 7449960495) (lf 122609640079442) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 3219847) (lf 8707746001783609655338) (lf 11476787339)) (node (lf 59926403915789) (lf 8043564121643404345360) (lf 59926403915789) (lf 59926403915789)) (node (lf 647185) (lf 122604941836296) (lf 647185) (lf 647185)) (node (lf 16712130791) (lf 93464394285064) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 981874339165716504) (lf 120958896373852) (lf 12013723795)) (node (lf 30239992635415) (lf 8855337958876459368472) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 882810540257738772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 76971719819276) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1080962874132037676) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 846770198366470164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3162451) (lf 1062970465587003428) (lf 1335435)) (node (lf 270353) (lf 1117005968225271886) (lf 270353) (lf 270353)) (node (lf 13490503876) (lf 7896107285733515526202) (lf 13490503876) (lf 13490503876)) (node (lf 7584194665) (lf 1062972122370768988) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887652997286160605188) (lf 102265520676922) (lf 1098981675117740082) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 7896107262643771342864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309248211) (lf 122609103093768) (lf 16309248211) (lf 16309248211)) (node (lf 16712130805) (lf 111063291478024) (lf 16712130805) (lf 16712130805))) (node (node (lf 10182836931263069331460) (lf 900809546141335580) (lf 1062957271447568452) (lf 10182836931263069331460)) (node (lf 1499289) (lf 864776894657429532) (lf 1499289) (lf 1499289)) (node (lf 6241869853) (lf 105014769303588) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 8117333081340843999244) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 1135014320561684532) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105537) (lf 1116998268757737516) (lf 2105537) (lf 2105537)) (node (lf 16040911047) (lf 105015306551346) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 103364025843732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 107764756545574) (lf 13221601413)) (node (lf 55528357404677) (lf 1135043458626453624) (lf 55528357404677) (lf 55528357404677)) (node (lf 14698504331) (lf 8855419045659984740416) (lf 14698504331) (lf 14698504331)) (node (lf 16443662515) (lf 76972793364488) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 97863514914866) (lf 9731956875)) (node (lf 63225878454323) (lf 7084252369413516525592) (lf 63225878454323) (lf 63225878454323)) (node (lf 134155184259220) (lf 105012756004876) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846250171) (lf 108858631045128) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 95662008287276) (lf 120953259130968) (lf 1677910035)) (node (lf 11585104751532957909034) (lf 7379535384781250838556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761945) (lf 14966128676) (lf 761945) (lf 761945)) (node (lf 17249050817) (lf 1098981672567603212) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 900822190994817082) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646789) (lf 1135039055815114796) (lf 1646789) (lf 1646789)) (node (lf 7181262891) (lf 122610311987292) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 990873288862040084) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 129749620686886) (lf 9740205138888510980100)) (node (lf 25841543503883) (lf 7084252365015470014480) (lf 25841543503883) (lf 25841543503883)) (node (lf 1062970471896088716) (lf 9150666034429723279432) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549875) (lf 12616761352) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715085) (lf 89620398571544) (lf 909835988997062726) (lf 10805715085)) (node (lf 64324987297813) (lf 7379508360984463310872) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 105012756545548) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 1099008059235991560) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 136350381572140) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187765) (lf 8855401011470265925660) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990887) (lf 115461539381286) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 103364025417748) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 963875884313002048) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 6863008549512073887796) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 990885382684229668) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1098986069003108388) (lf 155659)) (node (lf 1826967) (lf 1080973869248479267) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 9298276004821570879540) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 1062972121699680338) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 1062942977796276266) (lf 7453250302387237781643)) (node (lf 1351139264859242508) (lf 7379508356586416799760) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 7583899665) (lf 14965571592) (lf 7583899665) (lf 7583899665)) (node (lf 16577781975) (lf 1098971775351734280) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1116982327987077144) (lf 134153036005480) (lf 14161436819)) (node (lf 11437512784544503480342) (lf 8855364980474223640600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765561280206010400794) (lf 1004418175557320724) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105595) (lf 1098955282677268492) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 837768497676632116) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 900819985864507436) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 105014769811498) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 765693307493105684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3342675) (lf 103365501861926) (lf 1089541)) (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 9150512904345811009594) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 134153237332072) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 138549404860483) (lf 8117450195821876772914) (lf 86321394720901)) (node (lf 12953444497) (lf 9298059812248247402512) (lf 12953444497) (lf 12953444497)) (node (lf 14832787653) (lf 120959097602056) (lf 14832787653) (lf 14832787653)) (node (lf 8389615707) (lf 12617318408) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 963859940924637212) (lf 945864779305205830) (lf 10537312403)) (node (lf 12953493657) (lf 981870486713892892) (lf 12953493657) (lf 12953493657)) (node (lf 16980353243) (lf 12819333156) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 7231925394598193938444) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 981894675969933356) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820872) (lf 1062954527366152242) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 1098981673104474132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 12617318438) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 6715299469142098378768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713357) (lf 7896134315027861192776) (lf 13624713357) (lf 13624713357)) (node (lf 16846315699) (lf 81366410756104) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 900827137522073616) (lf 9003001997752602951730) (lf 11745222795)) (node (lf 102816619585683) (lf 8855139800492854706200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 115454627168264) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175955) (lf 100060054863916) (lf 1099008059235991640) (lf 3691175955)) (node (lf 103916399648923) (lf 8855301932278463594524) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 134155384815652) (lf 876645) (lf 876645)) (node (lf 1157563659344281792) (lf 9002893890470824935436) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682637) (lf 963872585778118714) (lf 121506840682637) (lf 121506840682637)) (node (lf 1876165) (lf 7379562416274619760686) (lf 1876165) (lf 1876165)) (node (lf 15906726059) (lf 129757338894444) (lf 15906726059) (lf 15906726059)) (node (lf 3440943) (lf 9003074038853966594068) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1138699) (lf 3285391) (lf 9002812842170206535722) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 9297861653864642740240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731147) (lf 9150548944137946316878) (lf 7449731147) (lf 7449731147)) (node (lf 16712114357) (lf 120952453365768) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812111379) (lf 878297595049787416) (lf 1062958376327938118) (lf 1812111379)) (node (lf 12685058227) (lf 9150395792063801491480) (lf 12685058227) (lf 12685058227)) (node (lf 1108007568553853078) (lf 1098983321835044876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 846758103201513484) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48929945346069) (lf 810743601377476654) (lf 48929945346069) (lf 48929945346069)) (node (lf 139100906021045) (lf 9150666010240467468316) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 120959097602086) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 81370840072212) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 1080969471201902627) (lf 221207) (lf 221207)) (node (lf 127008023044231) (lf 8855301945472603127860) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590572) (lf 1004418178912763974) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473723) (lf 882803388063301668) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 111057654333476) (lf 1138821)) (node (lf 2214830105) (lf 1117002669690388552) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745221) (lf 7896107283534492270646) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 12818645080) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582149) (lf 3383707) (lf 1062942977796407338) (lf 24740152582149)) (node (lf 11142112669538808283150) (lf 7379517363785671557136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 122606955347976) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 945853783786012680) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 89620667007004) (lf 909834882774548548) (lf 15944596496389)) (node (lf 1107989974220161174) (lf 9150548914451132366872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855771) (lf 105013293416468) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 882782497342275596) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 927840490224205876) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 900822184887795756) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 1062942977795899430) (lf 4630585349)) (node (lf 303139) (lf 1080983768276009050) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 8043681241621995257920) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 76968229961736) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 878287698908119056) (lf 891810588660383794) (lf 702640716170477700)) (node (lf 1974417) (lf 9150512881256066826256) (lf 1974417) (lf 1974417)) (node (lf 14161584277) (lf 129755190755336) (lf 14161584277) (lf 14161584277)) (node (lf 8255135803) (lf 909834881834975240) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 1080949679992365084) (lf 1098987168515031110) (lf 10268876933)) (node (lf 1581209) (lf 7379481341585722294300) (lf 1581209) (lf 1581209)) (node (lf 139103053766813) (lf 122609103093796) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 9002812825677532119052) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875817996) (lf 981891933365026870) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 963883575726948396) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044872) (lf 107764958855236) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326245) (lf 9002893894868871446548) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3506535) (lf 1062957271447273510) (lf 4765048839)) (node (lf 56628003266567) (lf 7600743184681767469072) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611397) (lf 9298086864632337252424) (lf 15906611397) (lf 15906611397)) (node (lf 66528306159669) (lf 882786895388639240) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 891820490975920196) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 864774695634173976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106488855) (lf 909832137485139980) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025499227553884) (lf 6980042760) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893331) (lf 105557613084716) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 8043681221830785957916) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 122607492284454) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 76972793987084) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730837) (lf 1116994973108994106) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834057990151) (lf 8043681231726390607918) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 5905891364) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3309941) (lf 103365502238762) (lf 5033271307)) (node (lf 837765199679471754) (lf 900799095143497744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 9298239990318203011150) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 97859890626568) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570224147) (lf 837759151089598488) (lf 111063291723850) (lf 5570224147)) (node (lf 134702859460787) (lf 7379562404179991855128) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973401625) (lf 105013292875796) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 666609717644263436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573015638421454868) (lf 878307492130979886) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 139101174472861) (lf 819750793317302316) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 129755190755366) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 801722100888158228) (lf 3260685) (lf 3260685))) (node (node (lf 10551816850932691550222) (lf 1116998271643877440) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466154191170060422) (lf 8043681235024925491252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 111063492919370) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 97863514603556) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 6980042788) (lf 1138823)) (node (lf 2214797329) (lf 963883580894396494) (lf 2214797329) (lf 2214797329)) (node (lf 5973286921) (lf 9150666024534118629430) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 134153237332056) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 89619861889040) (lf 103366039109682) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 7379562399781945344016) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 14966816776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515480) (lf 1062947375842476040) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 107759119564868) (lf 10182728842672787832836)) (node (lf 16711606453) (lf 9298140881439586730008) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956933029609626) (lf 1098983322371915796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1098955282677284876) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 1080962877555081268) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320480) (lf 900825483422728236) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449927719) (lf 1004410480989077554) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 882808890990297108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 97862440861734) (lf 2483200005)) (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 7896134310629814681664) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 882782497342062600) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 810737552788455440) (lf 945853784188928050) (lf 5301739535)) (node (lf 32439284441139) (lf 9150566924451595370512) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482261) (lf 860268902083624972) (lf 16443482261) (lf 16443482261)) (node (lf 16980598971) (lf 1062957271447273480) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 1116999920441557020) (lf 1062960569982451786) (lf 12147990677)) (node (lf 1116998272919437464) (lf 8855247889082935050268) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 16980353181) (lf 14965997604) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 103363488972812) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 1135007172595253302) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459205866317692932) (lf 1117010363385823276) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315742795) (lf 122609640898642) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 990873288056700948) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209159) (lf 3260777) (lf 129749620555814) (lf 40133852209159)) (node (lf 10847144907794593103878) (lf 9150269686876188377104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129757137682628) (lf 9298122893429356281928) (lf 129757137682628) (lf 129757137682628)) (node (lf 13724936101522781798452) (lf 1098959680723648520) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973577) (lf 1116999919636250640) (lf 990899682778251332) (lf 1140973577)) (node (lf 1482805) (lf 1080947480969183256) (lf 1482805) (lf 1482805)) (node (lf 12617969311018801217558) (lf 105012756414476) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139105067180221) (lf 1062970465587003400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159251) (lf 113260637044780) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 7896134290838605381660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 122608700391462) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1062926485121990668) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 900825489529700416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 9150512897748741242926) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792478765) (lf 1004423676336767044) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 801734195516096548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 1098981674580869162) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1116971880478507024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 9298239996915272777818) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 134148203528200) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 120958896275544) (lf 10134659219)) (node (lf 16443154581) (lf 9150449835259330035736) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 860285395295158292) (lf 5973286937) (lf 5973286937)) (node (lf 1056891) (lf 765688905285795852) (lf 1056891) (lf 1056891))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808194401697948) (lf 963865983540641836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7047258149) (lf 860285396771553322) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 990873288056291348) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 927851485340483656) (lf 1564833) (lf 1564833)) (node (lf 48933166964805) (lf 7896134304032744914996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 122609103339594) (lf 16980484325) (lf 16980484325)) (node (lf 3506497) (lf 120958896275492) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 990899676335603748) (lf 286725)) (node (lf 1826971) (lf 981894680869027912) (lf 1826971) (lf 1826971)) (node (lf 4899528713) (lf 8855419039062914973748) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 1004423677276291154) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3375485) (lf 909820590197129258) (lf 11476885643)) (node (lf 1351104630041640972) (lf 8855220860888101011472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7583948817) (lf 105013292728328) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 990885382684229640) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 981891931351760920) (lf 1062970470955843676) (lf 14161207443)) (node (lf 65424633258023) (lf 9150485864056349065240) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978131) (lf 1004410478975811604) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007679) (lf 990868890009763852) (lf 1007679) (lf 1007679))) (node (node (lf 6107144219) (lf 1116988376039227438) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1116991671687872556) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 105014769680426) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 7231889370199221420052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3227987) (lf 129749620686884) (lf 1335443)) (node (lf 532513) (lf 1117005970372755534) (lf 532513) (lf 532513)) (node (lf 13490503876) (lf 8043681238323460374586) (lf 13490503876) (lf 13490503876)) (node (lf 8657969257) (lf 1099000919389798492) (lf 8657969257) (lf 8657969257))) (node (node (lf 86321394720907) (lf 109964249595939) (lf 7305793456577180106802) (lf 86321394720907)) (node (lf 1581231) (lf 8043681215233716191248) (lf 1581231) (lf 1581231)) (node (lf 14698569875) (lf 122609640030216) (lf 14698569875) (lf 14698569875)) (node (lf 17249018101) (lf 115461338054664) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321931657363) (lf 900805692213452828) (lf 1098986069003403332) (lf 86321931657363)) (node (lf 2039991) (lf 900805692213264412) (lf 2039991) (lf 2039991)) (node (lf 68725718605853) (lf 122606955348004) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 765688909446594572) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069845) (lf 837769597188259894) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 1135012667535654956) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 122607492595762) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 990895282047385620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 115461338054694) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 5756068777307456864272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 1062926485121237000) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 878307490117713936) (lf 1062947375842787378) (lf 9731956871)) (node (lf 32439284424723) (lf 7379400274593406222360) (lf 32439284424723) (lf 32439284424723)) (node (lf 134154513055892) (lf 122604942049292) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846119099) (lf 1098987168514752520) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 98966985670700) (lf 1062970465587003480) (lf 1677910023)) (node (lf 11585104751532957909018) (lf 8855274910680699322396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729121) (lf 129755190755364) (lf 729121) (lf 729121)) (node (lf 17249018097) (lf 882782498684698636) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914654638229) (lf 900822184887869498) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 7379508373079091216430) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 12819333224) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 8707854076080038838292) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3244397) (lf 134148204068902) (lf 9740205143286557491204)) (node (lf 58827026571307) (lf 7379400270195359711248) (lf 58827026571307) (lf 58827026571307)) (node (lf 129757137633420) (lf 9298239987019668127816) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662517) (lf 107756703219720) (lf 16443662517) (lf 16443662517))) (node (node (lf 87970662170764) (lf 83567380365336) (lf 945864786016092230) (lf 87970662170764)) (node (lf 1387137825643986964) (lf 7600869289869380583448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951430) (lf 122604942589964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 666609713080860684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7896026202252887867526) (lf 136347495456812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115557187741) (lf 9150548916650155622428) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 122609640030246) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 882786895388770324) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 963877535526600768) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 9150422829054728552500) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630956) (lf 1098986074036666436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359035) (lf 93465468026916) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 108857557303332) (lf 286731)) (node (lf 1564815) (lf 1080973872671359048) (lf 1564815) (lf 1564815)) (node (lf 5973286981) (lf 7379535399074901999670) (lf 5973286981) (lf 5973286981)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3506557) (lf 1098971775352111146) (lf 1155085)) (node (lf 1433647) (lf 7600869285471334072336) (lf 1433647) (lf 1433647)) (node (lf 925713) (lf 12818104328) (lf 925713) (lf 925713)) (node (lf 16577781943) (lf 103366038798344) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 1099008064067895404) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 9150512885654113337368) (lf 12282388631) (lf 12282388631)) (node (lf 12765696388745191374874) (lf 105013293285396) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105591) (lf 765688905285812236) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 864790095440904244) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 963870381587218476) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 122606955855914) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 8707628896098669903892) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3359063) (lf 882798990016725030) (lf 872488965)) (node (lf 10805780625) (lf 1117010366271782998) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 9150666026733141884986) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 134155384815720) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 734170311808974864) (lf 882803390479368242) (lf 9731940485)) (node (lf 16174669969) (lf 7896134284241535614992) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 122610311200776) (lf 16443482323) (lf 16443482323)) (node (lf 8389615675) (lf 129754989428744) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147925139) (lf 963877533110681628) (lf 990900775847395398) (lf 12147925139)) (node (lf 16711688373) (lf 1080949679992438812) (lf 16711688373) (lf 16711688373)) (node (lf 14832853149) (lf 14966816804) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 7305712370893166362636) (lf 8658067569) (lf 8658067569))) (node (node (lf 10477894764999764770828) (lf 900827140072210486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 1080973869248479276) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1062972119552196658) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 129754989428774) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 6862873421732043227152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906611403) (lf 8043708267617806041160) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 765693303332175880) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 1062947375842918450) (lf 13892706443)) (node (lf 133603213631667) (lf 9150287705672744402968) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 105015978065932) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 115455700910088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175943) (lf 102265520603180) (lf 1062970465587101788) (lf 3691175943)) (node (lf 138001394393267) (lf 9150449837458353291292) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 105014769303590) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 909804097522712588) (lf 3162371) (lf 3162371))) (node (node (lf 121508719763613) (lf 963877535123947578) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613957) (lf 8855301942174068244526) (lf 1613957) (lf 1613957)) (node (lf 16040943819) (lf 134153237921908) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 93461307244580) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 882808892466692138) (lf 1006739467)) (node (lf 102816082649227) (lf 783705503087034384) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214671) (lf 8855419053356566134862) (lf 5302214671) (lf 5302214671)) (node (lf 16980549861) (lf 6979616776) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 810737553325326360) (lf 1098987173346967622) (lf 3422724115)) (node (lf 12148170901) (lf 7379517368183718068248) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 1099000914021089292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 7231790286609372577804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 48929945346057) (lf 819750800632234030) (lf 48929945346057) (lf 48929945346057)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 122610311200806) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1062930883167944724) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 1080969474624847936) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 9150449850652492824628) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314358828) (lf 122608834773062) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506491) (lf 891810587452260388) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 115454627168292) (lf 1204357)) (node (lf 2214830097) (lf 1117002671837872200) (lf 2214830097) (lf 2214830097)) (node (lf 48933166948361) (lf 8043681236124437119030) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 14966128728) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 3473791) (lf 1098971775352242218) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 9150404794865009737744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 105015306240008) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077785) (lf 97862440861704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 909834883848290372) (lf 29139004497941)) (node (lf 12953510069) (lf 9298122867041077215256) (lf 12953510069) (lf 12953510069)) (node (lf 9224371956933029675210) (lf 122605479460884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 76971719835660) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 963877534721294388) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 963872580610506796) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 105015978377266) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 801722103438393364) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1098971775351734310) (lf 1409392645)) (node (lf 319523) (lf 1117012565295038554) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8855337980866691924032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 765688905285599240) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 89619861700624) (lf 891810589734125618) (lf 1171471)) (node (lf 16174817425) (lf 9298086833846011674640) (lf 16174817425) (lf 16174817425)) (node (lf 16443400341) (lf 129757338238984) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 107758045659144) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147957909) (lf 1080953531236483100) (lf 111057654448202) (lf 12147957909)) (node (lf 2040001) (lf 8855220867485170778140) (lf 2040001) (lf 2040001)) (node (lf 2072797) (lf 115461539381284) (lf 2072797) (lf 2072797)) (node (lf 1056889) (lf 882808890453426188) (lf 1056889) (lf 1056889))) (node (node (lf 10478164980977407000588) (lf 1080963977066709046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 1080977167783411756) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028488) (lf 122608701374532) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162407) (lf 909808494495481876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 1098986069003108390) (lf 13355835527)) (node (lf 56628540137479) (lf 7895891089861657165840) (lf 56628540137479) (lf 56628540137479)) (node (lf 14832672909) (lf 8043744296414825070664) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867061) (lf 81369766199304) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842263877932630150) (lf 981891930814890000) (lf 909834889485434948) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 900803493190008856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1004413776973873164) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498824900700) (lf 129749620555784) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268893319) (lf 107215269134380) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 8855337961075482624028) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 12819333158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1062926485121859596) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730829) (lf 1116999922454822970) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 8855337970971087274030) (lf 56630687883271) (lf 56630687883271)) (node (lf 15772246187) (lf 945863686705791044) (lf 15772246187) (lf 15772246187)) (node (lf 3375413) (lf 6979633188) (lf 3375413) (lf 3375413)))) (node (node (node (lf 5033287691) (lf 3252619) (lf 990895283523780650) (lf 5033287691)) (node (lf 1053944579064422562) (lf 927820693310373904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 9150566962934502342742) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 12616777736) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 878304192119652376) (lf 1062960575351193674) (lf 3422773267)) (node (lf 134702322573461) (lf 7600923333064909127704) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882121) (lf 122605478920212) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513899808129212) (lf 8707529812508821061644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573011789929414664) (lf 900815587817930787) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139100905971869) (lf 837765192095219756) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315726437) (lf 129757338239014) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 103364025434132) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 1116999922857476160) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 8855337974269622157364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 122609103208522) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 1098976173398310948) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 129749620555812) (lf 1204359)) (node (lf 4362346521) (lf 963883583041880142) (lf 4362346521) (lf 4362346521)) (node (lf 7047028745) (lf 7379562422871689527354) (lf 7047028745) (lf 7047028745)) (node (lf 62129856946281) (lf 134155384815704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652990688889487364) (lf 89620667195420) (lf 990895284060651570) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 7600923328666862616592) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 107764957872136) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543863466164312) (lf 1098976173398310920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182836931263069331474) (lf 864780749122306076) (lf 1062957271447437380) (lf 10182836931263069331474)) (node (lf 1581239) (lf 9150666008041444212760) (lf 1581239) (lf 1581239)) (node (lf 9224371956382669815962) (lf 1099000914557960212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 846770197829599244) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 1116991674574110772) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320480) (lf 963875879145439276) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7986798631) (lf 1004411580500721714) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 891816090245054484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 97863514603558) (lf 4630683653)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 8855365002464456196160) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 945832893064773640) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 819744752043212816) (lf 945853785262669874) (lf 3154239499)) (node (lf 30240126951443) (lf 9298140877041540218896) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443285653) (lf 1004384090159480844) (lf 16443285653) (lf 16443285653)) (node (lf 16846315739) (lf 1098986069003108360) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 1134996726765027356) (lf 1098989367538286666) (lf 12147925125)) (node (lf 1531963) (lf 9150395794262824747036) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 120959097602084) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 990895281510514700) (lf 1056833) (lf 1056833))) (node (node (lf 121506572230805) (lf 1135014320695902262) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 1080983764853276716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 12819333208) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 81370840498196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 134148203937830) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 9297843639466133225488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120959836651660) (lf 8855419050058031251528) (lf 120959836651660) (lf 120959836651660)) (node (lf 13724936103172250566708) (lf 2550431752) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1140957193) (lf 1134996725959720976) (lf 107764756840516) (lf 1140957193)) (node (lf 29140480991253) (lf 1116976278525018136) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 122604942458892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139105067049149) (lf 1098999263142838280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 117658683621420) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8855364982673246896156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 122608834625574) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 1098955282677825548) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 900827140743299136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 8855419035764380090414) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722662957) (lf 107764958167108) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408183) (lf 103365501861924) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10403029131) (lf 3506553) (lf 882798991359115306) (lf 10403029131)) (node (lf 24741897609229) (lf 1134986279256424464) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 103365501861896) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 927848735823216664) (lf 12617318488) (lf 10403094675)) (node (lf 134702859460757) (lf 7600959361861928157208) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901657) (lf 1004400583371014164) (lf 8120901657) (lf 8120901657)) (node (lf 1056887) (lf 801717702841630732) (lf 1056887) (lf 1056887))) (node (node (lf 10805780629) (lf 927837191689322542) (lf 10805780629) (lf 10805780629)) (node (lf 1135012671898730652) (lf 819754091852234796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 105015978311722) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 81370840088596) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 927851487487967304) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 8043708256622689763380) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 1062972121162809418) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 12617318436) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca410c88510411ea644187a88e9f220c3a7482591062092385c8970e15214644d870a909f2264385484d91261c2a2d1c8550b45155e4278556909721342ab47a99096155a3d3c8530aad1e96428855683eb1e9c0fa47a38f4a07d23cfc7a903e91e263d181f48ec31e7c0fa41538f12054a008c76100211d763ae80108eaf1d5c00847538ea600423a7c74f00210d1e1c4834686930e241a44435875a10d221cc3ad087110ce1d68432893b0ebc24e524d847a4932923c227248d48fe1c8923ea30b14fc8c2522f8e3248ba907c541241d48ce11e9232a45b0e4491652278162489a8ffc73f073d034606891fea3db193c8f6519d875246728d5c5832355466e11f919aa3ab0e248ea51c78756471a8ecc53f23b145ae29a916a854b0e54152447f8a8611fa13ac23d04e909e611e827884ef08f413b45178a7e145a223c3b5088d459611f916488f3150c23c44778a8611da23ec54308f90c561c9831486c70e441b1435d87220d721adc39106b509ee11e827a85a708fc16942d7847e0b5a255c3b709550fd61d983f489df150427744ed8a8213b2275c54109d50b6e11f82da85ab08fc16a42d9847e0b6213ec23d04f90fde1d983f687e70ecc1f943ef87660fba1f8c3b307e1139e2a084e689d31504274525b8c1e45a228fc53f0a3d146e29f851a8a3314fc28c451d8a7e1472910c23d244146562a0919483c708fc0f1525982ea210c3c6c87d0f19495e09981808f431e840fa5255807e0f02929c0f1246d20ce42388328fc321f43f052518cb6202c43a524f81de48da926c29d010a09e2925c78510e9492606880cd00550f061d483c0a48f1cfc2a452459786120c5dc52438d7614d437a5241843206140d9479d90021e728ebc22723ad48fe35e835ca47b1834305857490f721f443d523b9ca638ec0d68eaaa4731c3c38b86f0a46f0ea401f812124020f0291ac3b70762131a8ebc73f0a92475c1ce5233876a175c2ba5231808617ba1afc39106bd1f063f987c0a45f1c442e386f6859308ec164522d8d7a0d7a8e8c74323a148ae2d9922980ce1db642f8637907a1db22cfc59f0c6e0c1c2ab825f0ec6214a913c22b06de14f4911436187220d82912c3910d7a0d82911c19303bd48862eb808b04f5487e39686570da548769099216a43715ec2d952198c2e184c2ba5217847201cc13644018802447420691108ea30a0c3a84401883210048985215883215ec1e0521390321dc2908c72f0da5483e0ad84eaa41b00ec1e1520b83ee08040c052098c86130a1e1c58107851d462c085bf075208e4039803b0ea1202e41e880aa40f463c0904785907a1e12902c58b0dd619d2901c3a9035a46748e59201901a1e1e3f98786a3ff1c7438c82a4a3fb1d1437b51fb8c060e3405d8296a3f31cc41cf439b8e660e6a1dfc3a90b020efa8fbc073236147d61d985430a820fda8f9c17102411f4e44187d2a3e308bc8f7c0cb01cd44a68f785870b0644a28f7d00b0afe40328f6c10d09550c2e1c5830a80c700d41df806323d71d9c402439f870e0e7a8f4c035077d479e3fa87c9912a1f228f2c1fd041e039a8f1c8410f2b222c3ca51e18d721adc2ba51df8b9e186a8eec6bb0a6a1bda8edc1870a2111ee2a180d508f5476635f84a50a35475e3fe8845908e21121cfc227073d475635a818d068d474e1c886c523a3182c39451cf8a7e0e443638728a39b19a437a41e38c9e043416b41e183c207dc0f151cb85c603bc09151c98afa09328e3c5a100aa0f6a8e2c24b238701948e0c7ad0ecf22143b351bf82d2019a8dec803078146ee35e8728a3731d0c37851b7a33e1eba8dac82f112a1e2a3acc24b0f5e1d643b991b0a3671b3c2f651b1805e46be06f809e90cf201c312875910ce17a21ddc3a9077546b6367865ca35708d401c8285049d46a62de85e8a34f040401551a587520f0a8d1c3bf0bda4686403919f90ee219a3afc80b0ebe1efe3d9824a8eb71d6c439865c8ea309b43df875110060f0a40bc8171106200a8cec585007e0f0a8cdc64d0d8e0b628ccc0f10245465e2c382e5049d4656348816509d5464e10d81f50a921e7c44a883ea323048c8c7c7b10f0721b43c1518d813e121c2f4518b902e220c3b85189829619f40bc86a1230f1e3c423887ea30b1aec28d45ef810202d22f5c5ef0a9a17aa8c1d18102fe05028c0c0fd042605f40a0517f8b7a17b28bbc5510b611ede0a0802301fa039405a40fd81fe03f410946fba2ee1eda23dc61908f51be637c870d0df545f602c802aa2c308fc17b91608f7b150c23d47638ec61ef28bdc883102d203e3a8880e800f001c000859b04b945e640791779106215a40cc8830f7d2046408881890531d6c41448598b320f623aac75510b145d62d985530cb120463aa8810a2e7205c44188628f7322143dc517191061eda8b7c59b0b651df6438877c82c3057c0b1802a82bb05840ae802aa2db055c0aa802aa2d71aec0ca851aa2d314fc21e847a83e707cc0f786af06921b548b3c7e7112a221a1cec38707394596177810105ad458e04b80e0a2c3040432282d6a2bf07e410081dea2bb07ec10181dea2b7456c86d841b21bd456e20984111d59092e11a824aa2b33cac78082e11e89455e38a870d03260d7a1dec3a9077945568aa9157005e00cc7735157a2aa392c01c8e32a2ab00c401b803d1c69) (ReplayFast.packedGroup 6 0x14366028b3f0912120c5fc8c030a1a1494991450d8906300c2448bf9259a2fbc59f821907321ff43cd87f3180a0f1422f842d087a30240c381b30a1a04444d0c4930985267e59f92cd17de08641cd87fd0f362e1c60285291b86475c6e2873f152626844cf91bd011e039407180af01524c440dc8eab030605c4109916d15d946f654991bd1806120c98c51bd967e2a4c9668bef04320e6c3fe87f3238a2fe42948c05237a4c828e2c5290912120460591c518054cae3c687f90739301629b8c04a653175c3de4c05967e4b345f78219181a0e6c3fb88550ffa1e6c3f987330a422a4c8eb8c0518164714601848117f214841e2852b1812061c35681b30da6143c08886530926131a8e2c0cb23893016290848909062fe460180cb237a11e41ee8c0509ea2bb4295822f181247bc0c3808f03694c9e2fd93258dee4c7e38c862ea52b1aec94a4a93a63e2a4a991cc09087a4c861e2845ea63f122c9708bf8a63b1fcc0c386ad03ea134c287531b9342267c29292d91812114c0cc847907c200aa98cc2b518154afe13c82750bae4afa98bc83110854c561f0847ca62712fc2335311873a06d4987c79b0ff94c3629b8466a6174b441e046498c921a4a984c18f032200aa983c14902f14c160ca81dea607064c912530184c61f2497852ff831e04b40ee52fd8e1e1c5c37b52fb81464be62f692f78ef221aa97ac6890e514bce3248728a5e3182414b52ef845a488a976c5b325d71d543d652e98f5618d43d452e7893e146c38b84eaa5b32e1c29085250dee1aec60452b1830a1abc1a452a58b9a09da5c3d2d9056a2e1a949c73325c92e1e54992d925260894245848517f2300c1598bef07321ff43fa87f70fe61f9c42a92a5181a14f45c352a5a5b20acc94986cb06f6064c97392a525ce4b641598bef0e7e4a4c29186ad0daa4ac42ed83c508b94b9e29c9292a5cb0e7436a8bc990aa1fda5c3d293170e0dbc5f392d925ba302415586b5031a2f24971c26306914b861e2842aa5bf496c21e80d3019e1464253802aa5b34b6460552dd8d764b6e0ca9294a5b34a4c24784831526300c96bc22b016247ba967c0b30276076a960c187030a30245f386bb25814a4e967929318160ad43a18a93090a300c96ac5fb23954a4e967848f15260ac494952d3849a4b463da880ca59f0e0c966c2b105662a4c2478c0aa5971b1c28f43d389e20f4c964c681258f054427052c5885a118a961c8370f254b0621e92bf833e147295ec7950f414aee3ce8890a573063435a8348a56f3c8c142908ca4f31f243f39279052d4ad633286f0a5670f1421252b1885a10f460486ad0a161b4c24986530a720f1426052af831a1442956c3c508c146f6216843d237a3022955c1fb04120602954c3df0ae94a9e13b8275244217cc0558462a54b30243639294a5470a0476e52a1887a146294fc14b02f14a760ca851ca537176c23352998406039a94bc1870a4e1ab42885293967e2fbc93f87fd0f3612242418bf9180614dc949852518121aec21e851d033e0de2949cb3f17de08641bc86bd2526060c0c38c09252b10f428e5293836a06cc0478111078a119c948c6eb09954a3e14291ab251b46dc2f6528b845204cc0ed528988820232943c43d08f54a161e8842483e71abc36a81f3110e1f2414b5283887a4a060cf86c70a3949fe10c927d8e7a0e7293dc3c508cd49e63828348a4ef180414b52758efe1ff2939c541093e45aa938c39d051a1f1c3fd526f8bfa19bc378526da3c606d2935c0cb24b549a60c281b4a4cf1aec28e52658e9e200a3c7c78f0ff9498e4148808a4c31ab428751db981210b48ed525f90aa210292ec3a107054716307925b238a1ef290ac84d107d480e096802aa3ef1d743d251f383ea213a8f4c8530aad47461149256a39b02ac01551cb8c1e18ba8e4c3dd09d94716604842d237b1ab48ed51b38e6246b62948548a347043432782d8a32f215436b51898da615fc36a51758b0a46f23dbc0430f6d458e1d491a2913715e48ba459f846e167a031c3a900c5226601991c4912f13e48c44895806247ca449c57f2359222e2bf91b29113085c8b14885806a4852441c6b923a10e6e1c3839a87870ea41e1487d875247a243bc03f240521ce14191f690b30eac42c4871807a465a437c2352391211e01f91ca907b1a14354483b8e824732123c235048d0a5e1c6829684db08e4136426b847209aa21dc3ad08750f6e1d583da861b0e2c186425f846e097a12dc23704b5097611b825c84b308dc12c4299871a0a6214ac38d052910de1d6843686130e2c184434587120d1214dc38d0535093611a824c849308d4124424f846a093a165c23b05950e661c38398900300fc1de449b875e126a1ecc3ab07b11e7e400879e8fff20043ff47f190021fc23f2c8010fc91e46400879083eb211c0fa479b908e1e6a3f9c84710751dfe423877e8f1f211c3c741538fe6054a008c7f300211ed63f987b48ef31fcc3bc476f8fe61dba3eac7f30fa91d7641e875c904720f44114777907a1dda415c83d105521b6438886e8f9f21c43e747c790e21f1a3edc87d0fb520c643e883090ab222c4444839911620e23f4c88b0fd11f6644587d88f8b222c3e2484d912a21323b0c8950ec120de44a8836905f225441747e7912a1f9a3eec8950fb9214e4368872903721dc40d477390ee)) (q (ReplayFast.packedGroup 6 0xf14264536784c64ac29b2c52903694d060a5867d09bd4ca63f087eaa62b1ea48ba526d8576495e329830095b3120c56c52238b120f0235bc6b70912120c6294b5f891212045af520389062d5a8edc21b030e14948e2d26d0a91469e10d91da985b052433f830c962b2c546164bc189fa13ec5674b33a34e2f042928b32a34f148c2948b2c98f731ec8d384f318c2148c63451a796a614a462e4c7b89f613c463b852318f12c5627e8b1498e705942774ad18a462b42617c22102f130b660e8c5b09fe2c0260ec4f309ea2c1a58ac4fb09e22c525eec67d0d392e3e0a4814b171d042e085810704252ee60ef9223032209ea55ec21f07352ad6069860f26292a8611580b1018e039a54dc53901660f3c2334a978452473492b447584060f4423a84dd0926146253ec539259e4d0401546b798ca120463942d18e76178435685230da9063e5dc8c2d17ba4da453e8ab525ba063c168848f157a30bc35b8375183a2a8235bcc2d0a7a1be4338818f091e2f746168bb926d229f455a82d1185e2a6c96e8abd0a7a143460e8aa123fa0a9c18f86b70d724d9c54b82d504ee4dea60eca9b044e4ddc60e8a88985f237446d853d0d7a0dbc0c9922d0dee1be4322871108fa1ef41ef843f26c9307630c937d08f50b460c78bb917ba2ad496e8a7d019e034c06a93670c06123c10180b70a7a236c46e8abd05a22a6c1b791a724590b4613186b5031a471414b418f97722f7455a92dd0a7a29f451e8a3f158231ec112818f040607ec06780d301aa2f84168915d03ba02cc90142d186de0dd461793771891063e5dc8bdd156a2b0429e8a7d26d230b493d92dd18f628fc51e853d015602cc60e847b270210fc1f083df0056063c994836f245a1be416893658cde15d2994c61904f60a9260ec22517c249149808c2f26ee31241ba91fd063e0cac35b850d05aa30725eed2d717b9491613c8611265130b69b28bdda70e2ee455a822b248a120c058922701ce0aa461680b705622f741318c410c064e1414b538797722ad41158bc318e602c491382a9185e039c5f08263016e0ac49788c49270b1f249c1c2270fea0e6255acab5158212146394ab5891e120c55a53818c32035423e4a7d94fa2f0a9b4d369158212245555369891e122c6325289819e4a228d3c1fb22ba077405991a6a65b054499652b984c64ae29b2cbb926ca4da415382a90c32035423d847d076a112c22785cb0bfa4dfc1b78193245a488c0f0823f04524e04560848b05de319419e83df059e15d29c0c36f032648b40f09223045208fc177833d059e15d41ef915b091e2aaa9bfc47b01aa18649bed22105494dc60e380fca6d34d945dc9371133e0ae429e85f5045a1d141ba915d04ee077c0f0831f0656063c28682d3183a4da422587bd0e3212fc37a4c1d97862f846178c1d26f7098c15e906aa6e70d249b9839ca6f3089c9bbc2630d6a06341cc937586924dce3f487f6a6e32ee44cf836f057214f49775365a6da4d94980936f81021f1a9b6c45308f54d965dc80b1057217d422c80ab06ea09e49b48bc317c24d94617536994fa4d9c9b2848f15354d9e2478a8894fb123c53e536584c641e48378fdf205a15f402084110b362e1e5c383c08f8f173413c47c38c06098c14587c30f8e1f243fd829703d249f25dcc2b517714c0e8f38296a6030dbc9814bb98e860aac1598bb9154229f4544822725aa2ad406185fb0a7a18bc38c86f706de0e6454d93010fe94d8e35a92ae977317ec24282b305561d0c5dc936526d24d8c9b386bd06de4dae29e86f6a6d3472c6205367a39630b29b2d1cb17b92ee68e58bb8a6c702ec112874304c60e643fa87c9052e180431752dd8a624b7296ac74325a94d7e131828b0f861f1c3e487fb26bd4d862fd862ea6bf0a5c380839ca6bb4d7455a848115554d76245848518a54d6e0c9922ca6b31fd41ce5323a646067c95f8360a6af1ad499851db830a1ad4292834923b606d2954c3c50a6e1aec21e929524de145c22e8203094a17d49548478a6ab054434081f50fc60c2a9a9c129026a00aa9a8c49f09d54d0e9a1819905a54d3e2c58674a69b013c12f534383c64d0c16a534b8baa09ea9a4c117042a06ca9a3c6ad0da94d168ed81b2a687193428d5341831e04b40ed533f857a475299ec2bd068d4cee08082d2a6730594276525f8a92497c36941f384c607ca99bc2d3057a427a222c445093e4cd638b851aa6670edc1da8518a663098c8fd91c5a38a0d22997c19303b9473629c820102ae055494592cf23994cb6340830a888b127c28c84eb088a0582991c4452643067428e531b803e050298cc43d25b31c3438892cd8a3a080c3de52c1a57606d28edc79b0fdd47163f487caa37b1e343c44c0d809e166c8fb4c0b808602d2604c2030a3930163aa884a9807127c8ca4bf9813e2fbe3bc880c970f16cc549c7551009267e11591ee8a1b2a4c286822b133e2e1c0588be7a2ba039a59fcf3f01be3aaa4cfc5390a1b267c6068c05167e4b345f78219170e143404783990ffa1e6c5fc8c0b0e8617ec37b92d90d7a49a45f34bf9a59a2fbc59f8a930a1a02a4057808f133e303439f8c05043212242418bf91806032c96093110a4a302421e92950f7a1c4498d450d933e30346028b3f259a2fbc10c8b8707321ff43f9850d18161d0c2fd86f708c64b6435586bb23b5) (q (ReplayFast.packedGroup 6 0x10403b5433a85a38b2a18c5bf0bd150be8d291a10bd135e60208d7880ef0b9403b542d87220e4c32282f105a9466613e8dde80ef093431980f1075e323c11b83850f561ecc3d888250f0a214c24d849d2332048432d865d09f219f40a586ad0a4e061c10a872d0d42225c43f804f0fe607d43a780770a2150ae17293eea8530e441c982ef26754f9e027806684fb0e441c993e7008209f499d82dd285109f69f3827d00820ea4647859b07260e3c643804f0832221440688050ede1ed43aa806710de486c0b482dd276509f69f3827d008250a643787b310164f7213ed3e700824f5c1c88393072a0e3c16e82e505a60b54011856b0c8a09f46c98dcf284e092c140837b1c621bbc2645427a7be1eca9f3c2bb07220e4c9f382dd26764fbc1728d04a7cf4f5c6eb83af19a2323c2cd823707220e4c1ca93e705a64cec16a80231a0a18c42b5803d04fa21bc6c187ab0f5216fc2e28de308a6374a9f3d3e710de00f4a12cd0505e636d29f3cc9f0f5a1d543d98637191e166c1ca838f009e00cc20f93e6a8470a1412554218b7e222aa0fc50508715076124941ba36e17a2a0cc5e927d221aaa0ac5990c4a5052a0bc0a30a4e45faa0ac4050b61504e032876d0b615046668827f1b05503e3bb91b09bf716fc2de8d8d27ca37ea66ac81b10b5332666493e519a950362cc85b09023204421b540b81e20482a04c6cf22c5501e2b5827c9a6f03bc0788d2927ae34daa02c07300ea360c9f28dd2a80700d41e091eb00c950063b78066a7ff4ffc2be857b1a614ffe6ef85891a854ff607d874ea7f700cc64f518782962f748c38174a7f3014403353f78ad619d29fac6eb27894fce020930ba61609329f8c28104954fbe1c883931bce4f1c6cd53ed80e6027a9f5c7550b614fa63da824aa7cf01942d880d90c3a0ae29f2c391072a4f462eb808b04f920ce419884ea77700cc170886ea75f4ec444953a9980a16ca9acd2eb0b614bb632d93b110dd463e2e284369aeb1eac1264d6d8fba4d626a7c57905c6353a409c829102535a62be92ed10dd35962c38d6185c2093255dcabb09ea29726add1c10495355e06181f49aa703bc16f918e9a9f18d49ed4d218b0e38b267ac75d0f65331638e8205096612e428d4c8fa7a2356c6908d4f0072331422c8d750b064ea46ab8c8f22f6218c9f485ec991f4f446ad8d211a9e00e466284591aea4ea4647844d1ac2000c6b68d531aca33d26a7d3d11ab60e441ca93e51aea11642258cc51ac235a49f385b90b8a09dc6a74d69998a4ebc9e88d5b1aa633d46908d6905ba093c2c393baa7cf01d49e88d5b191e35b46a98cf50f5645ec6b2c4390a0a12d46b253af9a424ebc13f8d4ea7cb4f446ad8d211ad20b749f28cc5089a35846ab93e727d34ebc1408d4ea7cf160c12791b722fd355e6478d6d1aa633d46b486cf1aad4f969d48d21191e35b46a98cf51ad20b7414291ab0f5e467c4458d56a7a3348402085891ad24b4e16e8d79a5a64692647cd211ad20b749e893e51ab61624020824f0f66202c6474d579aae0bfc6bc53e59aa612ec67a518d8f561ecc3d7917b0eee467c8c68436991f0f042098c8ea7c34c3c0d953d980ea1ecc3bb80a2a7a334841c8838f275e355c6a7828104fe35d466286ef03ae0dfa6a9cd21007a35a416e93e11af2161c12693e11af2354c690858727b200f46b482dd0f661ec43c2885327a14f869f08d68a7c70b7412653e185f6355a9efc80b23494f46091865d0d964f429eec41107814f6e34b865aa7a7068c9e953af9a424f349e593aea7a3068c1c8838f06fe355a6a9c63527a2354a9ecc0f101de35946a993d787220e4c9eac10d0c9e0b6a9e9c6cb06fd4f461c883930c6218cc16d810d1ac94ea62df93a91a9d4f3e1238d719ae2027a9e6c391072a4f029e5c391072a4a929e4c1d106f14f1e32282d49ad335a469053c380e6028a9d4c391072a16e42de827d011635826b8c7730f5d35a69e193a91aa635c41708d7905be33d464780331ad21ecc1258589097e356a9e1d3a91aa635c41708d791aae0b7c67a8391071e0de41bd81d10dd64eba6b4cc8f006635a440593c31ab616249d353c3a752354c6b882df19ea0b849dd53a7882e0f026b8cd710afa4e9c6ad804110de1ecc40583c1082a35a29d3cd71278633d49d3803d10de1ecc3c281211ad205c464753c587220e3c1bd53c39ae21c5439184bf1af235a435486970a194f060408274a31f04848c7886e87b710342cc805107b54efe01e8121277b463c12653bb897e35e29dcc04124454ede31e80fb09354ea61c88393071e0b54169933b0c8a03a467a8d7905ca00f42c3824d0f661ec43c2885302424ea49dac16927671a5419e53b190a61ec29d7cd75050a33129d6c6350cb54eae375837aa7530e441c982d50c62191432d8d78a74f0e441c980e901de0b4c6a9534189f24d029d2c3890d5e21329d0d3a1091e4e8e2418aa2a7432aa42428c50a73f01043af83baa73b122c2408aaea5e71934979539b8d5e1b529ccc03d048d4e5e332866f24314e560ad8180a72702c411581dea723105490d538f80ce4704126538d809e00d4033938ba3d60ef28bec213021645f2942c67d029608840ba878b105e4a142705389833e1b1c28d525f8e62497a9c3c0c5018e00aa93ad27507394e160c286af068d4df63478314a6d3) (ReplayFast.packedGroup 6 0x161435694ad0e6213cc2788acf121e0eec0c3821b1012214c36b865b1616382c26384d309a204440d98793106e1d8442684710a212c2e2a0853f23da12c46d582e31a2d1b5e2a0853f092a18d470591ed1b55014e6f094ab00c6194c25e84af1a2e382c07884cf09a637c4a5781a51002200c40688070ef2467c02941a5882e32ca029cde1007e52ac2a0853f0a86014c6fe844f08a233a47158ce70ac61604223808b1b1e0a0c2df93ed091e17a2029c21b16221cc46b9823701e2378401f83a929561484640842d1616339c03a81a50e9e014c3b0888708c2176c36b4b0b8a8615046b982371bc20ea4a5580630e4a1c4c29f845b0c5e33a471585930b0216f43d484951616120c58c54af807e0474278878310122002a56c54309e62c3aa4ec53f00c61c4c3908e170d525272588d4ab0a6e150c58884850906297c15a8b20a957525c71153bd86960dea08dd3bd023552a61728d44a94f150429f948aa94b150429f854307de0fc42b1801d088d528e9c68cb2a9430d2c1bc549f862a0cf2a4ec4f31635492e33886f4963b492c32e4acb959614942948b1ca937133c6f852f181864bc2a4cd48b09912d8e2a0853f0a4614a45b15201a4020472031c06325c252625aec5410a8612145da809716b952662a18541273b4e74981caa5090a3132031c2b500c52ae6061860926051da63b98768955f1dcc3ab4063842215040ff854300c62abc635848501ce2ae2557c2110a8207fc2a18483091e039c5574063a92e388c22d84571c5637842c09499091e122403154998a82150c6358481090a018e6598d73009e018aa4bc5451c2d5256113873f0d5a148c1cd8bc997921b4aa49c4fb2923385ca43c41f19555216673857b290a337ca439491078220343b78c85198e013c27f8066a92300d46425487a90e339aa47c85310b9521e1d4948710be202c4428c84a91b16b430e85fea9170edc8f6548985ca0932a43c57b198e166c2d9948588323212a41c7310dad520633e814b0e720e743fc878d106221ec0bc84e1081a1a82a17c6c7033e0d82972c7330d5a4b92901c581285d18ee31d86af05952d7e1b6922c95a32d7c9018b5095972b4456551bb8e8646eaa3fc3bb28fb2a4c2d8529983ee4a6255dc4ff15754f6e2bc93daa8f70cfc13d482b8f0a20ac09084f9093551e602a825ca83f01d4a0f5477850a21c2745c27f1d15398e73182e105c6392a731ce5105ca398aa3ad18d050a160c12547bf8eee1efa8c6c0750b7a4632a39c56b04f551c61a59220a8df1c6428b546d8e8e1aa4a35c71f0c5d51a61d0837aa8cf1aec28b54658afa092aa0ac577282a518e975824aa8ab5154165546181be0292a2fc075013d516e2de94598c4a17a2a29c59b009e0972a25c075289551362cc840d00a20f62a25c5bd086d511e24e881310b1485e2df8283242d509e2cd934ca7e3107c931c6250b6138563dc87529b5b1e1c0904c738d2231ca674c42b07dd3386020824e99b300e40198e3c999333346d68ccf1a02338466484b719b133262c48041284e3324a2292632349332616e8ccf27ea33a42c480410a0a4fc46644dad99ba1624020824d0f66202c1e08417190535f63dc87ac9a030bfc1c8838f03aa511a65ecd2900ee513465e8d971afa0b7c6804d7d8b12010412687b310160f0467ec40f0822385267cc5890082093265ecd29289a1624020807719f2333465e80ef05be33f467693bd28b133f631a82df01de514a67ccd29289a01dc67c93ab19f93476440869c99fb33f4a2e4d19a84e093a67ecd1d19fa0b946d84cf9a79a517467c8d1905be36b267cc5890082469440687b51afa33e4140944a9afb0b7ca2d8d7ca8bb16246bc545b85025122a2cc2fb07220e4c1c781230242068c0b4945ca89b34a403b839107260e3c6cd8cd11a0a00f416f80ef1b6a4f346c1945928b6378c140824f0f661e140918121034605a4a268de705f651761be86690679513601e80771b3603bc16f8cd1279a360c140824f0c6a5132a2dc0ef05be4eac6f3863528a54eae1c8838f275551661c8838f0b0e160c6f38de327570bec9d554578b0e18d412682c928ab1f4c3d55453807a161ca26824ca8a31d843fa544f84324c42a26c391071e4f4e3d987b10f0a214c09193d30cb9347617082df1a39511607d9444a8971624020824aa8931624020875f2349511e376837ca88b18f424e544382e2019a440c7ff1101510634a85b29a5334a4696543f90be202c1dd486990a621a23eac2cb0faa1e9aa1ec7390d3a50ee44094378ffe0e729efc739073934a603b8d291a6233041c8838f27be50dc9e48cf0a86f4f7c077943b10ea50f46a5863505c650daa1ec03f01de0e441c7837b06f250f40d1880d0f0e047464581711a7550ee01f8391071e1e14405943b1a960deca1ec6eb0786351aa1dc391071e211ca1cc1a306f14f7e1c8838f05ba0be417d8cf11a9603bc01f8635286e21d43c2812303464f7c1bf54378b0a00fc1c8838f0cba1b2c1bf81a302461e0c40491a4a7bf352c31a8585007e0b74365865d27be21d2a1ac2ff06f91d8e3b1880ca867013ca01407780ee3304a1982ed1a5950ce9eb839107264cec16a86451a5a0e441c7837903ae13228ccc6f308b61bd213ed17104b901de15d80770b12161c9f782f11bcd01de8cc942904fa4f5c68a8e092866)))) (q (q (ReplayFast.packedGroup 6 0x1b2c681834b05ea0e02413c645001e15dc141921722fe0cfc3658d0305ea0b5433a832306f90bde322810105ee0b620d2c3a9241a0a140d2475f80ea505a36bc4bf00c50f0e2be91a5034b00e42be875e80c7023c22f400f80c6209c1e18ce7034a003c68b84bd1a8a09fc6c794ad08bd003e36b800e834b209c6f08d450b12385c0d2939e8daf1b5c70b4acf8b1233821e1c3c31c2d26862418c588787003c27a8acf101a1ed44018825001e05a44d08043162235141e18cb3028207446e44cb3904e37842c493e28787018c25b8e0b01d204041e14b11904e52ac6f04acf904e37840d294ab0779268668b86d7001d209e031800f097e385c68b86d782e232ca1ebc0550b420f621e1cdab0c7a126a031ce170786018c6f084571be10f0e38987211c2e1aa46598ce7001e05a4108854103fe039c06f8aba80c752ac7178585234a202442980630c660f5c1e194a90cb50f0e717806307ae003c3198585234a200c41280f10786126a1ebc3d7001e13fc70b43d79c5e018c31983d70b0a46944048853101a1de432c865b0dae345c71182dd0d9637241d081d507051b5e29f85430a0a149c3678dfd1c5652b422985cb088e363c673806d1622028a031ce2f0b0a469440488530a8214fc70583b723da36ac31a8e170dae018c32d46d789fe003a1ebc00f0e261504390853f1c2e1aa427f84f518ed0f0e27c8e1680a7052c11084f50e6249642a4400f87ae37f44d085bd0dae37840078e2323ee382c282881b00a638bc319849d001a001421c88170785014e8fb8e0b001e388c1eb8dfd0a0a1b5c6f089a1103651146d58acf1a2e014c8b0481b8b7a209c414881b101210e400183c280a70c9402951f793421b5c6f085410a7e0edc8f68dab23ee345c01f80ef29360f0a8fbc5410a7e0edc8f68dab001e388c4d086d71bc216040298129096e12ac7178e170c621b3c0d283bb1012214c32e806385c23512007c00f1c1612c4a4b8d16801f0f5c6fe9421001e527440189a10dae37842c085bd075a018c5678d17097a38bc31987a90b2647daa10d49d100645ec4d083d71bfa16f421c94211a2e525ca518e0aa92f1b5c6f0803f293a20343c385410a7e0edc8f684af1b56525c717542187ae37f44d085bd0dae3784a4e880322f610e403184b11c16125ca1094ab806a32caa4ec9a10dae37842c0949ca947018c24b94a319655276a4e83baa947268436b8de10b020f5c6fe83ad006a104c43e88031ae608dc027874e96771e1c08e46d79676382ca588e2f1342176c1eb8dfd00c61c6c38987210a7e385c35486d70976388c37885050d9e13cc63f44338b7a14142194b3b80a608340ff84b503011e9ea0087a69343014c10681ff13422ceca578de096772ceca4ec1a51c2d2ceea518d72934326846738e2b1676116c711519d8eb6202259dc5211c5e26846738e2b08b237842c2919d1a8a01048d2880910a62cec1708dab294e130259dce2b1342339c0298137026a04cc1eb8dfd0a7e52746d594a71c1618cc282865d0a522ceaa4ec71b040e0aec31a865d0d9637241c1838106c602043e382ad0bdd46766f08e2f0a8214fc68b84c9007e46741db91ed101a36ac3c3949781de0b8c09049a19c56525ca588de1007652ac71185410a7e268470583b723da12dc6d58d171c2e03bc0d6949d0239268602994ab2962378401d83d71bfa388c28289a1026e385c0d283bd10062094a228dab22c2191419492051b9152c6029820d03fe52be25f8180a95712f436b549d8f06069440483bca92f525c71186d71c5e0f5c6fe807500c61c4c390853f097612c46f08e0b1c2e1aa401d8585234a200c0d29421092e13cc2158c60a84335cc11b83d71bfa0eb43a7804f196547d63658b0b87420dfa1ebcb0b1c160f5c68b84b1295537c62a28e229b5b0a0ca1047758ad612aa1ebd49d19ce150429f83b51616382c8f68dab0a860f5c71585cb0896113c2238de11c46008c43b84ab0c8638ba1ebd49d19ce00dca568d8f00e6150429f83b51616382c8f68dab01de0a0c1eb8de10892388c0d680a30eea1e0c08e43d7a93a339c01b85410a7e0ed45858e0b23da36ac077854307520f5c22380230956190c717920d05c636b440643d78b020ea4a568d8f0b7e5274673803700e6150429f83b51616382c8f68dab01de08e403185630ad612ac00f920d0ea247d4401880d1be21d3c3c383d702420b143d4549d8a8214fc1da8b0b1c1647b46d580ef08a638ac2268de10b0200fc8d2949b901a1e1c09082df1a892c2e031853f0a862c2c6738083089a111c2b191f78a82150c70b8ce929352c2e6a28dc900a62b3c68b8133161638ac1428583295a363c2df949d0ee21de43bb881910d61ecc90b85ed23560cfc8fb54ad8a7e150c04585d7088d527601c8b0b1c560a149f680df196547de16e86cb07420df2640c64505b12c2e29f85430b96112c2238de1011600ec6c78b0b077a20343da8b111a8a16241254b1184fe3512585c44b1bc20fe41fd94a51be12b3e08886d780a608340ff818080a7014c70b4471803a02d2029d4ab00c615042a18053076212ec25c84ad08ae115422483c51a2e38bca4e8e0b19ce38ac6fe86d7075e125c267803700ea16f42bf8df107de0fc46b98593009608dc8fb4053a95614e4588852100c6320438987211bc2014c717949d0d52) (ReplayFast.packedGroup 6 0x23c007871303fe081c39088671a3e1aa434b86d71a26076c6e484ca8daf52b467d85bf047237c42bb83b50dae12b46d58d0d075e33a236bc5410a7e341c26383a9241a47b440186d719fd219e0318751001e364443484af1a1a0ebca568cfb0b7e0a0c2bb84b91a0e219c90648698ea2151468947519b22325403194ad001e349c9f48d410ea234cc25a8d391a7a21a425f8d4c90d315dc34b86331b5a21a4a0b47519a7a37cc6a6803b0b7e0a0c0398577082a458c1e087511006203419f88250ef20bdc0518d2b0a4e511425b8d38a7d352b469385bf050615dc25d8d33007634f420a93e88f3b1e74428521b9526486aa0bc6cf0cb14fa643383c09be70ea46d691a12419364664a8d489b0b18cc32d4c9580c6003c64a8d851b2237cc2cd8d769be7150c2be94ad1a2e37cc01c824b0f661eb43bb880b0eaa4fb41e085b101b2379430e83c527414f8e01181409be70fe4a528df30812386a9d4c04f113149660ef81409b23018c64a8d911b0931f62928c7c9b23003c2df94ad1a2e15f4a2c80390afa4ea26c2c063192a52b401c8d171b22003c6c28d8b24b215f431285290bd64ea643587b528453616007857d295a11246c28411273d496601c857d0a7e150c92c87b30f5e1ddc8cf80a300da111c2dc9458a7231c9410892ed854a0ae292cc0390afa508a68bc28504fe364264ac039001e15f403194ad0a7e150c2e5844b088e01b468b827f19f636149ee880d0ef249640d1809d01be325292cd4ad1b0214fc225844f295a0ed438d8541040e0be471183a10dd60de426091ed06c5345e01c800f0afa496440693dd1a2d496601c800f0afa4fa268bc53f00c6150c2e5844700da112c01c800f0afa1efc68b80390afa027c247848b26b2092a8fbc525177d45fe08081409c5f03ec1654e2b88d60f5a705ca9307810ffe20c887c80c7382c03183ff011e12ec2304e0b87fe018c25d8d091c15385e2a9865a9c1712f4705800f097637848d28e171c56374270bc00f1c2e38ae0ea86ef1c470e8417c83829c2f20143aa8e171ab2166c9c88dc09c2f1a5c6e04e0b801e12ec6f084b11bb234cc6db81d50dde12f46f48ddb0c661a5c9768dfd85ba49726f0c57d0af634ca684c03b005e3282673c5cd04f512662e287a8885f166c69143ff80c6003c685842f0932341c2bd803b07fe0f04401880f08d6513464446d784761ea431e86351a1a12bc68f4499801e1c4c39084990972347c68886a90d2e12b467384cf1a1912662048d10885f342c031800f0dae10bc683849908aa346a24cccf71912013c01784ad1a1a08dc03a83ad1be215dc2de849910ae4fc224cc74f09321ea2674cdf10972347c6888633100f1a5c9d4442f801e2c6c685803b0af6018c6f891a5100a1d5421786cb100e346c3748d1f0b66338634b8d1096bb013c6704807900e467c2bd85bd104318942f2442f9a1600ec007857b234a200c8bd806300ea10bc4108436963710646444821900a1d542bd8df10822120c2d8442f8076003c2bd91a507721b5c68485b90b7a10bc68d8539082220144108755001e15042a18b5d0922187458d85fe96bb37c45ae848f0b5a13cc6884b1b8ab233a236bc00f041a1c4c2a081ff0e4214fc68886d71a0e060425c8d1f0d521a5c63b84f516351b5e0078d110a86150468480751be20ee42bd803b082a0f04401880522f620943aa84390aaa16e42de8d1b0dae347c2c586e9095e343424e80fb19d233fc2b282f10cea1a54a4646d780ea00ec007857b1a2210541e0880322f610d440287551be21a5c24185ac80c7023c0ff82070dae018c68981db1bc2132a6f8c59b19ed378668f800f0e261c8468886a90d2e37266598dab078a363a6d5c4211911363e2928b589967150429f8c7709e20f146304c718a7e150c202846b189d018e36b8cb300c6316c6c784b5001e1c4c39086a918e212d46d585051b9230761e28c1c9b9310846534dab8a8214fc63b83c509e23072638c53f0a8638142828c71078a12046304d8f99661b5c0318c5b096a003c6c786971c0a1414047821103fe14fc1e294931956039c06f8aa69b1f387c70785050a8214fc27984fb078a315a62dc5451bed30762a0853f18c2316c60e852502662d621eac49707aa1d3a6a2c57b083216ca68bc59b1ab9338606f940299671b5c0078e270af232cc6708d171bba469440287551c261a5c9c84d17801e389c2bc87130e421aa470986971a2e10846574d179966339c6b78caf009e16cc42f863709ea019a673c541078a316a670c02f195d32ce2cd8d6e962317342ff47c1903e1de404e475f9a1a207467f46d78dae344c685808f03fe081c0ed875f1a36003c3e087ab16220b74679803910dd2c46689808f03fe081c0ed875f1a36340c413c6eb24b91f066818825011e07fc10381db1a16344c3e082f519fe117c2598d0d103b1414a2247c18dd620948bd83810f823434282941f288a171467f834b19f51f06375858b0e361504103853f076e47b4259864306c6341c6889205047a17342bd803b234a105434a85750bfe20142c9861d0eaa16b23afc075001e15dc2de87c11a1a12cc683803b234a200c406880722f61de48cf843919661d7a3e0c5bd075a003c282941f103e20748bd87c11052200c4319445241a33fc683858f104e33ec5888cb3850a33ca588c57722fe)) (q (ReplayFast.packedGroup 6 0x173e2e784469567122c24484811565444e02b82129d8b08ac06382129d67444c7598ec5080a3aea759ceb32227104c8894eb39d8a3acaa0bc407202150262cd825ca7d34fa486882e51f314fa617082df1f95444e20f840722253b1620883fb1d8901866ad80609993332466853dd840e08149ddd2f305b14e4610f8174920714942a449019202240c2ba538f8432088c10f8a469be313cc6f8531589ea28ba988c2bd05d54c2e3088574a4c71c643de525984361cfc9884d1980823462915c08104f547b638887190de146463a086a89c03061c6f94dff843606ca6f9c21b036937c639b8bdc9bc318d41644dbd8a7e2d542948c629b770b941718d2a904f0bec4134d9585e20b5a6c8c4831751360607880ef1b451c1e28787070ec1190e32184aa9aef148c9724d638c8a19d26acc03d2322093264cc2df193135462c585cd19f5331e417887896371cdc8ed4aed8046005c05a48859a4615f42a0853f15da1d7c4428d67076e47b425b84b51aaa35ec6b58d5d05c21e9a442cd811af618cc1d78aed00c6331c2be82351922126458d84531ac635dc3d485b90b8a3544040827b1ab21ecc40588849b130dbc37a4d5999224eec6aa834b1ab135de0318cc71922200c442c88508b2357258dcd811af618cc1d78aed00c6331c2be8235093235dc6c487a910ae2c6a6c4c5b90b7a458c6b14d81875e2bb43af8d81097e35726c0caed19221064442881d100a1d5458dcc910afa12649f88d7695db35ac6ac811103fe08340c08c9102e200cc38987211aa635541768b1b1af61aa4172869715d92c6e64881710066354c6aa82ed084215f424c8645163616c42d98695240a18946bb4b1b992205c40198d531aaa529c6b380f105da0e84210885f0f0a18dc08e806b034603641bc838306961bac58d93909abf4d641264cfb8dd617fa665c1d1181531f601e948898e31f4c11d87a9059616e4a3d4c1d8cd20e0a3c0c7670f012c6e39287130c5d21768cf85e48f4f010420a930a8b331ed49dd442f801e10bc24cc59b0b32164c2a085431abe4b841f7442f801e10bc3af82ef0202207403187a719de010c6bd8499028207446e8449988a63804a538e0f075e15f411a8169197600cc02780670eca45c412e9427051e0c0c8b2936f0c6212646ca47a7885e1d7c031800f163605a460e87a70b9a4dbc040828f04f60d2c6ac8c9d0066013c033825d100f45c43b247a788a6003c2be8235294e1e9c6b38d631aa235ac1d786330b8a201a3d3c45302d2003c2be8235294e217434b8d891bee381465583ad0b8a18cc019804f0f4d217600785b310ba214c19282ef0e36081c8b2933b0c620d840e886590d96388a60ec57d198e337c642869719f52c6e217875f05de2c6c3af8101183a003c0318c7d1b02332a60ec81d0ebe018c00787130e4252146698c710d52337c34b8c1c9b030404a53871b040e010c229814103a20d8416c863108b236f41d7857d046a36ec6db85c500824c52665cccb008605040e88d8098fb1d7c080806303fe081c2e6936f04ee09e463e834b002a496258dc75f05de04040318b1b198e010c0a081d11ab12c6e147800f085e15f43af82ef103a1c4c3908b1b0d2e1aa42d9885722e2096c18182a706792c6e3af806319be0bbc0808043028207446e0442f903a018c0078cc31a9a10bc58d936f051e348c21785791a7a323434b8d1b809e16cc37d825c9637114c69a8d270b8a08e42bc94a71a7218cc1d787a91006323444284591a6520763af8063001e12dc58d8d391986114c25f84bd1a6a34cc6a0857b0776200c8b88825103a34ac17b8d230b36364438d820726de346c1b04dab810209e26c8d1611a460c0c6c84b1b8ebe2c6c6388d1b097a3712638c75f00c631f46714b1b8ebe018c58d8cbf08a636ac6388d1b1b7536ae68d84b71b793646147825a9a371bac685c1d11c4533ee019804f245531c62828b1b001e15f42a0853f0a8610ac6278c7107e2012c2a28ddb19561214a014c718a0a15146388dee99c300cc027938e95d313cc27f8ae8997f52146694b1b897e1d7e031800f197e33cc2be8ce11a362c6c67d84591a0e01041e0880d0f6a342c3af824c9a17003c6f88cf300c632fc6708d1b163615f422c8d0700820f04402875528811d7e2298d0b08b2341c2be8b1b00820f04401882508b6344c6c886430c8a1d7a6c8c2dd240a340a58dcb1b1b2133ee68f8063197e338468d800f19e633ec6c8c4591a0d33ee6c884531a160eb42be82351be201041e08803101a1ea43da85b90b8a33ec040827b049a0b846f98cfe99c3003c679857d00c632fc6ff8de11a3e338468594ad089a33ec2288d070502344c2088041281133860078dab19e608d46f0800f0afa37fc6f88d1f1b220eb442587550c4a33842d64de1801e36ac6f051638a7e150c04184469bff16f42df8d0b295a33ea6d5cdab1a213786679800f1bc2341c25c8d130a8a34426f9c34b1a0537862be8df100820f04402875524c537262ed845c9b5b0dd405a4d918a8214fc31986351a133434a458cfe99d3196ca4785ae99af486c1dd4c95999652b466b4c7da90a12ec6694869a65605d2433cdff0a0a38323a8cc7d16dd1b5e15a85fe80c7018c64a86d70896342464680df0896003c6f08d3308224f74406876f00ca013c69146d78ea234443a88d9100c6) (q (ReplayFast.packedGroup 6 0x186aae2c11729f9570e2d283f6ab8345c4a1355bf8c8a0b5a30dc3b50c3656f60658478988f149462355bb818e016aadcc67d1a3956de25184eaa26344c420f84051d8144c676a8407226156ce11395b2ab6b03bc3a755b38436088456255b197f6148c5fa5507aa0e4072ad7d12105c242aaad6d339162956ae39d94fcab5316941f755a780420074009815d00b5461e39c821f230d128638f84ef09420edc9854c158296052460a5543aa92550aad2c14b2a95562e322958aab47568cab9c4fb09e6280a0dcd573261e06e25b3c4f116cd568e51884f1142d568627d84f31865567e33791ecab3b1604a01559b843255ccaccd30f035d186e2b3861aab2f01fc03e8212ab2b011405a55938ba209e2ac8c0870425563e15d91d4ab1b0edc1d884c0ab17193c263558982ca193c18a558788323902ac2c23d047e27a4a7789c0ab0714ac28b5215a2ce4e6a8f4c143062921fe90a8902853719fc1c680c31aae1f4443f884f0536028434e86b10d66094c2bc91e8a3b3067c8ec55398cae1cdca9c51938a4a061c8c951e38a52478c9b255818ba209da8ecc52b23b155fe3ec9310aafb120c57f44a1894213ba8ccc7190e224662abdc23f062955e64ad89590ae955de2458a76aaeb00841f9557384320e72a4dc35d29360d7aab8c19b04f155be38c87112ad953e639881170a5253f23c4d4f90f1155b62fd956b8a6e1bc2ab4c7190e3e0b3caafd55f0629347655e86571a39559e25084eaaacb17ec37855638402461230dc56d0c3555861e284caaabf08041b1555d894a10f428b555b80860502aacc5c70bfd555e05895558a720782aa9c5d11b55554638c87112a9f14dc37a54fd842a152442188410f1a1e54a7e8174aa7354e42a45345a70a06149a2554d8066470ca47554187ba5502985c6152615552e10f954a8ccf1c6438f84a10cce1942aa5c11710d155261db83b309cd18ee31d865c8c9f08fc1db864f0ae923a647288e90ae925a64b289690ae91bfe34081510e321c7c41887e10dfd551e1718ff2aa8b1ad40c6850e977b13ec2788bbcaa87058427646ff89be4cb424982bb0ca11a8e250920e8d3f1a8c37f869eaa831284273553f81ae084aa9ec5310a3954ee0ad935094ef29dc2408a74aa73210c420887b10aa1a74381921eaa6f021413c52bb8d5a061c36992bb0365465e396821f232e0e6aa9ac7e90f4154ce3578344aa6321ec42a95298cae54a2a97c0f11ab154b629a929caa570d2c13b552582a2137aa8ac7110e3e1aa2a72c48f090629da8f1d1e30a914fa69f495152a4a40a2731ce6329c954a636887030d39549e42a9482aa4b0b8c1728ff4aa470da41b982d8a36b39bc1708e9a82f346d40bc55218a52475aa8fc201062954760a49440aa370194a8cc7670ea5138633e84e0aa2f05240ba5515a7d23db28f4d1e90cb9469602091a4aa2713f427f8c38a37b46f40ba532b843e045c9958176aa2304241095197a32e1fdaa87c41f20f109f613e87aaaa1b0dbc37b54798b4251e2a85c4ff29a554267bd82df2079541e7df82df2189538e08494e2aa0b20e43fb47bf80721efc9f6400380721efc00155039cb60b7c74e5501830e4b049a354558c6a5152a7fc2df1ce9398e7318e5d05be3a7a0bdc17b1cb106de0db81e503711e7601e824a83cf1e749b2417b85be3a6a0bbc17b03ce05daa7ec1ed036553ee1728d18a9f31f84a20489581de2252a7bc53908c953d62908466a9a301fca6854f383ae1172a78c5310de153be0cf8362a9db47ac03554eb9cd6107c80e54e98b36514ca73c6fb0b6153967318e72a99b1ce410f94cca9c70d3416c54e189fa13fc63254df8a56127c26054dd8eca0192a6dc4ff1635536639686570d39535e33f814923e511c60098470a9ab13cc56d54d395be13d45de54d1838202d2a5ec0432979533e08b8b26a99b35b4616521384d6484c9f654cb8062399aa64c35104f5531e27d8ad6a98b05d40f681aea987040416b54c181fa0502a5fc76d00c9485635a9214a97b07440a080230169029608584aa814319fc3504003814a000c05054bb890a2edaa5cd1eb10f952763ee949ca96f202c1ff54b5861e041416b54b3900e0192a58c22b03b1001e2cd84110b62215c42f91711016001c1e054af8c6a52ae07782caa95351f41e054a382460034051549d90f21a72a4dc08704f145d61d4917480c300cc030541d8b0650728c3c4f9230d332603b8cc8a92f00fc8d247a78af61e9a9f8c57727e1520627b9480a8af0b84a2b5461805e51826a9c03d1aa54d9610d9364a6471b1c99151cd83f247329eec10927b9240e10d89029c03149470054238072508a67dc58b19f546ee1c891baa8ef08d4a3b549380764692a2dc57728b5355e1c68d56a59f14e4967526f8a6e49ba135c28304d5523e019946499b3010466c548d84320e6a94ac53125294b6e29992daa41b0ea49064871846a21c28b5c53f22d535ce4428d72a91326542408990a90b08fc11e947b86f60e0ca2cc19306c50ffe2bd83fe9a33162468c426b80e616fc135544d8b0a4e9a969c04125a52f9e1158be6a6731a4499c54218a5e5082a20c67f0615508624f912c95632ac455393a1890a313a897cab3274144b60ca851aa25744bc896850522552ac624584811561100602c83f087f7100476083fb1d6d507e10081f903b5) (ReplayFast.packedGroup 6 0x47261ee91c9041211f2b2bd45f2316512ab2ac2bf06151e3e617878f23fd13860a584f909c1594e1ee8428a6ff4dfc15c543b8f1e49f277fc737287637c2035c7410de101a677382e31dfd0006035800100d159462e58446ac9f0fbcad4964d8b4e1ca2b25d20b03b5190e265864309855916111839c823700f408d5575ac8a11da4adc5692ae925664ac895b005559262ac85630bfd591e1f7964587ea015c3de5643842e025ca804bc98e662f2455e56418b9217fab1fc53b0df158f638c870d0c5d4dce1b986710fd314dc37c47cb8ce21be20f4c66923210496131873d0c06049414b81e903de4dca092c7cb0f921fa43fa834903ca49f208fc125000a047ab1dc235009e58e667a8246a267452c2069132ac6f0eccb1b4c4b8e761cc462553a780624e9ab07c5892c1d44a62ed912894cb087453255678d12559aa26c035289954b6019886ea847160ca11535b8d7654b2351c6890d4545f61b7935a87ab0ecc8be43ab87560f523eac23b0fa920ae078882aa50b13cc9424445a666111296fd33325bd542e09b84caa9ab317c2928b56a9a7534ca8594d4ac6f16942ba56358e6e1522b19d1a107754c5601c93ce9fc33f8498a890c9fc313fc2798900984358c46104f219e420a141418fe09e433c841408f029d17409c7458f5cac63423478082811e3d4236142908cac5f18946185589ab124652b16d0db27e63feab15c483141d58a67ff8f4104fe41e2b13d22108bd58965a496238a4a30d29f9c58927e558860d68123001a02727abd6211ead36466c88baea11b0a0c7ef4e37a11a38dab10d2b71fc60a0c782508d85060a147304f57a11a3d5c13f901eac3f08bc073561daafa2c12a40c21f2901463e03d918eac3709fc7b956198b0e580ab0bcf3d1ff609fc83a54b3809e52cab0ac073035a0272b09c58520514b4622b86f0959f2b3c96893b8ac2315f48a9560f8b0215ec81354458afa160c2c491249d2b18cc31a8e949037206ca22560d8c6a1972b05c6330cb9205e40b8436a6ef2b5c57a8af115c24ddc58156098afa4ea2b03c04f00c158167d984131cb1199e3338e8108223a22333c41f0ccd38de71b82811c693a2e13f90949c8f391c7458e70ac07013c8e152b785024adaab5c04f2ad558068a4841f1dad57fe2c18577203955ae2c191c38066470c12651df88e6477aa76c87d006a53b214dc29b2ad54f3e039827f279d57f601e8e54abf7160c12652f98b7e0a0c03992f9013d44a62c09128abeb3abc885900121c257b601a83ff25a221baab5c7190e225546338956aa48f0614a274c3f843e49f2618cf41050a3ffa610cf4320f609fc8004be784c64bc25e7c1870a4a37fa5a3c57d0f7d27c62928a0693db24dc2928a3490ff16249cf46678826420a328c6510912120c6184651986e120461f429b8cce0ad415482b106660c6419892470535186e058853d17cd0a6e30d829b0ca21c6438886710dea0be4ab046518dde2d1a14dc29b0ca2544c57e465189fe554214dc29b1892122461c429b8bfa1c6438886010e3e554429b86710dea0db417687370536122424189dd18222d2460f8c31071619fc985887f0ca2129461a429b8e6e08841b686cb05ba1c643008bcf182627bc4f889ed17462d34610838d0cfe05240c2826310fe0a6c62295ed187d554657d848915e9199e333924786ee02c429e95d68ccf0cc43334adf88b6039a314c73d0c51199e9708666920b166c6b448f595be13f45d84667a48e23d42fe82a9056a186c2e3871f0666571c58a86710a6e554417682f90cce132c2ba8459120957b6aae930aabcf10f423c524ba5324a52923c8f5056256cc15a85c70e320ccc1cc87fd108a14dc9258cfb05f2132c39f924708b2112caf392990a3a240cafa8c60abcf2db42448b58968f1ba4aa848f5a5c21ce415895b3073a17f438c87110fea1f9c5a386710a6e1bd41b688f4920b57a42d284ec91eb1a54a638b1505520ad430d85c70e3e0bb417c8667098a132c24f84592bd213b42d2857509fe23ac47a92b912092d1e18c8b4697ab02a4057815c8f7f09fc3df4b47abda14843fa87e70ff21e3415a82b12b660aa42e385db0e32492c67d836d05f257ec94c8b470a4a57d4265844b0a3a2c0c6138c1717aa317c5d681490f8606b40ba4b4795a24a54af38489168e2cdc59792b916d157ee29095f988b2132aafbcc4f0906317aab8d23f2ae248b2afad5f1035a57ce7df841f1cad57c67aa95ef883e3902af6c7fd108a491aaf5c27f203557a60fc820901cd492e38c87112495579e5aa8b45166a4ae459355e58cfa136aaf1c4ff158d531e27f94c6abc30ecc1d88424aa231ab40c385270a1d301638c81972a220d8a4bbc97718091fc61c4867f057a21443f287f12bbf51040f683468d3f195c34f8abc951f2a3c2408a8cabbb195ca4a4881890a30c234fc8810d3d576e44094d8abb3015412f55d7827a0782aeac13d2aa946b639684ff2359569627c95a4a9f313fca7c5215a42a4ac2ae9c78710c15746aa18b148373045c0dc55cf830e513a532c21f042a2992ae6c3e900b5531610a81172989356e6ad8066956f120455b55cb8e72566aaa0c71f2a824c2a55dc1691575040e08184c0ab93468c17b84c29c5f18d471752b58e321c4495a557d891255f2a88c7270e4a0414a8855c7942a13f4486461b8766))))) (q (q (q (ReplayFast.packedGroup 6 0x501443887ab12aa2b4c1d689451ba64f946c1833106660d041a182930522239c4b3821f0e72535a569cd310faf1f5c6474955991e08dc1ca838f12aa2de4128874e92a350941c9839127aa375c1d78d3100ee00e4a0282dd12a2323a526c39307224f546eb83af1a62323c03b8039280a254607887d7ac76327a123cd31191e08dc1c88393072a29343eb8d05197a00f4a028be516ee25441288ad305ba091c3d5874f01de03c46cd93d51bad2b4e3eb8cbd17ca3414698839117020b7ca1547d7949a34c4647823707220e4c1ca8b8916ee254412887d7280a00e4569933b1702366c15f874f0f564ffc1254ad3949a323c1ca839117122ddc12887d7280a08dc698803912a20b7412387ab0e9e05341c78b9302220cc419982fd1bbe2b4c5cd8de7043e1ce434b88688faf33446da8391071e1f5a5c4c391071e2f946da87d719a129361c8839317122f9403b8cbd149a366a5f2cd31011e0a14a0893cb1bc529365268db51a622f9417f8de727f6515a5f2c39307222e246da8d31071e2f941bc82e103a2379c66893ab050a378a526c393072236d46988a4d1b3603ec0778dd71a0a0be45f282e1096e379a526c0e907220e4c9ea82d305e6375c0788d049497160ca0d942290f3166c2d847d785f24f223b5c4ff09161fe443d88310f1a123c39b84e1029659746f88c2f0af201448bc45ed8b7e17b23abc7571a8108e611c80730e9d1d661e28b148eaf003c3b587591bba32bca4787af233e1d5c2268df928b6116471247598fae32ba3abccaf19c61d5c71385870eb237e4a568d8b0fd7037c3df477397f221f23acc7571c4e161c671807500721dac3ac47578ee61d5a3ebc76b0b121e0c9cf4773809e35ba3abcce30ee637e4a568d8b00e61fac6ee84b31c0e0ebc3ab477399c60eb403a87eb1bba1d5e3ab87d714991d5e01c876b046a1d5c3b991ae8fd700e43b585890f0621f44068779235d1dae11a876b1bba0ea402085890fd632bc43c8df91496338c03180750fae21f463892649497292c43c876b08b931c60278d729497292c9b7828f195e1fac3b58ddd0b1235bc43e880322e2514c0074a4b90f237e465787eb0ed637742c48041075208d46c5827f00f63714671887d100620343b78d6f009e35d4a0180670e9e0b7406c8169022652f46894879a95a362c140827f1c4a114c67147eb8ed6292c6ee47838832003a3b5c76b1c261074657476b8fd621e47128583050237146c58caf006635bc02784bf1a261f5c1d082fb1c2605c403393bf0ed60b7c3c18da9023a0d2ca1c4a4d897e344a43cc7eb0966381c1d7823508b2338c01c827f1b163714a5685cd19f637e430e800f1ae6018c03a857d093216c43eb885718e21d3a3f5ce2710f2362c140827f1c4a338c3f582e505c236a46578e13083a10ba40bc81727711fae6c584531bf217141d68e270fd6161c11a8caf006629326bad3f31497104c65748799c4e52b46fc88791496338c03a82e5007a1f5c2c382351aea52b46fc83ad0e9e35bc638c04f195d292e713887905ca1f5c6e294ad1bf20eb43f58587010253646d49531149631c2a98c2e5007a161c6ba54d981020b9401e94ad1bf20eb43f58587046a0d2c13d85b9149b292c3d48d749497126400748799c4e371400794ad1bf20eb43f58587046a12640318ce310f238942de87a910ae4fc465748798102339c22c834b1bba21e46d482e127e521e620884591bb91f5e07880ef0fad1fae31a86330faf36a4a538e068d371ccc1cd87f92a621fda30fca4d149e0af452543458b12105c9cf427d84fa092a184c2bd0cfe1abc39686572bbe1f5c43c888726220ba4a6c869b0da215dc18487eb270a0d1c1a2818905021fc430f8595007a092c3d987ad0f0a1d5408e85010b610c2632b86af0e5a0af4aef88870da21b4c33f88790d3615dc3eb931129b20ba401e87e106125474a20859b029a1fc430f95d2ad0f176c31755d38a5213ec08e95d30b61577e3ee87e72bbd5a16294821b24bd5a0e33586630ae959e61ca86170e51471610d91c4833b0674b3c5681a86e1b42b3fc49f0a314b0696086d2a73310f49665207a73200f4077920689cf0f74273567d887a1172a1bd437112159ee30a83e708f959be1da858b2cdd4726388870f239159e60cc802aab07110cac1526384020824931851e89cf13a427382090e3e11f2277c47708f21c7c10484ee981311dc23c8719181159de8c691aaa597067c96546bf8d7e1b0c2ba56758c1e1ef2ab2c7432ac959ce065847cace317242e58516acdf172c2ba566d8c561ca2b35c5e50aa24fc2b34c7470c5d599e3a3965aa51b16fc946407d80fa020c3de43db901e0f6a03cc81900f209b40c4874eab0316f421c4789805e0192075c0ed01d603bc3c44fedab024f443de4f959fda0b941708f94accb2ecc5c1865717614d2e1a9934a9fdb3d9c1718fecaabb4bcc16a464b8c96191c39446898d121ca432584eea2cf459c1a454478c8218fc394540d842e025c0da46a18d7e557231cc6bd06c5141e39f8227073a1fe443d867d0d42052c3c785ab0cfa1cfc11383870906188c8eb839d0ff21fd43c68831109a4e4427093410c72141c0788051288d45e63fc883109c21214a06917910b1598e3ca87f70731598634286830ae9597e2e6922aacbb19f427c86a0acb71a1c35456598d0e) (ReplayFast.packedGroup 6 0x23e45c989e69c2b04f433a4e13918e37e44f1848713e538461d983b71c0f056c2744e038cd256326fcc6191bf1270e4e186ad259627aa6fcc3b3076a035423f4df5840207e40ee4de7a20e41dc1408ffc9bc7183c23b4ddf9f423e9c2828fa29bbb32048d181092309375e7d5900105ca443a6e9c4fb09fe2b926e2c44f0f7936fe29884468113022422348339f2a20ca222c52b088936d6294839b2a4e1fda2e3c5c70b921ca2617c4ff029230ba6d4d5972a7d369634895889b373f0c7b482e11f2d362e22784ca9b0f113c2604d838a4a475a6bad4bb14f535be2ad93f682f31a040a58179258d350629891849a77057c5c44d318d0e56da68cd4452c1e402c2bb90089a271eb42a893ea9a1f13fc56e4d0584f209d42ea835e9a030eec2cd947c99c700ec1e04cdd83a2556a668c2f902813326b1985ea995f40dc34b903087c70ecc1f186a30ae932a631a82ca993f15ec2cd94a898e33c240d68f6c97f312145864bef89f2052c0bc84e097cb183cae14b9b819659d25c9c15b17131a1c2754b818a7a119a4a2d6832cb521c620c921b07fd20ce4a2900c90370f74b39408b8116175c13c46cd85c20b947c945ed9f5a0b7c85245e78a4e54022cec60f07d211f21d5c74506ea4daa162c275019e3fb212ad2090ce904860908e191a7636fc1d58cdd279a361c140858304aa0e441c7859d03a2343c01e82c506f50eae1c783951036361c0398d3b0072048470c82850d9a20cc3d98777013603641c882551b7e17b42c187af233e0ae430e83ab0bcd20ce69d81212846386240dc1211c3234ec14280390b0617b43668dbf04aa0e441ca838f27a237d41bd80750d964bea090cd3b1b7e09549fa8e1d0b0e36fc9e58d8704aa04840798395071e4f142fd84590572337406c87be8d9b36fc12a8391071e50e22f6c391072a16fc2de8d8727a237d22cec255071e0e441bc8dbe84ab09546d282ed1b7d09566df82f9024203cc2ce8e1904aa0eb42258df484ab095466e8d3b0b3a38649e58d8704fe01cc68780ef007a0b74647963b1951167612a8cdd1a76343c01e82dd191e0e441ca91ab0b061eac2ce8d8727a209dc13a8df50b7201b41d6825705f638722cecd3b05ba095466e8ca923561ecc3bb887284ab343c0778d3b007a0b741c8838f04aa0bec70e863510e2161c9e94255a79a361c69d812101e60a0422c8e1882430ee412a8dbf0242337465e82ff070904860908e191b7e0954375859d05ba4f122cecd3b0242167470c425584aa38722ced3cb1b0e09fc68c42559a7609546d2846585c251721c2c391071e4f2212ad3d704aa0ee41c88393070a4cec2634385870a0bcc6df4385a7ae09541dc84c684ab0e441c9864505aa0bd46df412187720e441c981211c3a09546d280770c8a34ec16a828505ba346212acd3b04aa023c1dc8cbd070a07446df4385870a361c14085810082119412787af233e095404783b9197a048470e85ed0d9636fc1c8838f2869119612a808f077232f41c28d87050201042c08391071e0b746df81d106fa0b16365928d049509561c28d870b7e16041d48c8f19ba00ec14180731a760b140d193c30ee21ddc40c87b3242e09ac12a824e858b0e146c38cdd1a7636fc0398283007616fc0908e1d0b020ea46478391071e119440c921704d6095494786cb05f60df212ac237058a0b0c3d482550e9d11961c8838f0f56218c12785ed05ba1b2c1be43ab8d960dea1c2cdbf072a0e449e881211c3a176c1dc93cd070a0eac3768464870b048470e839507224f449e6838503fa08140ed86ed07220e3c17d837a87570e441c7837e870b37d40908e1d1a02384425b8e030a0a206a090c58107520e441c983951712361c9e88df50b7a4f3466e803b241a01d4401880d101245ec3c388530872512c5c08d0f02420b741718da51b7e0b542b5952a824320942de8c8f046e0e1412b8da527ae380c31980f10936582c28483ab0f52196c090867d09c21b342ce883284af1f4c11b863501de1ea43a782571bc12e063da8d3b07220e4c8d582dd05c22e025c4cd3b07220e4c1408d1905ba0b941708d0f17034cec6d24b7f8bb6118a5bcc54125e92dde97982da894f0594348831483330664253851896eb07f4105818096e71ccc0c38527289d2c8e93f818526e92b4e35e91fc949b013c4b3c57b0832500a29ac19526b614d48ee845303bd255613a80852b211f5e2c187d692a33324660494d80760f045f7809c9293117cb288466928b3e5485882df1f69239e2bd96128faf00e41429676859308f415242479e424214805827f1e9503ce6988247059203cc3eb94050072252468288e71b364fbc1728a4c91cf323c1c982df11ce25145bf49499a621f5c01c9405059203cc1238c8f046e0e441c9933b1b36239c4a2894d16fe0b0c6ef8c9f009e3854a134945846e0b1c15e8251129258e2473c393072a2dcc15e8b748faf0b240798391071e334465e93c91b690b265f28b89197903ce16e82471a62323c1c28393072a0e3c4a88d9b11ce2dd45c587d719a232f49e681111b060d041488db505fe07446f38b230b0e18d410c8249035e1eac3c987d30ec203cc16447d792a2366c3eb80ef1a0a0be46da47d79a6200e4a02839311ce253416e87d691cf25446cd82dd048e34c46478385072a0b1c6da82f905f6341465e8de7007a)) (q (ReplayFast.packedGroup 6 0x26ea1fec3b1076e0ff416e87a71c3a38443c5891b0dda131a48dc5710abe0ec41db8675098d1e9e1fe82dd0ae2157c3d38695123648d4376867492371e9c0ea891b09e624ba48dc7a70742044429088c70e7208641ce87fd0f3613cc4d447a787fa0b74290802900360ed41db87a7022207540a083a1118e246c194893d23fe1ff43cd92411326275c9658a38923707541d088c70222148448d892f0432598c4d4c3b5076e49044c989cf259628aa48dc8c70a420ed41db89c3265a246c10c83990ffa1e6c920899313524b2c4da49c39386231a4c9c219030e06ca3d3c3fd05ba15c42af92350ca61bb433a89c90f4e0e8446389931456278c4da47a787fa48d432986ed05ba15c42af867513921e9c19c88c713be525451989e393864cb24efd495137d270e3ee938292271ab439986d28f4f0ff491a86530dda0b742b8855f0cea1e9c4899495066e231a3d3d2350ca61bb44e185030a4213d43d349c985ba14841948323118e264c3d389c9292a13d448949c989ea241a4c9c3b5076e4b2c297837c8f4f15c42af856d0ace24045158a330d5a2f223c5c02900361e2a27bc539125d0ff63d389c903aa0ff417c84f68e0f162496944f78052006c0a08e11132d0ff62b8802900360ff4179917f05ae264c27b83290a19135641b84cf09aa1c1a1fec3fd05f2264eaf0899287fb277c1d983b709ee0ff47f790b31e5e42e42c4863324a2524a4efc3b107660edc85484cf214d27263d3923493870e84463499b812e513a3d3c5210ae200a42af83b5076e194c37682fb0cea26943d382d705b24b2c4cd86ad06520c8c4788bc9118d1e9e2b8855f07620edc17d86751c3a265c4e184cf21523fc43d390be93870ec41d990a71fde1e9c85b4975840e1ca2453c2851ff51e2e0ea814085ff0bfc1c144d9a33a0eea26bc137098d125e0c9835a8877004440f843a87f70ce446343db864e0b5a1ebc0330b065062029c73123c501361d883b307f6013418c804d2bc226bc199832b0662285c46388fd0cfe087c39c8149073a1fe43c6887b27221a740888974809b57841d88993009a401402983b1076644441db911918e6280c26c84d7064e0c7c1928a17118e23f439c821f1a3a436c4348a1b02220e9e26386ed0985014e1db83b122320ed488a89930ae200a44d782d721560b8416f82bd22423ec47908505097a446a026d5e1132615c401483b5076e0134809901700a626bc16b8ff3057a3c842828ffb07420f5a029d5e1009a0edc1d880530ca61304218831f118d014e1db83b11ff60e8446389c3022210c4261404dabc2013415a88cd1bc612144ff404dabc2284c0268df9055227fc24388cc809b578450989df074e014c2c4897d0c060f6c46682b1064a231c47e821f07321fd43e49403009e013414c43dbabc2123c50940538b1215c401483b3135e0b5c02990b500a2125c08888a700ca4fe410e814902ea1e2c3ee83c1218a4cb41ed8802914f1dbc40693b8892f0edc1d8909d0742130c46384318a42475a029c9af13260ed41db82df057a3c840298fb71f4a10c47dd4053935e264c15e8f2105c20ed41db8053220644e48a18431874214141ebd1d7118d014e4d78993057a272479082df05c215c42c4855f07660ed41db84bd078244ac406876f07ae286c33a86ad1c3a280c218813311fa148c0294431ad0a24a21ebc57100520b5c00d917d028205a49fc43a7abc2264c2b88029076a0edc7668ec91cd60e9c4d782d71d2e0b8416f82bd1db2278c72b43a79cd616244ef95e113260e9c74b82e105be270a1d3d5e107660edc6398a03076a3b247668ec1114e15c401483a705b239ec19f80551e42125c1e08803101e1d3c21883d693c73c8428284bd1da5277e01a80411cd5270e1d983b718e60c9c18f83251406285c463918711f92486a5c80668b431684aec48c79242231c4fd83b1076a255c4f18fed1f2d255e1d983b52b79248615682b9118e27ec2fd8fc291f3134428748c792ae27cc47c892107620ed46f189e3090a231c05889ad8a72117a4bac6532469255e4ba83b3076a120c4ab4975891e231a47cc9df135a27dc3968e19055a25d41c683b5076e086c29488f90a9220fc422884f274a270a4efc2ad12ea0ecc1da86010c1211dc4f148f989e613fc4f38e1111f126b670987311be627ac4d68b932bc2277a4d6ce1d13ce0ab44ba838d2326054419389ac9c270ab44ba83b3076a02ec0618957118d37ce1d883b3076a0edc965852b0a2e4ccc38c820308fe278c6f9866d098137ce29481a30d960ecc1da837d21d211ac8794de387660ed46f14957ab7a278a156d00b1c263e5415689fb1be640dc4f98df913c6157c2b683b3076a255c1bf85ff0bc243b423590f69be7402c7098f95055a27ec81b89f30e5e24842af856d07620ed41db92cb13d6061c29389570bfe17849a3888f0f3611840478df2a06f0abc709500b9c260ab47e18df913c63fb62fd848313e53f0e1d883b51f2f14dc22e4f959c260abc7098f950ada157c2ff83b1076a02c4a7b4f959c260ec41da80b10a7a117a7c9c6cd0bd93d2e0a4838b257a4d22790c3b5076e27249658a0a9c4f17849cd4e158ae2157c1d883b7098638542604e13854e384a712c4f511c5387634395489c330ecc1db867f0cfa26b463989e69c270aac7094b93876e13ec27e84f113ee) (q (ReplayFast.packedGroup 6 0x1b941808137063223ac4b788cd89fe1e9a463c98b12da19c43a1898501b21be44a18099118e0be411e8f6f1ec6177c97c48c7847a0a149e782f91f1d23064b8891701b2231c4c5948d0ffa1fd43cd87e7248200dc46048c7811e25c448b91ff23ae1ff43fa879b0fce490446688d1130a17ec463894291a3120c244897f12f247c4475811709ea25b44c0829b1035231e4b88917030a231c13f85372049231e11e9093118e0d22466c185047a250c141828506923f94463c6b50a62260a460c2190d5e4ac49498283242522d630982a4916313fca9c484f843614a4b1a4839859a0d8a3f1c73701411e9e33f81490f1a1f8443d81752a3a1a74088926c8f430dd48fe478b86be0d6c3bcc5d51b551d26b2e8cc709c103e627a80f88b870dbc0ee45c18b3615f42d94571807e48041e0456d9d2a3a7c31e8ed08acf24642928998880710742018ec28abf08fc11e86c706c5142610c8217118913de29486d489af47248e544d5843e50ec9c844d19cfa397c1708e74899b38dc723449d8e321bd221ac7490e8e0ae21fec7310a910fee05d92bd28190ef601a8920876f0da415c43b58cfe1a721d9c7170de907960f291668763176c9494329822e2f3a185c73712050abe1b38496855b0e847d640f982964e4204ec3a1184101361b5932e80530acc2ff401b809a00a41d8801b076e027407c8e110982130c08883bd076e02741d880f90986387409e8e1501f20ecc1db8c73013a15c401483b105ae13048be865307660edc07c84e92a92050c33b8e1d18e60abc4dd850d13ae0af4156830a855f0ecc1db80f909d238440a18c7309fe23cc47888f7057a5104156d57f0fbd03e607c849d09e20ff421a849d09e202741d883b7055a0abc26084c30ca60444266852504361cc495d42af813a380a156c2af06520ab439f83fa86530274ac642ad855a19a419442ad855a0aba194c49d09e20abc04e83b1076e130c1da83290a521336af08a1a876b127427895e114150ca60888653076a0edc96593330a2e060c35583291bfe1e4c3cd87e7111e1b4c4d289db267a26fa24ec3fd055e02741d883b5076e24bc26084c30ca6044409b8997043603e43348a330a521cc495d8a2b2596273c9a28329057a26c21fec2af013a0ec41db813309850ef617e8140855f0ef4af082ae877b15c42af856d0ace13c427e8900855f280c27a88fc813b0ef415795e1013a13d427888fc813b0ef4af095a3055e027427883fb011e089c39f839d0ffa1e6c29c852b1252380450542af89aa287caf0848114050ab61d883b7055902761d883b3084602742788537143614ac50586ad0a7224a40c384cd2b4613d447e821b0e620ca44d7815107fa14841d883b508c2378c2ed89ff090a1b54466888f055e355c4be43fd893a027427883b107660ed4241848f084627fcade83fc893b02741d883b309e2109450943fd8e7613d4279852107660ed445888dd065214dc29c852b1182238445a88d70716054410d86ad030e120c468847908ee02dc30087a0813b02741dece111c3a0ef428495e109fe285a1dec4fd1c22387427d890e856f1e543fb91fe813b027407cd5e12b45027629c892f013a148419b88c701f214dc51940f98ae2157c2b6856701f2265c15b89b10652240408b8abd261e26a215bc733076a0edc15e89cf291a4b2c3fe87f714561e6c42a86ad13260b8c36940f987620edc33684c7022226a4987948c813b1e2c07c84f701f2027429c85371281027607c83fd013a14e4712409d856e1f8c01d87a700ea148429c84f309e214ac49e83bd12660ce4401880d0d5a231c8bd8779044e02749498485289510d6af08928855b19b426b40f981f21e2caf0957281f31e2c29083b5076e0ab407c8a2b04364b2c29689cf14661abc9c28731268a1f9c0888887246a194c36940f9855a0ff43f184f107660edc3d38075056e00ec1de8803101245ec4128853087210d42a685550b82170c07c846b21cd03e610d8521099e134424e8db901e203e40d98f9f0f2612f442690ef0e62196215bc3b107660edc86c84cf21a90ab615b878b055a287c26ac3b3076a1354ade88d289ab123c6f18a2c855b0ff43c58187056e0ab4278852107620ecc1da84d5016e11e421289fe8fc70ecc1db8f39099e3cea26ac73f070e086c0c3839d07660edc3fe87f503ea135426990e68fbb4f84b22446d870e4c743ee42ad84360ab4463846d09ea13c441c890f1312289c4ab838d0fc602ec1909355137520e619c8509abc223f2236c8c70ae2157c2b6856714620ce448084fd2bc2280a15bc78b07fa11b44638483090a142427a87e3056e28fc19c890a8fc7237419c88b08a1328b415b88d288db0ec41d9846d0902108c501446d8e7e0e1c10d818707660edc3d3846b21ce134c284846c8fbb1ff4a4647a183ea1e84427883911f111b63d383b3076e11ac236846f21ce07d4268884e8f4f0ecc1da83b721ca133c878478b87660ed41db954909d2387470886770e2e1c7c0a182010412147c23f878b06161f8c3ee87f50f4e243c51c8a270a7224f410a81871aae2624156948d0a6e29123d3ce1109fe1e9c29c88e28f4f384427f83b3076e13a410483b52a921c7c23f88ff04021c5c28f89070cee050c3c5830b0fba1fd43f1821b030e355c47693df05591e2e1d983b71c22387463988f309fe) (ReplayFast.packedGroup 6 0x122c15a88ba8bcf262c41d89830abe25c435787d9000e0dec2f38533032a25cc39987df073a1fdc42a859f027a076c11588bb091625e41e284cb0ca64a6c368483b9316148c4c587d912e61ccc3ef839d0fee21543fe87f30bce001c4a192e51226176c2f08653130a475c41d88c112e20dac98f94849183262c35685e70b3e4abc21688a38a72118a41dc5e7000e1f643868747290a261c27d89790a7204f4ab045e78fb2245c4c5800706fe157c4c189430fb225cc39981870a4e266c45d87df25ca1784483459f800e1f6441d859f0bce157c1bf459f8fb225cc15b883b122e167c04780070fb238044c186bb0abe14c41bc867111a61bc241dc0b1117620ec2cf848512fe228c247898491471d0c8e5483b816222ec2cf85e7090a25fc96d870d0e3218bc3ec82b88fbf1f6411389728bcf262c4c187d912e6023c2f38b73122d179e4c187d912e61ccc00381d103ae02c445d96450a461fdc42a848b122625e432995608b3f023c00387d912e6176c2cf898b0e661f7c48b837f0432157c2f389828fbf1f644b9859f13161ccc2b0856f0bfe114c22d85db000e02c445d82232c8a1fe43fb883110aa12144bf860f0f7a11dc104848b12f20f744c087df06d625c49cd85230a8a260c23a91d1029623aa3efc98b000e1f644b9837b290a157c35589830bbf148c949459f8bf626142cf88f7122d167e3ec89730bf6261400386dd08a6023c0128019034649fc05a87fd0f3638044c1855f2a7a0de4101829b0f7a02e6241897e800f250c3ec8973004a00642cf85db0172245c10c8007011e02d422d8453114623044808983118e262c8ff86bb0ff21ff43fb953d0a2e20ec43d879b0f8a060c24f8987051a06bc4c082e51be1001e3ec80b9122e167c4a185df057222ec476861d012e3d04789857d0bf6001c4c58f3708aa14a479f45df8172245c11f80270ade00642ef898b2ae225c445189830d7614c446088c705ba20ec4c388ff035a1f7c7f58f65057a0504192896e8fbf0b743ec89730e7e02e448b8219128608fc013823d003209fc8358f8505c205040bf87de91ff167c2fd89850172245c11f823d1e3e3c0447f8f2a918308fc2b785df131655c44b887d912e61cfc05c89171182491a451c23f0ade177c4c595710fb225cc8ff87fd0f3602e448b8525118238022efc7d912e647fc3fb88550e7e02e448b859f0bb608fc11e89010a5213dc46086ab06b902e605c82b50172261424192d712fd02e62cf87d9057217ec3ec88bb12e6262c39996450ffa1dfc2ef88f90fb225cc45d82230572187424580b901be228a47ccf0101be3992451c943047a188613f8e7e81733c047898f410b3615f42d894e910ae03848b880b904b9177e45d859f08b2122c21589788b3f1f6447c90011fa2167c15c88bb0c3a122c4bc8fff0aee001c1e28ff88b3f167c11e8943016230822cfc23d11f23f7c80085bf047e3fac7e889431842023c3ec8973070e228c2b789171cca013c480898b2ae225c41a1873f121e47fc4c287f50bbe18842cf884c921f08f44a18c2100320094485c2b5016924063ec89730e662dcc4c1855f12e214a492348f9847a250c61080250032242c05a87d91216250c45d8901130a23e41408973047e1cfc8ff87f710aa12144bf860f0c5e1c343a1915725b6262c4b889830a464e6a485c901120f0ad44c24901847e250c47c8281214608f461087d90c3a0ae405887d912e61cf44a18281011e245c10c927f0fee215447f898b0bce260c2af89710d5e13da47fc7d912e649fc3fe879b0432187415c873d047e15bc365957112e2491c1a088c705be06ba47cc23d1286308404787d912e608fc2b7902d20d641ec47f861d0e7a178415c898b01b255c40588e7f12e2245c244956b030a23e247fc23d20f6160c8168985056a22ec245897920f2001c47ec3c520dd23e616f959a91ef02c424788ba91e7023c92348f1a4f625e2471c23f11bb44247fe82e1213d235e29389128fbf1f644b9823f073a1fe43ed887b1be22604253939512de044498847d992862374478831f12de0cd44758337130e238c46b8971057a0c24a8e898b0fbe0dd43ec8917022e4c42478c31f12de0cdc4c388d712e208fc11e832b12da0af41848feb20d6262c479827f0e8a260c79583a30562009400c85350169238e478896d11c6262c32b8337130d238e478896d11c6245c329874506ea490c4c188f391ae25c419b8335063e261c475896f057a4cfc994951c91e3238c48b8653047e0dc409e830091c7238c46e48ed8346009400c88bb016a025c78048e3866a23ac0d1802700320b7408b814111c60e847b248e3847e0e8436648e18e5e389a46ec32b12d9235e195823f047a0abc48b85730ac225b41d0923f06b6262c0fb8203040e235c47085ed0cea237419c811711d517b611f85ed2005237611f823d055e0e8491f835b03ee080c10388e11316235c46e48e1871e006419a94c091bb15cc2b08fad066e19d246bc91712da08fc01380190cae261c19c88eb0282045c3668f648abf067c2af48d38e862614241931912fd231e4c5896d11a225c40c286710a4a260c35d821b0a4208fc18086f90dea04442fd8745130a231c4b9959924fd231e4c58745118e25ca468c23f047a0db491f48c79316089c3a089870e5625b4290823f035a4f7c3fc8671118e)))) (q (q (ReplayFast.packedGroup 6 0x79c02f8079055e001c3568187060e270413193670fde1fb43f3879b0fe61f3c443940d0a222384462842d13de2e6c1add2f113c10c1e0c3805f00f208f43998219289e423497241e7847e08f41ad81930abe017c0f383058a520c120f3c23f047a0d6c0c984f7011e0c1c0f3805f06ba1aac2af86cd056a1f62366c7330daa22443ff839e89ef1b5c183c07903ce017c399823f047a0d6c1ae86ab0326157c0128019016a0d1cb1887f710aa1b5427b83058a4624c20f3c23f047a0d6c0c181930d9a157c02f8079055e001c1c68025003227a44d5891f0a4e079c46280b50a12025c1fd8f13060a3caa0f3c2af047e08f41ad8193123e017c2af89e90a4e1b344d5835d0d5601e436b81e70bda017c03c82af047a0c1c83d85e1118f0ad44f74307855e001c02f8079071a08fc14982b513de1cbc2f086d52146241c44341e7847e08f41ad8193011e0abc48f805f0abe27a429386cd1356060c1ae86ab000e0e3422d909f20ee412c18382930e62079a36bc0790ac215bc11e86d71841017e15789f900be0c641988333137a2444521821f0e724f7c3fc88c70f4d017e03c80070ae608fc2b0823d1346017c4ec826320d63f7c15e82e1137a41f4193867480bf268c02f88df00f20abc4fc823f0ac215bc11e835b0326060c49f821907321ff43cd88cd20d63f7c15a82df0bfe06bc0478c20919b0abc4fc8007047e08f41ad8193127e08641cc87f50ffa1b344de818306ba1aac02f88df071a233419d8a430e7219fc4268603056a2902466c2af13f224fc10c89a3000e0e340138019122205040a4811703ea0a447bb405f80be26f418c800700f208f446689d904c6017c4de83271fbe08fc83585730ac219d44d182e120f9017e0038079055e08f44fc88cd13b2098c7ef823f20d640b411180bb115a0e341198251060a0af4163839913461ff419881f51cfe41e4488818b00be33d4a9648cd855e27e411180070176036403c838d047e009411e801906b61b340c98183137a02d449f80971e263cac18294510731182635586ad0d5e56121a3c7332c8a52344594079855e254c4b58347122a52343fb88550fea1f9c3fe87f904321ccc2b9823f0ac215bc2b4823d0c12251c03c894f0abe0d744b087170d561c3429388d7243e194c35489688c13001c2b9823f0ac215bc2b4823d06320cc4199894b11ca25940a4867f0f4e13e4280895f2af2594c4ae86091aae4e940c1835b129d0d1e157896b12a61ccc484894f073e1fe43fa87e700f2251c18c83310666252c4728965043e233203cc6af0e66228411f80791296129c193832512be259447284f92b7101e6003823f046608f415e906b1fd640e485083471d1e09a4128948f006601e43d5490d800e0e3418c83310666252c47289650cfe5334149884c921308fc11e8496920f0c1c42648ef847e06dca41811124ad214633b91e88fcb276429189d08f9b194c11f811105c60c044c7470b8cfa2132366c23f047a0d741ad87172a3d17b68168fd10502413a1a0c007047a098c81642af8562001c11f85610ade08f418f87cd06820acc4db85ed055e269c2ff894b0bc2098c83d45ed86820c7c1598561004a15bc11e80190bfe02d4610894a86831f34003838d066a0cac19b89090c061cbc2f688bd0a1a23bc05d867f043a1b344c686af120e1c2c42887cf0fca47ec1a0951c920f001c30180bb043a1b344c69331128d1b3648380068bdb1f3419a832b066e15842b986751212187411f856f047a17b415786cd0612195c2ff894f0bc2443a366c007047e08f44ea82bd20d6098c4b245ed847e009c00c81410bda195c366893b121a045c7b24909921e0acc48488d8921f0acc4ce4909800e02ec11f823d0566242451e821d0612274c2af82af06b628d449b81830a4e3d2a3e6c31f11be26f419a87cd056629023e6c911043a0cdc52180070176243c4ec87cd12d5243e39a80070c06241e1c6823f047a0d741ad86ab0306535a3e6c911066e290c003826323f61f343f0951d057a0cac4d14901845a4c1247fc91d012e230a463c91109fe290a18dc573047e15842b78569094e0c6c18e8fe0800f001c15488c711fe121415588d891ff0b241558a2291ef0d0c182830723e523ce9cd92e50b3d23c6012856f08c236fc23348ed8c720de2475c7332c89234e3a19360918f001c16488c1891e120c46748bb93de1cfc52089d312c615842b785ff047a0dfc49b8c210a5223ca41dc13d03b51f7e11f823d28b11f663ec893714822dcc51a47d98e7a1f6449f95cf14751f662f0891516e625822f3c09716e5167e46a855f11850b2606a8619059102e635a818d043a1cd4a6b40078fb225cc2f3800712f202e42cf91ff09f6151429b87fd130e1fcc334883a8b3f2614003848912f102e600389790172245c3ec897323ae1494244848b0902260c4c288bb24d625fa003c0b9122e179c2cf87d912e6001c8eb85210a4a0f144c1845f08ce10f42fd897f09062612003c7df11d602e42f38007004e006427f89870a6e19a466895608fbf1f7c2cf89850fb20ae424191f112fd1f7e2f387d912e615148ff87fd0fe61f7c29b883b8bce17ec3a1859f08c61d5c91c86f123da10b48dd86ab0d7625c495789828fbf179c2fd859f000e1bb493d40b98fbe26142cf87d90572267c05c47df8bce14f42cf85fb11e2) (q (ReplayFast.packedGroup 6 0x26448a821b047e08f402f923f129e061403c80fb00c215cc2b0856f0ad20ad44b184892af221fc1e2904480c3036411f823d00be48fc4a78007071a0a4c14882691296094415889530e7e47fc47b87fd03ea052474790a10afa0182134c00705220ac40f3c23f094e257c003838d0ae615842b7856912a647fc3fe81f502960c9447440fb8132245410d823f047a017c91f894f030a01e40038269004a006405a81e70c3a03ec1638f2b0bf6292c85142c7800e0a4c45b80bb071a0d0c163894b068323dc39f83078566254a163c007071a08fc253895f0566254c39f91ff064e1fd4385896481f7187400c8025016a017c78985fb1496413a04cc079047e08f402f923f000e009400c8263013209fc07d80b511863084157848f13a50abe2fd805e81f70ad411f823d00be48fc48e823f047a017c91f80fb055e08fc11e805f247e274c8ff87fd09061e6c4e58e012496274207dc23f047a017c91f89d3056227048ff87fd090612243cd89cb138a38044e886bb0a6210f496c86f708b210aa04cc23f047a017c91f800704c6247413280250032026404780b501f647fc157c2b1138103ee11f823d00be48fc3fe87f70f361f14700828d13a2176c35d85310dee1d0c98c89d30906272a04cc23f1fd63f4411e805f247e2474452823318423c0447f8097013217ec4e982b1138247fc3fe848309121e6c4e592991cca4a54027878913a21d94ada8bce80f303ec03c82b10566079e45b848f12c503ee07d8079000e0abc15a8953114224544b18b230c06079c93f42af800e254c48a88b7030a02ec8ff92790fe907960038125851e0ae207dc079047e08f402f923f129d01e611f823d00be48fc0038233024a22940f289c100f247fc8358fdf01b21fd43e482b513a6180c14b80c1017e122473f803300ca1d943b7874f101a03bc07d93b91f0a41cc25a906e83cb08fc11e805f247e0ac4461848f0566274a092c1e50562049415781e483cf1fd435986b10f920a5c06080bf03cd0abe11e82b5205a036400382af011e469c73f804f058e28d44f484890f86281cace88fc858f08f402f8531060e41da157c23d056a017c61082c713de0d044f486bb055e120c4f04341847a08fc835818500be1ad4292834920ee1fbc374879b20fa1f345e742c7847a3c7c049818500be001c8ff93790fea1f243f383490d561c1435986b1052e030416382af1156079a157cf1f0a620abc83b81ad1f090b1e00391ff0fea1f2414b80c125e222a40f342af8a624c6421e86f504cf12fc22f412583ca08f400382b5126e40b4301889f0562247c73f91ff024a013c3fa86b30d62079c3e480bf052d079e11e8fdf047e41ac816823320f239fc2cd857d00661e94425875d0f720b1c9a641e5804a006405a807903ca22cc247893700be08f42fd8c2083cb08fc11e906b1e3e025c462831f117e0af419588bc80f3006401280b5047a017c003828f072e30842fd82b880bf001c11f8025046608f400c82af00f2017c0f381e504ce0d7405a9631060a11d427b85030e660d1c13183410d5e1fd43fb906b1fbe3c7c3e487e710aa00e4978936706921b4444f892b03de03dc0c59457087a0a5c12890710c0a10ea1aec26703ca079c02f8079000e13dc13182b506b913de294891c88eb14a448f435d84ce079c02f8079055e15842b7823d0bfe41ec2f088ba86b7231424289e084cf001c03c826704c608f40f283078a8a41d2133c2af03ce270402f81e50a4215842b782670bfe47e43f287f9032a20c49c988c3060e457492d848513950c1e290823f08a6121428c851d0a8a272c24f87170e32496c23b89cd041211d418a8151134d099e03c81e703ca148411e8c210162230c3f284850916272c4e283c52cf907960f3805f00f20abc003828f047a079418389c104ce176c2f0963113a602c446191d7090a122c4e589c509ae472c4e6843509e62752133c00700f20d741328267055e079c18389c103ca017c1ad8ffd220e09fc79f910508b2114c05890dd21e6230c2088485102d0d7615781e7060e27040f2805f047a41dc1adc53313a2089c972430783ca01e400385610ade08f413183411fbe41dc183907b0bfe115430e906f0b1241e42cd841128fa4ee2183c23d000e01e41318fdf047e41ac0d1805f2c62178c0e98f8501de0b7c6ac41e583ce017c03c82af000e009411e8019060e247c48e82630d5e049449b81e5121658c20f2c6af0e664e6c0f29292860f0c1c0f3805f00f20abc003835d1382098c0c293670fde1fb43f3879b0f9e221ca0688e1118a27bc935835a86bb0c1c02f8079000e52343fa87f70f921f9c3e2936706ba13dc140852b1ff913de03c800700be52343fa87c90fee1f143f3936706ba21543fe879b03ce08fc01280192906194c28884f7016a23fc47791591319144602f94830ca6079c03c8ffd11c609fc477898c89ef01e411f85610ade08f415a85ff1842400485182e108ae57d21aec30703ce01e400385610ade08f483b92f113960d7483d828b0bfe49ac47f435d83ce017c03c8025047a00642f0963113a602d42288b9a860f0abc03c805f03ce0c1c003891f1262247435682632572063409287ef0fda1f9c49b87f30f9e1fd428892f1068e10b45cd892a860f079c02f8079055e001c11e830713d227443998263242a491c1428fde860f) (ReplayFast.packedGroup 6 0x9c01080250032254c4b0929323ae176c245846d12b2135c4af45df8bb6472a284c75d0f6657ea1adc6af05661d2c1ad805f06de1abc16e86b1068e183c31785090bb6157c1ad805f06de1f7c355822509164b844ee8a070bbe28623a5c2dd00be0dec35792d5068d1ac63a586b08a130b7435786b1118a017c46f837b0abe235411385088d631c343a186b08a130d1c357860f0a110d6e16e805f0d5e0acc1c1835b06f21af43a1956c919f0a0c81548c1a91e00cc3d587b30f5a45c431b88a98eaa509c181894e8da3052c43446af80be001c147860587420ae226fc52712390d6e1ad84df000e0a3c2f3c3370571137e1ad865305ba0d1c02f874723961bac26f88df05660e0c1bd88c50a724a0ca4a88d489bf0d1c3a391cb00be1bac245822505660d1c3a391cb00be176c1c1837b0a724a0c9708a07143235dc4ee435b85ba017c2b98561240a19d437686e3000e0a3c02f80250032137c1ad83c508ce02d41ba82b886b70d6c507848b11b1137e8e5834686b7123c24488c8868f0d6c1a388c109be121451144df8bce0d1c00384df0176017c302836f12ae25744e591ff04c61fd43e4927711a518161cb82dd00be0dec358855f0e1a1c64242822314522884291968725c9179e26f8025003202d41cb82dd00be0e0c1bc80250ade157c22385fb0a6e118a26fc34709be12144ca44df919e07944678007068e02ec02f80250032137c4688377016a255c49589e11396257410b809726be176c478848b078a27f226fc8cf068e017c2f3836b1296001c1a380bb12ae27844e5895d0d5e23ac13187f90fea20c43e487e7052e4b8c95c870903da288429986050e1a1d1c8968a250926508450e84f309bd18161a3895d13c222a404ac00704c602ec47587f50f920a5c30286070c021f9ca9987f710aa1f143578733044608cc31785db26be0a2436880950b0e4ba46b24957890a0d1a4a5c4851451179e1a388cf090a179a1adc8cf06b5179e1a3805f06fe157c4ae892b145227842f38a20919f0d1c46084850566288a1a3c34711820acc46c4347868e23144b188df119e230446c8227116e231439989571186157c3ef88d50e1a1c64284c523118a1ccc1ce87f710aa5a1c4794347918a258c46f88cf00be001c4598509116e0dfc2af834711aa1fd42938b7312964b924b1c8cf11822364012856f0e86120446485fb0a6e0f14233845d088e157c36688c30cd2236c39b896306b6089c4ab88b692c7017c01280191b59255e003826315720e72092c61d0249253e2d993b500cd252e3e4828325e12516450818080b3016488949438a4e590a252c665094a130241ec3c50d7619a43a086cd107a130493785f5094a15d24a0c1930b8524f68358feb0502428a49bd00305c63faa499c0d30055233698c88cc925f08a410081d9014e02b44504929893e4d442969562923b061c9309505291916de49289dd13e2513a2dac0a901cd152e2db854b0b69246e01894428b4b1694b2649178a7206541a0843d0166117a1cdd5db0735006e00d8944921f006cb4146bf80361afa0cec01b0339242e00d93089213006cb30490780362f5247fc01b2a8123f600d95a691ef006c98548ef80364e5a474c01b270d239e00d8a9691cb006c9a948e3803629f2470c01b2431235e00d91cc919b006c95448bb803648f2452c01b23c1057600d815c9143006c8b6416180360582015c01b005515d600d8574913f2ba4286406980d23c322f5c6cf0bd522462b985610ade15a47f04851887a0942425c84b142a13cc500484b89f613c45174839ac5627f23f8c281050a3c3a3f6cefb05063f3a3f2c52524b11f5607786350fa91f6681a827f1e351f364928a0713ba2dcc50c47c38a7249ea3dcc52313311e966478d7304251c2e00389dd26f2281a36bc20512e90d0e2ae834280a7086c02946d581963712366c6bb29e105360a696548d671ce4ad246b1a90a017a350c19710711676069859c8c371aeca9e45358b12239a288c73f1895140e29586a089ef02049a5447580360a3c0039248887700dcb10435d8e5a54a21a1c5652b150d0629592de860f01048ba42c78bb64ada0dcc21f03710abe1fc957684d31ccc68e40b987164d52050c2152359018639c80a080bf018402f80b90e8614f499340b981720184058806104d2457405c822b01cd02e6157806100be001c11f823d03ca1d141168535058e0c7c19580b9136e4dec4ce42c7858e018402f81e5045a1d1429a82af000e08fc11e831f065602e4131906b060e26cc15e8998860f06349ab42c783ca001c46c8603066e0b1c39a88da858f0abc030805f045a1d1429a88d50d6a0cdc18f832b11b622fc3f888bc855f08fc11e805f247e0abc4e982c7091e230a157c05f0e860abc030853d26490b1e030861b00bd0a4e9c980b125310a4615a896284d3017c29d806084a3032c3de41e78bf614f43e540b9800e0e342b985610ade15a419b8335063e22dc4b1896112d223a44a580bb0c0602e207dc7a710850266338833c80f347fc8f3829880c3026448a821b047e08f402f923f129e061403c8007071a01847e88feb05260a4407d89630e7623dc4a5831f03cd03ee11f823d00be48fc4a78feb0686001c7e88291052603ec4a58307000e0e3411f873f23fe1ff43fa81f510a2213207dc00705220a4c1c6834080c3))) (q (ReplayFast.packedGroup 6 0x62469e46af87420be41bc80430e36081ca5e917f06c60aa49b7465f8d96388c69746239a6635343048521022213243ea94a7100620344048d2b0d621f4c3c3885301de18d442382cb0cba068c697843b867e47d2108cd4d001e1484392871b0e2614fc2a183c508b21bc43178d49225e1b3c31280b10ea103b600786090a4207fc103862301da330c03181ad0222076c1e285210e36084438981ff0a7e150c21d8b550a462d6c37885fb01ce44ba21dc41f191903b61e280ed19de018c088811f841a1c4c2a081ff0e421aa470f8181162903b600783c5041a1c4c2a0872101da1aa466f8b150d2e47446598d8f08423212076c00f093214840ff820700c606b401c811105ca076c6ac824d001603bc07687ab0f661ec48b887850eee214ca04825f023e10ec1c680bb043a02e40758b630cbd188e00786090a42213c3578de919a6018c0d6811105ca13246ac94a70c451abe427800f0c1214842a0853f234a20343da8cf910ce33bc031811129321aba433c2e500c632fa427c5211a9a34cc6618063022221dc264884da94e34aa3efca6d0a4629a23eac57b292d1f4627a84fd18b91ee6027891a8ef7458c22e475d807a35a2368c21f0da10e6e11384f30cfa0e6a3a5cda3099e367a397c74b0e5e52b468b8d490506349a397c867050a1cba3a5cceb1986336c140850519291cbe69a85051a711c2ea9a92e28e0b37dc2828e048e0319942ba46fd9b4e0b7c69e46d39c1e0b9469c46b18d5e347c67982e119fd1abe6dd8db305be353234cc63712351a0602788848c4703bc6ce46098af215f46a645df8c6618d46ec85b7a94e36722cfc5370cd248e21d8c3b10c5d14268168f1304fe3f42236c6812a490e060ca8341079e245a1b2c73124222234443887b109a188c34c435b8c5a59b21a3cf6104fe426218dc5f30bf215d2182c5f50bfa2422119cc5309fe2bfa0f9cc4d09ea2bfa0f2c10119b9062e16d82d705da50ba0c4c697082a0eec404880510a61d5444d4095833e1b1ca17835f0116078c9654029812a0d6c45e802911be2344461805f116e0ddc459800706e6231410c83990fea1f9c95c88d5031202dc1a3828f24b60ae20c4c35b012a22f402f802911be0dcc45b8377116623444618185000e231410c838d03e60cc418c88af117e05240fa409580520d6c1a3805f012a268c0c483a1131d06260c4873d25aa26720c4c397128e017cb2287fd0fea1e6c3f3818912320de404b855f1c0226620c4c947000e017c1b7898d25724b744cc4095812a017c1b98007068e0a3c96a82b8812b00a402f80950446085c4fc8371127d0256014805f012a27642af836b06ca28ec49f896b012e27e41cc87fd0f36380204ac02912d60d6c00380bb068e017c1318095030a062c0c68189127e28ec1b889f903ca08cc3bd877d0f921fec14b87012c8908ce02f837113f2001c13188ad017608cc30791ff0fea1fdc3e487c5052a0c149af80e1050e00cc0278508860b023c21e8380812b001c05d81f3000e0e340fa8095063226f20f9c00704c61f443f782970e0a4b8a04ac14906622442014c095060a001c14782b9060a236445b85e10e5e001c301835b117a017c1b28371118600a40f9430586b622f415988c5068e183c365805f116e0c14047831b11aa157c21e837f070314cc2db431b80be1ccc8ff87f710aa1ff43cd822706b622f444e8007047e08f435693790a46230c47991d723121b4c1b585dd050a0a0c18d88b31f9e3f7445f8bcf04a61f52182c8b7056623141a3860f000e1cc48fc82270ffa1fdc42287c510aa0c141c088db0e8e472c2ed828b11e6098c291859e870323241a380210ad213ec8eb884f0a42148c459846d11a90c1645b800706b622f415988c523f21fdc3e287fd108a0d1c02f830511b60cc41e288af014213fc45991d706d614e429188c311aa098c21e8dc905150c161ad8333117902561ad805f012a0acc1828371091e2672182c2b306b60cac365805f133a251c1c089190e5e17842af8943133100a60128019016a1b2c1a385610ade1484182843d0052118a04ac6cb06b60d1c02f81e5012a177c1bf855f0609177e02f85df0abe0dac3dc45df8c1e122c9708521004215a423686ae8b6f1ef410181fb1075135e24f83f488db10f40ca8519093e0fd423b409583ca0d6c1a3846d012a157c299931925b61aac2db89530916135a2dbc3470446177c94944d7800e08f44e089dd04c63f949f983c52101025630780070176017c1c6809512a608944c7860913d20dac4e0818d25c61fbc42287f303ea0ff49b19261091610b426989dd08ee0f744f2409580be135c4b0899911560dac8eb848b13a2281c04a91c90e8e0cc444844d784461ccc02f839d0fea1f9c30780070d5a4b942ed85b706d6122c357966909ae4ae40c6890d0691135e4ea91d709e6135c4e646af804e0084012801912b21c2c4e245b78d62472a236c3470c1e1b2c02f837f044a157c236891f12624b948eb85db09162494b3484d7127613cc496446d80be1b2c1bf855f047e08f423686fd0d561824356836312c2060c4cd446d80be1b2c1bf855f044a0e0c003838d08da025c35789e90e62476c0c3848b12860c6c2db83fb0bb626ac0a884d713c91abe112823f047a1ccc949899b0bb6060c1b1870d239511b602f86cb06fe157c11280070176) (q (ReplayFast.packedGroup 6 0x8340ff818100aa1d5c25d81690b8616dc6a68d33191a348c01a944d082e013c21746af80c6330a31ec06319dd170e69e85c31a2218f40b48cab00aa1d5c25d8ddb1ad61e0c340c0330d62488a31ec1891b4e170c68881010a8601543ab81d505ba556c0318cde8b8716dc70f82e51a7916de24a85c30c7a16dc0078d3d1a6600fc2bd83c1101a1dbc6468681123518f602a8757097218f432fc00f082a197a31ecddb0c7a003a2e1c00f0b6e1f542e1463d883232aa2e1cd73001e170c24a803d046a01543ab84af0c7a113c65f86af194237646ed8dd502e21a041d780f100ea54642d046af8b8601543ab8543092a003c6b9863d0afa126401e86ed05ba0f0440287550b8216c434a861d1ade33ea31ec57d0c7a1abc6428cdf02e24e9c358d1eb0b411abe32e8cb71c3605c49c6465d850a21fa31ecca119a6376c6f28171284618268e085a08b87150c02a875703ae1bb46fe45b780aa12e43ab4543993a370400784210a861a0402a8757097a12e43af891b0ede20341ff8db68a87150c6e845a180664f9a2a1cd2f05ca340c02a8757001e126425d8dc11b6e327434b944d1526351221dc0550eae124c25784b10875133e011827a892b01543ab84bd0ebd10bea00880c8313062416f8111057601543ab800f0d6235cc37e8c8d009e108448d876f101a0ffc25c8d32835310240d442cb94ae13cc52e418985760624165875e87b7004c98d42cb80aa1d5c0ea85371c45062616581891a5d0b2e6818055097a1d5a163c2e3249d081e69c940b19e506a626786d310264eda0c4c6091ba103b63e88b0881731dd4223405580aa348c97080ed041a15040ff853f191a013c69e80b91a6612fc2598cf3030234e4078803102e22c543348acb001e068c061c42100ce1e0408e40b980aa34f46468d23001e105c24c887109fe4e3202ac00f00aa106ca43405581da02e438d811125c214840ff82070a7e150c02a82f1018606245fa811716aa076c0588ab0831305a4259803d0222148439287130a8207fc10385430352062458a86690d5e076c22c80b10c5e44ba0d4d4a50e0a05c416540c381da4b8438d80b900aa191417884b3022208342a081ff0a8606a406183f1294a060400f870507b62c520d4c20d03fe14fc0c08b02818703b4970871b0172015415d84b3007a06240618ded085e112c226865d0e5e50520c4cdef0e0a52b4225844d1c360b1ca0a40c38a0a0ebc07692e10e3602e402a8645079a08fc39287210b5215d42dc82f1096600f4088857d093208d406184cf092a37ac3d4844b089a1eac397824a818714842a081ff040e2c04291852506760c940c48b530b860b5202ac4b3007a044444285410a7e360402a8d531b4e368c061874b1b3e315c8e3852516762052061c20d03fe14fca5281811b421414581405589660f341e7888509320154a5280c309fe05c464c875c818715f429f85430dfa32ac38293a12c0501566c0803d0afa221424c82350e4a1c842d480c30dfa38146d3805510de35641d7863d00421eac0d187a90d5e16e438040c3893213fc2e0875d10ae0b7c4078da30da6367a02acd81041a081c088810f007a15f411a853f0dfa38146f7886f1ab20ebc02a87ab13e21d3c036802a81731c6c088888525c214842a0853f0a861dec2db84c30c86529c074801f07e202e46ed84ff0eb502e601e857d07764fcc401880d05be1bf440791710f0e367c27f811d00aa1684a3c8859238e069c0d480c301711dee38d81110afa1484261865f294e35e420a86fc8e3703b43af84bf0faa03b43af84bf05fa4b84290871b0e262074423869529ea213c37b8d6f0ef5213e0e880ed097e0bf438d820707420de4427836322c20c940f2484f8a4252b422e48478ebe12fc03188850a7e1704423885f10164ee466981d10d5e19a46c78c608b6f170442f880b2772126429081110eba130c16f85b6909b15ec66b4847801e170442f880b277236da410c57d009e23023adcd331aa63672369c4cf238d1abe6de85250a462d6a304c2e11b3110ee29f85410d62522c3698d0c885f10bc2358c5a885f14fc2a18c4f0a8a1c12165cca70a0a3292108c58705c258320c4c1890a8231a42788c788313150427d84f318b9047e3198635109a34e2076c00f0c1208440c48111007a03b4165842f078a047a217c03d05ca09343d887af10a6467c21d842f0aaa18cc32e86cf104119762a0853f1b5e522c706442fa7b610ba21dc03d05ca09343d888530c6a353c217c8931c350b2e29084c9294e1ac46bc824d1bd237946ce87b10d9e18d43ad40ed8422062401e8111001e35cc07686090a42116426494a70d6235e41268de91b3a1eac3d880ef0c6a1f4c4298db71ab20b2c32e81a3087506260078d7301da148438d87130ebe06246e881d11a161bc422c86af1bd210440b4938d1975062600786091ae603b4108875f0a421c9438d87130e42150c21786f11a1637340c48db7078a18bc3548dc10c471a5c35b41898d9e06246e0442f8ebe003c22c862305c210bc3eac4110cbf107c650442f88b21d7c6b9800f085e36746cc81d11c461abc365816903124e34655462388b2003c6b985431af236dc0e88e230bf610ac8978ca101b2013c20f91c2842335cc076800f0422188c3af865f03a234ba32fc00f1ae603b410886230ebe34cc6a686090cbe) (ReplayFast.packedGroup 6 0x1b7e11581da8bef1b7c373411b8afa046a2f8c5f10e8617dc36e89878d1612624c2c37f05360de24aac28f000e07040568954930717244c0c6c10ae925fe5bc868d0ae925f64be8a8c908f366c42395472041201e403806692fb299c5568a5329f22aaa4bcc22114a1132632584c88d8b1b142ba496d8ac625b24bac79b06511b9e373849892e716941f9468b8d1e1a2c2ba42cb95760b2a4b8cee11d120a04737419d833a1472309c28f000e185c309890f2a2925be17d838292db15ac349496b8d4a1a9c24c49699066398c20c93e892cb17342ba41678046059a4b1c6ef070525861478007072a09ec0b0895692bf18f48b2495d86a2021c673495786a2084a48bcf41122e3cda4aac395114203224a9c29b2ab1048e58e812288030584200494f92a6253c7564953929e101c875494f880a107c751494b812e2d2249fcf552b0e3d1a3c5c0810f1609d249bc07f016924c673b8f7702e24122496c7410de506e639f81b89257120454f491d840607ec0ee49199232399c20f9008923310442098e6e8ae305c49d38571101a002c3b7891a900305c440091eb0001245e20c8e3a8fab513434b87d51009244637086b0921b246c7b748f38af652a2478cfff0832399246fc2e51e89236e027859b2825236648582128e070404015450f81ca038c10944db908620fc418883709b6137438181ed0a1d23560c386ad258123464688f0b0aee3c22468c57d0b063d72464d21d27d9231605888be9187080c104810e9183229437848bf8cda3072157c2af14ed00de01b87b2917b374c28648b78d7e145a01bc0370f0a1ddca5142af855e12145d448b38e3a1472457c58718f917ae8db85ea915b00e4a2f48ab815200aa44ec2850b7a292a3b8c0550a1908e69f682390ee1226e3e98e2e911b0b9488148878c7a0b5a40ac815090220542448c00910b301c2418bfe8ba7174c2234883953212146114881890a2f4243bc881153921d6433848b156d219e556848518a9216635f851c80c701d4031484fa3464a04a45405589f601521bec4990de20e441be48479b360b9416f90c8903b3f947838283204920565fb848317e1204e5de8bb109e62eaa0cdc5290a462d520cbc19b032e00aa3eac7550a951ede1c9815904251e1e06f8eb0819308bc06482128f073e4c49b8f648f03127cac1477b893e14ac9c447758696468a3afc58923491d7623a82a48eb715e417091c28eaf15e48b7474b8b0a4952397c6bd06d21bd2394c08704251c961728ace84931c7c2d3825107e501662c18248801f003c02c45a5801e16921adc00f06b51c86007955c8e37003c6d445c7801e171a389c00f12a91c160078b768e03003cb3c4689801e1a2237ec00f27751b4e00795968c97003c32546b1801e511a357c00f2c9d197e0078ec48c7b003c97943d5801e0f52304c00f26e1042e007810a8bbf003c44145c3801e474a2a7c00f23051506007918081fb003c07e453f801e1eda24cc00f0e51084e0078212814b003c32580a485ff1bac17f4495801e06eca60442f88f64912183c00f00b20fca002c00d000a027a163c03101be5852106c5cd04ee081e045928083ff154421b411f85f64972031d1ab007235c202ac4f317e5003e007811f1bb634f402a875703fe337c03184491bed018e03180550eae1f5c22a8e1a83ff047c6ed805508ae1d5a08fd491085e34f2007c11f191a018c103865303fe003c9f98ca0801f323403180550eae12ec644803d001d07fe02a8757041a1c4c2a081ff0e420fe41638ca1097606043548b14858f0ee432f420780aa1d5c65d84b91942197c2178c8c823f107424a811f040e018c02a8757058e0bf425d8d4d27e637a2163c41d092a081c24c830702e20b1a24ccd4d05f634ba163cd1f05f6340a103c06300aa1d5c106854103fe14345748169030212f425d86fd1a99047e24a8063023e1ac4286411f823e0be4697841d00c600cc007c00f09321a5c6b4411f858e047c03182070066161c12687b110a61ac432d420780c633cc0188171040e1e1443a93db001d0b1e20e80550eae12c4a5384ad0a7e153c1638d2a8a9f018c2c38ce127e605c4683453f80aa1d5c25884ad083a14fc2a782c799e634cc0b882c68a9f14fc02a87570962153c0b88cf68a9f33dc2c380630a8703bc9df453fa94e355208fc41d00c601543ab85410a7e153c318811f0c6a18cc2a185c302e233846b384ab095a03a491b85de8b87150429f8d088a8701543ab84b105de368a24ac41d0e261c84354849502e2150a2dbc0331ad1150e02a8757095e003c0318307097234cc69c84950af6494a21dcc3309ea2bd2217c06327e50c1e031800f1ae61824a9642c78b0a0b1a0f2c06d04f1062618193b280c7018c21785c3087616dc38985410e421aa458a83c5098d018e217854303120b7408880631a56079435740638b8601543ab84bb0cbe16dc0318cbb19421b4c2c380411c15018e2e18543085e0b7402a87570976197c08885b7041a1c4c390800f0d52018c44283a1067a0c0c18a942703ca45c466983070c791ac634b800e885f08340ff818100aa1d5c25d81690b8616dc217865f0d621bf66f48cbb0d0235ea358c20d03fe060402a8757097605a437e8ca11aba16843b788610d611bf62c38041078220143aa86d30d0235ca369cc910d63003c34b85c0885f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde26d3c2ab0115368e2d489809b4304b40dd800f0055367e112821b148d3676aa8837e9b37045c9424af98dde4a4221dc43b09fa13c457c4d9987d200aa6cad2290b613606332866f0ae935fe20c887e9af7160ca0d824e8bd7160c2f5824a9af308245c446c98baa1b226bbcb7705ad35ce2df8a4a9ad70bcca50427384e60a9256ccad915b922ae05788aa9acf18942a54d618f8e585a6afd453296e1eea6aec2851e8d351630c8d449aab355476a84111d6d355620f84132239354e7fd9101050241d26a6ce6b081a403a6a4c41f1cd5351606a82a49a7b15f4a96859b26b134e622b84c49a6b113426549df93be1182699d3d5098934c624c85a50d25233e78688cf1fd134be58285e116110b6e5bb82da81fb038c07280fc827f14ac9cc412f827e04ba695c3c52619349e071853e9a47020468fc29f2b25347647b82509a2f12fc2154d11856a2a32687c0971c01343608483609a172ddc16c484f909e022ca174d0991ee11da078c0ef01e242f2683c2df2135340e8618fbd05be406a66dc6a70d62336a4eccf5513b2452267fcc31221515762b5855c998f331c7fc4cfb9876148c61a4cf998ba148c62b48a7a202229c79e4cf7a202189487f4cf59f020b7c8204cf38afa166c6af4cefab5e401266fccdf200d2b9e2418ae699d7161c8a94ce786a60dea66fd12305c242b266ed45d198d2f965f2862e99b71b244b54cd7861e0d341094cd3a2a60a147af4cd198a63ffa663d06f262a3cda661c6e10db2261a65fc2f10995073e1ef843f0ae9070e0e781c3042532562408bb697f332542478bf8997732f46594cb78e461c543544cb3839607041094b77820a2dda655c31b194f18342d44ca58b16171c36c85fe994356fc3228a1b8212041450d82d495ef2bdc2418afa993b5874abe8481161905de08b8176993317042be9462992b296c2418a54992317542e8896a991b1ba44d24c4b8d4e312a644c7410de9261e1c98986990b0d54a0382da98fb1c6414d89b098f31c5c38686a892db25b424c4abb8e822aea2aec55d0bfd31ceb37845e98b7343c5e14c53a1420b7c7d44c4b8d4a171c4874571882e15c23eac4150fa9308e0198d60868330041a04955814e25524a9c2b512a510064ad8400876b1ce41da492f80be24ba252c52d09490d0e2b583429573193455c4781843646ca361c6c30f0130763228d9481930e54064472f8e8a1cba18dcc010635057e0af8d3098030ad401443fb842e0fea3eec2170fb91dce01a877297ff2de4ae84869843e21a2075c38b01d52fce10d8db494970a14525450789f2141a5eac2271dfd2f26114964a977b22ec2d44baba0fe4454829881122212ea67bc82df2075278e4f18fe29737131c265852f09552e4e57a811716912de6ae384ff09f623ea5bbc10904252da6a2f92f723512d8e02f88e895d32ce45748b588dff2bbc37f8b00968b08649494b3b9f4a3fec16f909c96471cccb404b1d8cde22ea45bc64b116d2bf60b084ea939b544c4e68af495d32d145ad830916812b6e261810b0c8525fe4bf8498957b087c34d4abb921226cc36c849895730d3c16a46d7832a1b5a379c6bd0de5269e05887c28def1c6437b46d7840a1b5c0c989a6956f08ac05880e694fb29f427884fd15b52a7e754841f21fd2a5e7328acf1d412a4e39c839e94fb2b5c27a8baa94ef18bc305c60b0c1a243a534d56f11a523b64768382948b475c8e28b2491eb531c47a4a43ab3e4ad445d40c7818a031c4724a4197662e745938b73175928fe17d84ca947b4a64231808b06c528ee2bc88da8337066c5ad852518c522ce10288b294733cdc7fc827f20dd28d69e589ba946741dc79f827f1ff925464a88cbc94630e4c0ae802b0426042418a49bb9a5a333c13f8d7e8cbf02c411591e52bd24a64073865f137528b60588a2ba5321b7a514c1490f1d289e16b947a944710a4ad645ad8af616b2510c68d0b51287e84495eb1ea5136629a84d894370e441094a178cd201aa509cfff050241e2505c59b29ce509a503c57d11b5280e501841f1ffd280e140950e8fb31f647ec49ff8e1e51aa4fec0fd0216131a4fdd56b209127e62b183f693ef010464f49f385020a1479349f19cca0a0473f49ef85ea358a2d6d43f0b5927ae20989e78b1250ca4f2d38b00c9278e7ea900f1022404a1f2c3e5005520462e2881093c30e0c1bf82ed1351204603d846b102238aa4efc4bb08c5276e2ea827693b30a1480e49d79e120a0c7f349d59cd60a1472046f38e861bca4e9c6b10c7a0c024e8c2cd06f5273e5848af5158e2dcc58149cd89f62bf24e5ca9d1556533454a49c98b921b224e2c0872991270e17c94bc8d171a2c18a44c98d6213224e0c691162926c61c189b106fd09ee043827a937f536c61a45858b0a1624894902a8d8b0d8c36086c4937b1ac432584c69377031447149b785da0be408747518ea214a42918b689003105c4004981872212642e18980825f04bc01544a9895215d24dac6c106c5255e17c833c8e27255c38949b392121aa24d8c2ed06c526be2e385fe932b17544ca49aba9c22c7c27d8b0493531b1ca7749a78b8e1b224d2c58b1ade17fa4d1c5fd0bea1a2a4cec6b1269d26662b785610bfd265e2f7808106d609d20b3c01d02cd26561a98276932711043de498b844222c24c4cc1906123192373c00f07e9) (ReplayFast.packedGroup 6 0xcc407884bf0b1e08bc33a85732556212a078c4b9097e03c40588bc881e30f4c078484b81ce08bc2b3c045015225121e9c4b9096612fc905918481e319943388669078a12e425984bf079e0cd4078415787a613ec2798fee81e308bc0b492ab241606043db815505ae27b40ab85671a063ef480d914701e2160c9df4567845e4e54955884b0b69055e11782b51372055c2b38945015247c440a49ed88b2039a4dcd2ab045e0ad44f685b58b6a25120abd2ab045e482c3db8181272a194c15a8a1d169e47fc3fc883102ae47c435b43d387a6363c2928b6687a731842788c7682af055c22680a91dfe22845128a1513720f4c5174b4f988e2d3a50ec22f03024e549558fed17aa28740734fef96a6149462b4a1d82ae11340548eff114228742408a009fdb5684a8385ab2c4925e611389789fd7082408789329fd330846714fdba55a3ca60458c2097430a04794484fa916213c8d14b258a92475c41f883717422e9c94b8b249dbf0a048374b8ba3ae2e2a739c02309462bf2034c0691dd222bc78e4e479e2a09fc8174dd99bc6459444648099d6e4014670905289b34fcc26c8e73271a3f6a32dc04f04b10eee1dd93f31012201442987550cb640a49d68ff48cb716cc2a9859b0cb63f6a4bcc22512f1242e014802b121602d2674c38f19d1221e7238886980f171c6ec4b3d837a050253fc537099529e653c852314fd1c0659e8525180d1a3e3478700958b4e3c5624e999cda3b7c1708e989fc73b6474b82e11cd53f867ac8f3105c23c127efc22324ea03822d4c4990b521afa7eed0ff0b3641220d4d0fd213e43e487491050352412a461c2a511861d726d6cfa91eca3e147298eed0afa1faa674cb75067932166428dad035a33a2705cc851f4d33a616f8f2a990b3ff416f909e80cf18dc00580669217242c0874495840a1252611c087190930062c38c2280c70a14031438198020e022e8c36725dd09ce30a8e0a819b033413942a38ba20a8a381c23f0e05259611e8964918f231c0144a0f80520ad45074291852200a226cc65309b1095e171825692c3258413c48d58af233a21fdc38d07f520f629388d4892b07dc24a45318a6220f263fc4132b392dc65b88f44899f347c267472fa54a1cbc5884b71a0fa09fc8014b6b98fe2dc42918b6a952f037c54b4d75a9ca35d27e7cd9f2c693f0e24e95589f77242c0ef4d5f9d5643748258d5f22093ede6a282b89f6300549f14f959a3e12627c9c13b025a00aa7a5caed2ab531fe294852518fd343616b8d0d05a93d1e2e6924c9e7711ec15c4f398b9a55c49524f2f8a5a12aa267c4cf093135de2e692a52a6e35dcab84d9f8442367a084c2d705aa042491242a3854654da790c2a105713c7e3ae82b89bb71c3c6ed498393060d8278dcb7705a53c3e7858a9e9e1b083c39387bc9e17106c20e8eac9e0f2a7c0cd90fc916f3e9c7fe82e5221106461ef861508ed02360c8808c9167159445988b68f0f1e1c7a2488d9f4a22347fd4eff8f7a11e430a83f495232a446fbcdf717ed3bf671a8e3305ca3922564cac916a613d45634ed1926623dc3de4ecda7d2107c7314ec59ff6440c82496191d513b0e8998ed89d470cf48ca8b1499bb337429a900d0af2402269fcd3f035a33c274ad0dd28ba3ff273dc311069e126273ac93308f939867ce82e521c5392e2448750952312242458a909c8f0e441694993805624cc4c946498b4e192271bcfb305be42ba478c8f11ff138be26081030955385670a841108263b8a715cf9d02e23a82713cebf05c23a426d0c1c51b413896042805780ae035a051c06d0145040e08184ca9b9b3734015469d8e6e1a724e5c9cb14a5387e181833c9c3b00d401f8e4a9c372fec5f495211671259e758910d12ce438a70cc20303f60762707c201069a0c526aac1c91aa938367fd86972005338e7068e0f1ffe3f447fc8e65284e1d8c6714e0f99b233747074e159d7e107c8934e1398ce120c62a4ac989fa13c45644e11a2c2078c2614933819e24ca707c24b10fe1eac86f90452b823a82063d5e9045e039c0638180893b1c4424e424f99b2161c12793b104213836780887f1e6d0ece38783b29c170f9c5104e059bb613aa6fbc48f1519103e0be821283931074207841b1d7506fe0e481bf04252b3e54b8acf1bee3f447ff8a4d1ff1380e77e80df1cc137fe06f8c8a84fb166c13e4dfd914a1bd26fccff921360b848714ded8d562c8a1acc21306b2342a0aec15d0629337629a85870afa449a567cacf1bda33726fbc0df1e0137ce7fe887f21b937c68cd912c9bdf065428c4ded81be3cda6f5d16505ae05540c04de988be11cc4a44ce38a6a338a6f2c4c703c61e0a6f1d103213a0b847fd4ddb8e2e1c7c391897e99fb33f40794a1b94360b5a6ecc5a50ae936b67fe8f65035a3c02382cdad0bd1133e2ea8357099e1c126cac04f0b3636526eac0df11b5374601f80351ca53736450805a9b7b36f465a4729810a1ca26e4c2ab1b55217642e87ae9b8b54dc3894dc1816602ac4504dbf8da6302a49fc93f1b7e391420a8e3c9b7f105c2108f489b7b35ec6494a77856a00a453b494b92962a726ddc7bd1a12034c1fa46c986ae1b22594ca61090a2ca26dcc9f11d5d36d60b18db49b6f08941fe4d7b8b7e35ea6dac0d32b9936ce2df92029b5f16fc14083d69b5b46841e04da98d7a)) (q (ReplayFast.packedGroup 6 0x2c92472d299056a23945888a3c932b260c2888a44931f2d6461c8c6116e631a24c6cc3716ae317c5b98c6693070adc20f8e6d25463a1a15bc2b7229d23a616288e892db3b74812960320c5259e31288da92ab392c0cd4063a292018c7aa4947861e021c10944fb89f62daa103c2071351251678b8e412c063c12497c2b50ea1059e4ca81670e25239636f89b0910b2a4c10f94810ffa2df46ab8bb482cf059c68f896d04f1204e5658b6b0a02066a404c61b2c922162184cb8317662e341848b948f4b120c5f5850717f91b2605382b515b118f631e86c90931054660a8b0102a22bba323c6cd0ba61bc2271c4e30b4e191c3494771a97e16ca207c1bd081d1c360458f56837f07545b181be8da7001c4428947131a4de44c745918b2226ca357cde319ee2e122c2d01d0c4a407a2b9d01d1faa407c3128a3a80c7018c80e455f8b4a0fd22a0c27f21150fde253937d07ed018e031913689b336ac3c5856b143512f636c86e11a611296b3d9232874f114c8cc87bc870b0a04744419fab76067a15bd02305024242117ca03083e442a0d7c65115a2086415b81ae82b3017c4c14155899a091c2c294ec81e331042418c48810f021c1aa94731a1503268eb8bec818f191408440ad811e32ea053c22f019204cc06380ad014e25148e8815501e24e5449781d70c86157c2b98b9b05f6194c4aa856902b22dd490592ab056a0cd419d837b0d261c3437186db0932477c2158eb30d5d067eabd8a3081930c94078842b01e2355419a833b018e0e140be811101c6032402f808f045e05a415a80a911ca13640cf81831b6a28020cfc38502fa032402f80c70152239402580f11aaa0aa419a833b025204d409b80e3011e08bc0b480d909b208142a083a7267610240f1884b033e259c2608adf0a6e204c52085ed142636e46a986970eae1db400043a78152044415a84a5074e15744d2845b11ba37621d3c1830152044404782b5097a14ac0cf83a708b912f640980a90222038c04782b501b2066c52086d3097a11446fc8a0118fe10bc6dc46d39ffa412c86e86811d5512960c1805f011e14dc36985fd08a617d4ab881a1094a3b4450046d388ba022c91f83a68a831dc4b1644d984261e940798d290d02326a1d3c183034210f45004385818e032402f822f030202a405788a0869b341c7fc42ff8c4a284a0abc1571d3610447484157883e104c85740c98742031c26c813702ae0e14117817d0da604a409a838306f20d3417f80c90f8e18e217fc0f10856055c06384d9026e04d4229845b06f24a04094834d05fe060c063808f01e205a406c8d5519ba0e9c40444d9874203c40ab80c709b20bec22d950a89b303c40ab8af907050d0e3e388ec82af031c0718157018e020403f8023002a03c4198833511da0de460e81e3069a131a0abc343026e0cd41c1815706f204d41178adb0a82067c0c18129069a14dc19a833b026e0444063808f01e20ad4215845d1aaa202426c84b70cde483c500843f1bb6277449295cb1429280661187370d6d136629b84d890132fa45fa87e5167113660788d551a3205a406c83a7874e15146374157868604dc19a8379026a08bc56d8541033e04a41a683830d7a14dc19a833b02fa04dc078816901b210ac22e8d5502ae194c371866509b256ec47286af93ba28045ea8a1489b31abc2398d3082af34643658e2f0c62055c3b884d91011055e1d3815718df3a64a768cde874f33bca768fe2868708bc9ca833506620de41c88383018e03c4117818124160d0c1d381550c720aa40458dab0e1a15ac7974bc9a24a107c75e4b4f9e722c4256dc71507221c746ce8378949b0ac41c14a259c76293479b4a1d9cfe293483749f98a4a2eb2127c2e1049d23a613a8277003a27e2063c0c701e210aa2cfc59f03d1031e078822f056a35548f78839018d0d0e0c08159068637aa409d00121c23abc340904e8e1b499c56d4409840a080c20446598e2e1c34652440996ee3072124c409049103c607880b101e204cc50e45b58af219622b3c40d204e15fc814440d8afa15e42bb902a88173a7473882e11dc910262048b6708162d3a124cec3049228bc80e4249944a0b8474b840d216903c61e280f10ace12ec5e4805f018e116409a812911d204dc0be824918de50a437c822f064a0cec1548deb109616d43518f0718f6379c40942498ace2f2402f80c7089a116409b84b5056a036419d89fb0ee2483c703824907d220524fdcea91ff6440454f89fa98df159c5e480f10976311e6f188dd8a8a23725e4c3a10ace04a409a813706f22f241a6c391047e0d34474854e9793159c25d813707420de471186bd072205f408880f1056a2f24047845901c6143c22691ed0de2060c3de872b18471944acd8ad09793031c94c823d0c712d9e8da8ee2969f404489a82e1216d10262048421144a3a4c1708ec6945f0b8486249f3861657dc244848118dd16d699193428acf287411785b500be159a1e9c8a707a61a5c706910f050a3d124ebce8b13e6275a512cd4d0842102473445b5866216d24f9c9f31d152876955961e93db0934afd8cea8cb31a5c32c47b79dc639641728e6e8b6b0cd411792ab24161edc07883cf07060de429b86bd098a078c1b1823d0b6926e61c183790a6e1af4035484b84262ddc61140f1867603c21e9d0f522163ffc0318f4081e3) (q (ReplayFast.packedGroup 6 0xd868aa83611f9a0a147b843bba5c21364000810b0776018c94c9155056a03642d5888d1e1e1b0466e82ff078220343b78629100239941728eb08d83017c22a844b0b1a22dc404819a8c533bb47bb8e53009e1e222d5c4d90002042c1dd806322aa029c15a80d91bae3c3c2d5962f186234bc5ab840d1262045c46d8e528b57029c15a8baf0b5618947d4461b89122cba1ddc0d907760fe41e2860199ba059c2c293f31fa2013c73243bb814e018c15895b3056a0eec2ed8601117a2054787951501962fec5f491690a8a4b945fa4601856a386c8ad881508aa112c2c68fc304a10eee15482b50776545440a8f0f04a23ca45c145aba99e2b5a26cc10b05620004518838286c323447b08f5f1e3a259c724410b8162042a117cf1b1436064c36084d906c105663c581932781042e1178159021516168ad816728064fcc73243d3a05a287483c42ff9cc23fe20b3c1671ff108be0858001045e0ac41bc86bd0e8229fc22c92d0845f042c00080a705620aa407180e506f20cf435e8cd7094e08bc37786e526de557c4d4871f014a1312117c0a7067a0de435e822f0a6e48e2117c3152abe08f4483418b81024912085c2b103160004085832703c634e4263410b845e00040c5810b01c60394053833d128e023c97080a7056a0eec4468dd71e1e2c5460182fe8777029c06c88bd0a210bfe52082ff1319062e158810b0f06000405380d90a220eec0c5833c877703643c185111e1e029c34a83d319ba10ac1dd8e2b15c90f4ea8a8783056a113412892e11029062e253889e82172934000c10b00020bb4199818b25c229fc14d844b04a2091c16e857283170bb43f44159845e1fa2085c00105da555c00082ed06560ccc18c82dd03160aa405395b307a6036428885db2532029c15a92e1139a23d41cc87f70f8a056466e8d550216098414493f3208a3a847158ce082b3163422a81591a650f4e06c89fb014e0ad406c92e1139a23d41cc8c210fee3c3c045885508c60f4c2958c6518c20b44634418b831608be22d95f88317029c19582dd06320ccc00082ed2b664b842b989cd11ea0e643fe879b162a08fc05780a902c2559c04782b50552038c072850f10962ddc0c18db9031600ac117819b1b6a06d4568457381b2144654f8ec482b35924588815889f70fe41e292ad1fb6022c5674167a08a580c750410b998e291428494331cc9018e115929903b10006195833306320c04154800106ee0db414d810b25c20c0494c80a706ee56cc14d836d056a29fc29b84c5079e0f340318b790eb223d4222815508c613ec0459377099a275ca7081710a8a18947e341558dca1b742fa897e80c70f3c94c837705360db40319295058a09442258f5703420554251816683432b6c4fc8b2682ab029c15a848917762e8c5e1948115b9018e29b95e906da0ddc15a80630896022c7ab923902aa3644364935115a2194435b9481171e2e5c0c2888480c74a6405383772b660ad430d8062821702bc05480e501c6029c53f85372ac2131422c844d021648e4128851116f21d645ff892903420f52288c493014e56cc15a85110ca2327435b83990ff21fd441887c9268215cc49480628ae715cc6128bd317ce31322b9c489090231aa288c0a7056a05546c8861b1252194464e86b703062e3c442406395a2194435b8063073113ee231808b1429059e94c81551b6a264c1488489058a4a244ac4155856a36441fc82b515a2194435b8a9300c71ff442289f280030aa419583330632059c518929922aa0c0416e80a701b2018c66e842b1aaa132c25595b311ea27341cc87f70ff61f1443681550bb6091c23486d50c0231f4130828927e62b7c12687b30f6218dc4118853092218a40008e5509cb353c75f4001ac0600040b88f78848f029c15a84e482ab3374230808b048e055427f83ba895712ac9f990532c063ada255d0051faa50cc735406386020dfc8aa82dd00c612ac22480a70eb20ad494c83012bd20f3c1e683c52ace12b45bc89b71da2139664e84ff0d6d12ae15a929906a6118c51e808b0d8e0ad494c8353014e03641e683c511ea2de450a84cd13ae1b140cd840d0b2620744b68d690502580c6574353ac9216344cc8b110d89018e1bf833f22aa03641e683c506a6148422a8449095a14ac031840d09ca2b6c255894510de0a143d59141218e226c8a644e5ac0257bc27282851a91139605395b3056a036428891d7164a2e8c241965686a7029cad9837f056a23941a986c72c823d5c231842d140112ae81085731cd5059e16e80a7011e038c07280a9015e02c40b3842b1aaa132c22d852b139e263c27f8d550856337415a80d913fa14ac4c687cd0b0a00ac9f98adf00964474890875b1d6d059e18080e508ae02c41bf844d2502116405780a901c6023c05383c5098a059c5bc8b1511ea058438984ab139e13fc4c744ab89f6260a0b3c0e501c6023c497913102ce139428787130b55059e08582b50e9a0dfc05384ab02ce26d42d5c1830b5524be15a819b131a451c31291448b570ad4b00899516d62ccc4978585050224bc2d5908a87fb2e2c56c92c9106a20bc3ff883f07320ff45d34ad9a3ae2e7a522cad914892b7e81d96031d212b6e8eb8b9c95b34fcc72393152c063a02522d3f31c8e580c71e4a318a7228aa50ac4cd083e275a501d091083e3a1a500c5111666) (ReplayFast.packedGroup 6 0xad406c855d2986044c94c807919ba456c1e9860122b237e43df8e6528663f4203cc2b52c92029c97083db00be12ec25a844b008e163442c81411f8634ec12883f1129e066c0d44073800203f400c832706660ac40628073154201e496b82b50cbe4b846aa883880f3489c99d86e50dba12d48b583c525ae0ad44b9865f0da6092441c40738002006419980fd05620c9c06282a90dca1b7408880a7056a0f6cad9837925c2596c2af81132532042c03c917f22ca0404443804723b23acc26c812b23ae2d240398af48257029cad982b529aa58940a8839909aa1bfc3fc4113814e349a062c2b50aba0e0c1bd94c301624b5c0ea81bd05522adc1a9845f018a594404589a881fb03f4089805f0cbd03f60898001014e006419980fd05624b84af482a9025614ac25d84b122b611845c4808b184229f40d0412b814e0ad42338463096a011c0458b8922fe308453e86ae82270064000811303aa03f4095874125ae2adc23180c50c8d04ae000811303aa03f400c833305620dec15492d7156e2a842338463018a12d402387032712174c51e411380320ccc15889b881fb00641998001014e010c05880fc82173ec41a1406b98f201aa07ec0fd0281017639b805c8033006402f865f00320ac4053813900020aa409581131f621f1c97080a7067a0c0c06c810b19ba0f4c0a28ce30a1258a4512827f1cca50cc7fc414587a6245c3df88f080330ac40538139067a04ac15a801925ae57a432f8aa1047e129c1fb8891256644c441c40198562029c09c833d00020aa40958113056a03647d8838306f2258c3e385f50dba17f437286a102820064023898719ba55a447b9637129210a47598a230ef612ac64e86b70ca22b4435989a1189904e600082f905de0b74154812b0226036409c8d550c0104e616e80a7056a03641e283cd0896254c1288b4f0a2223d45b886232c51044e158812b0002029c08992d70a7204f419e95e92532197c23384630ade009411f84b5088e4cd418a4113a5c2029c000812b0552044c19e83032bd204e4085846122b6022c7f4410b814e0cf406c84b502163a8c28841399c460de429b930d0d7a011c8bf83c082270b7417c84fb05f2277c0458c21022504ae15880b10152000405380d901c614fc16e82f900be04bc025812b19ba1612095c0010162029c1e280e30a7e02a417c805f025e0b74021808f02220ad42b9875902c236d42878183035d044e16e80a701b223d4288410b896a011c8ca917f0eb2378a064c5d504f1030611581df025604e40df40bf9dda237c78040639f4a3cf40d690fc80bb1cec5e14001814e00041dd805d00c64b8404988bd0a6e151445b409380be464463c83051259018e97083bb0216017415482b10002223403192992bd2029c15a87e90a6e17f47e18093102a0944225915b09b1024e1d986bb0a36127c644884f293d01761dd810b00ba14f4515405da5c201741dd800102160ac41bc86bd2532029c03c95e9014e4c3429b859f098a0f3c8f683c1162a2de408686c7048d01e635e86e50bea17f403c823f13660cf4ad68b150b4a369203cc363047a26cc19e84a7162901cead594fd188a1cdc1948c490f2e0c9c3c6951718250176000810b05620aa41dd805d06f21af494c842680bb0324000810b05620eec15a809300ba2d242448b4c80bb0ad4085800105620aa41dd80c90b56176c049861b15a217f42fa86e506f21af405395b32bd2455406c839923ae1cfc3fa87f70f8a01745638b57166a248c49389250c0602fc03c86d110d22d4c0a48ddb168201cc42340798e7e044c03c8144817f249456383990ff21e342fe86e50d7a28a494f8b4116a6268c0398e6280f31f241c3816b017e1d8403c829700e2013c16340bf818202fca8d4145851649c413282e51e3a3924027951a80bb029c000810b05620eecad983990ff21f6c06485ab0bb6024c39f91d7056a186c56883792bd23b3424482bb294224d449c8acd02ee107c02e864f05cd01768aa805d028905de05382b5159a08fc1cc87f90f1a17f437286bd14524a7c5a18b65134601ce1678e7b180e128202ec1130f6e01740bb8fe700e60b1e55782c682ef09fc1729096828b49c41728f5f083e3922049c2b1055216ac3779299014e0ad431480930ca24a540a28af5186e2e4c3604145814e0ad476684892942311457d8525022e280c7b5827f1de5024e15a92990dde18a405395b322aa03641cc91d70e7e1fe43fe85250f1a1f6c3cd81770126327494a8b028127045caa5932b298a051c0a28149012601943b2876722e21b141068a0514121d4a362c8ed0d8a0aeca13961b05cd05de8eb8525014e56cc1cc82b51d9a122415d94a102ee327494a8b188d8b31c4327cf8d04fe3bd20bbc7fd0f361fe43ed878d02ed16ae15882a9056a1b1430d85ab0c9e2d22363cdb51325186e30d8b268d8b029c94c82b50c5216ac327865115ea30dc5c992950d83588cad5464fa3ae148438684628c5318a46c89295034118a6244848117462edc8eb929523ed16ae76694a1142903261dd800102160ac41bc86bd05524a6406484279a561bbc37285f50bfa0f149b4842708be1694045864f11d90326000810b05620eec94c82b5102a4a5406484d996722fa46c18bf481930ad42448701019105de08b94c502ee0b9c20f827f1f190f0691c806b293d)))) (q (q (ReplayFast.packedGroup 6 0x2d48aa41a18c3a234c47989e11362066c0d0963d2236116450f47698c2a1ef40fd8209030211ec0c8825108ee0f9c58a8765019e164c15c861d03520fdc05a802d008a436c47990fe8ecf123c61b476588f6064430a825108ee0f9c3de81fb0412060458a856506560c7c15983a1035224741fb8aed05ae2cec5484761816e2aac5298a81029613841108737071a20d441787ff0f221e7c41f839f02ea152454e8521034e0e8448e8a668eb72c142708c648ea72a943a98c33091e475c62c88d318ba33e4294838116a51d4e159848f18b11cbe3a38be48e430a047c64713951a025c59c44bd998612f2385c91d08b63862362c539123906a630a8563011606a2136c4190af609b21b0d18f23161b12092c1251cb907fe03a802f01be07fca6e42ad883e097a092cfcb024a3dc2136d40300121dca12fc57d0c4a45dc525425d90c6206413641258066107c7c1859b0afa013c12f8ef901be236c5a3954d00ca18747c883610eca17347d6917104ba0a3ca95812484bf00cc20f8f830b3615f4027870b1f9a18949f888db0792215c42f886101b20a3c8b886370f6a097c2d0952d060605a416e8fad055a0cf4a3686048e173e0c38584591f691c2e019841f0b3615f4027870b04be0c0c9f9887112420b7434a8169055a0cf2385c57d083e1eec405887c8b0b037c20e88988217042c4bf45358bf60cc418c832b0666115422d85390e160b7415a861d0b0a4fcc39087130a6a15ec17d8ffe8e43397c77d80df13951c4e6808e6f16ba3c222c2c2dd0b0a0dfc17d82f905da0cfc66e91550e2609347818fd31cce375480447138f561eb43e987550e1a16c443c8553207652ac7bc470da15e449c0bb8fb28b0b3cdc75090df208a3fe406f804f0afa1612385c4551aa91c0e945813324151c0606f8a3a8dff45447af81ad1f951bde2458a8e8ddf080c0fd81da88d706bc4c743d983c20eea0ffd17b101e014423581ff07b11b962fc8bbd063508ee11d93fc86130c245d844659006203440291710ede22a21bec08f06fa01dc23286e505f21196047837d1a521bbc6e7808f06fa01dc6cb837d08ca03ca1bec3c508b21bdc377812104161c743938715040a1c8c1c784b5097613ac378851b162a0cc4099837d18f6370a37bccb70ddf023c25f8d2901e60e4c8b08c8f071e33f417e86e527722034402876f0eaa1bbc19e86950b82371a377cc8f02d2168464d46e5a79a08141c781d111d91b766fd8e2884f748ac13d81d8854711dc15184788dab53cc23046d38402081438940ff81fe2cf2364c9f513d22c6c48f46c7a09e0a1478946c5807209fc9f646c180720a146b894228d6700e464c46af832e4892341c0a7056a2bda066c57511c2033233fcaab09e62a92311c58b2c8255644b589a4824b107c2be812516e21e1c7a28b4f2c06193c2c68df8824b18148f2800080333fdc82190d10afa006474f8033083e013c0928f3501be1e24327954d11b61d94858827f050a18748b8906d21a6514c22a858d051e1cbc15c41258cfe05a40928f9b21a23a7c31190a48cff3fdc86890430b363a7c20f80190afa16843b2876f22e22184a2985b1051e187415c83a1214904967fb90d12086166c74f841f003215f408886270f060e8433f85a10eca1dbc8b8886128a604942d8467f9d3e05c48644627883e15f42cd952d19c216dc3d587ad02e245c43aa934d0b62547433f86272939006686880190836432200cc0d9208643442cd8ff70afa36c474f8033009e01943b788610b661a5400c464f81be27aa323c1131e95188e7fb8db10c520b74a9695ed0f5642c48bd844d097612d431190bb219a430466584590a0a01b4ac090d28c53074408994bc8c4707446d882f90225188606f88730ed21e2230dc0df12cd18064e181d102fe05f46df45d58b0210443128cc88ba71d0c31743e5aa8639cc1f245ab809e06fa2cfc6bd2a19144691585108ae723f419e453fa05e0a0482a4511938a076a27dc8e10571136e01c93d903a913668288fd105c240e2258c19b1abd12ae19a82b889432e145c1848d14e10fdeb0b83df83c2018c1dd43db8c4a104438243d383c64e249a143c9883e53a21ddc3bb07bd0f0621692ac87770ad41fb891507760f4c59483c907b62ad44c98aed0781048e01885790c6a03bc09144278d061a1418d43f787ee109c59743f7891e0fdc5304427856a183c59443f7856a0f7e970861a87772c9c30d848b07750f6e1ed843d165a10fc48a83c507a62cbc39d848f14c2029cb39881b15860f441ef8b2b044213d40a585491086136c3c6883109261384598890f098e04440ba43db84a22984245848f164e2cbc1e283d3856a2984245842b164d0f1e3b591fe878314843078915078210f422f92cd03220f1c35f43c1966617ec69543bb856a29821d9c27911d90d4e6b088a686870b4c16a802328e50ca69a58f9484db16fc13643159dd63bdc1408ee6860b277424488c685cf1c4437b42e38276076c02284c2858f0e2405d870a848f1264188872083ab00e412541bf8066356a0d7caab012e2d620d4d5370f7905de17194ae82d72ebc2478a74828b0f9c276413984063faa095c38b070e3042085c2730d7d03f6a298eb6818b38ec3108e6480f3578c5ac407387960122000c07300be197c000801906660c9c07e80730552024c0538fb10f8e) (ReplayFast.packedGroup 6 0x3cc1c8839507b616e42df8277034a34921edc0f30076371c2bd83da8f9b25441be8cbc8f8328d46e5479f850a1624020824b0f66202c90642f387220e4c179933a8e3b1c748704797878a44ba23cc93308f11e466ed8afc818700c40b880c28edb013c3c586970ed91e2e210891a8edb1db43ab44f389e658d23c4c0df14e91dae20c8c9e8ed314a443a421984324f7a3b2d23b07751d8620f87008eb73bb47d487011eed06a6b02841f03511d4e15a8a748e5f104c43e471d9dbe3fe2389c5370bfd1c168ad819a83ff23d43438a7c80a301440ff46d3896a3d42357c4b91ebd019e01e88af277e019c3d946a98f62214c3d9803d05ca18cc4158d848c9b50a44af43558dd60d521d7c05f0d5d033601280cc84770ebc11d464784061b4a300c37d0c01005e00b8e7286b31c741ac449584061252064c0c9257d17fe1b48ad2828b1a340a2440983ee1022246c2b5091917de1be86468bcf0b746f245c591ee36ea2d7c0431b4116062c087048b5b017c7dd43598c9a0d622b4c37d1b7d153e0fd92cf12651506961936289b7508455343818702143426d854087030acc15a8a8d0a8e2fa439f854f0bb617ec5fd88eb0fee21541c08bf52b624d1a2a7c7472396151e5f88815090a34422a0c2b5151a374c1598be923ae12145f8860f0c5e14843a193192b6113a6394827889b70ad45468dd3090a2fc42fd82b317d2386c8eb83812b6112f63898b828923085410b821914a112369e5806300011206b2f9626886b17349e58dc486ab4f2c4888645053e3ce2031c2a90b9a49346a8858b162219a437086d90dd24f2c053823d26de2d3c13c92a5011619141aa82f1002a008c9138d810a9e0b5c2d28d09144610a40318ad087fb17f4452897e87d7122464a4361aaa20cf21a0c3411c250d4e27584e90b4e0fca1a0c481091231d20d4ce59082239520c8c1710b55026e30a809b08ee0f9c1f5825108f6064439785e68343294c2478b048323068430a87bd03f6026c104818108ee0f9c2d3825103223c342b485630ab22aec1a081a9226e3b2c1a98fb88683158c30a87bd08ee064412883e7013607ec0d085591e1a15a455d82090302169c23483fd06c20d0421a86950b26158c2ac85ff0c3a16b221ad1151f5e0d4c75a434188f6185423b8f0d032209441f387bd040607ec1048181013606842ac85690ac62aec92685a708b217fc21a84550d52076c1a083a1117d0d061fb8a7d079e28cc1a0819a87fb158c0fd924d041206042ac85ff0d2a169c2c9861d0a96217c41185ad0922123406f83fd1f0e1164775448d9d0a3a042a284551d0d0ff606f83531e46116483f43618d2a158c2ac85ff0c3a463c66a854a835318542ac84771e1a15a42b1809b157606843de81fb041206041f38251032211a40d483fd1eda49347c6807b0b8a205c7d984591dea037c1b043fd8b4e158c018835320b64074027924d211601ec2e2918f102e207c88e876f08b2019406f8f5486a7176c0b88a531612151c2a2848f160a0d6c3559293056610ea0d4c1a10c2a1ef40fd82090302033c101847707ce0fac0c8847b0ad211a476a8e6f1cb20d4c75d93b9100645ec0d4918f1d110d4e22c8e4508aa238c1fe41a18c2a1ef40fd82090302080c23b83e7032235540d0841d083639bc72c835308b2391422a81db07fb3b6c1c2c1ad15910d4e30a8477083a106c1f3819108f63b840d4838514f90686a758d55013611a4af9803d06a606842a685872bfe15f48a596011daa12e422c91452be206b403a80df0f8210da0d0c61508ee0d4ca75803d07d60f9c6aa869504a21ef423d846907fa06a424684592be2068422a81ad143d123639786051aa50ff62c9856304961eac3d987af0f5a45ec3bb919f0eaa0ff4af884592c02463ca2d924d21150ff6456848d01be16bc76a43539d92107c89b41a189b657c204dc3530c2a11dc1f38191034235542ac847b04a20f443de81fb0412060458a80cf0b4e3c342b485650ac61d4c0d494eb2be612f404d81a304365654af88541035a107c54f8ed31d0a17dc13f838306320ff204dc47b0352185423b83eb07ce06446aa87bd162a033c104856901360b7419e8a9f09b657c402288d30ed600aa26dc541083e3b24742827f09b5150676a87eb211512f62c395ff0afa452cb0084bd0972116433a82fb07ed026e01e8d550ad215942ac8469049a35643d587b3001a03a48bd87771da20114af8809b1d92463c742409b81be107c2a0809a8ea70d4c23d861504a20ae21a9c61508ee0f9c0c881a11aaa11ec12887bd03f608240c08b15019e0cac18f82b3074206a43a984a11aa611641a947538aca156459d8dd90212358a0d0c47b03221854128847707a20f9c3de81fb0412060458a87530ec20684290876505661d6c39b873b18c91d6e1128549108620c4247875a8ecb1dcc11291d70a924c5c3b441a183221d940d087738e6e1cfc61c41a18c2a1ef40fd8209030211ec0c8825108ee0f441f583e7162a1d4c3b28761019e080c2b481a103b607740d48fb7044a234c059802b0ed60cf40a889b70926137441a882f0ffe20fc1cf8549070233ea3b5d37d063227423b4cc3909c22bd20d0c61508f609443b282b90ed218543de81fb0412060423d819104a211dc1f38b150eca033c10185930352234c4f0819b016a06848a240b5805a)) (q (ReplayFast.packedGroup 6 0x4bb2404c8090df10a0e18a8283050a3d8a40bc86f13d920567e08ef1050a3da230bc6170571203e16f8018901336a437846178c2e0a92402c11700c92006307939887fb3db401f900880ef01dc1fe42db80ee0b6a085c077021518a603b86288e5301dc394432980ee0ca20aac07702a9044e03b8112818301dc060424780ee091a2afc0770abd1fee03b89468fd301dc66b422f80ee08ba207c077081d021e03b80868c7b01dc31e47e580ee39ea3ebc077180d17c603b85f08b5301dc2d444cf80ee133a3e6c0771aed16be03b85ae8f8301dc698477180ee336a3b0c0771a15070e03b81c28eb701dc4d7465980ee19623a5c07719211c9e03b8cb28e4701dc625471b80ee25fa38ac07715751bf603b89d28dcf01dc4de46dd80ee1b9a264c07709911ac603b899c8d1301dc4b9465d80ee25aa287c0770a1d029603b80a4860f01dc183400f80ee003a2d2c0770b490d6e03b835a8c9f01dc38d45c780ee171a325c0770d11188e03b86fc8c1301dc32545e580ee1ac21eac07707a9177e03b86088b6701dc2ef449980ee1262109c077042513a60c387e4893b01dc15a80292372177c6c04491892224ac43b4491891621da246d0ff1d52436c7ee887088732ebc04b8b56886b087c9834433819e3e4a1edc29f169d0f0e4ea8ed684fb15f413e439580ee08a446c43938d0e4d421c8c14b0e7e13d4aa543858cd200021bec0770c450bce56e848f14910a8e9c0808b054501967d4837d1f4e3d94729803300a23eac2c182f31f3a189420f82ad1dda11347d085bd070a215c42f885b22f618dc8cf85e50d9e04942598fa31bbe10cc21c8009090a01921c2cf651ca601447d5841f0c4a160c43c8f76855b0ab4975942286fb01447d586251eca0bcc7ce80511f56112422b8fa1113a3bb2179ce531eca01447d58fa908323ddc107c62513ed082e1409430840b05ac2448a7a80a3394c0288eed08b23ea47ce82051ec901467b2808f1b5a12347a38051024a082c2c6844b041e2c4422a849d0f7a1e5a107cfa9083e00bc047861d0eb5014606f8fa9083e082c2c6857d005e023c6d6820f00a23e7a107c0771f523ddc46d861d0cb22c441aa86e10b4a2592105cf9d0c9e3dda028c44b00a23e82102cf771ca60ffc6e8880322f645c420c876b28a6279c147848701be3bb4229936f1f42463c7c2400180ee00020fecf4520060a1488741a580ee13a20c0c0470086119a090c851087a51ba061d0db220219747fd4077834a081403b84bf19e234dc6a18c8b0302330425c8d3f191e013c061812080eb01d42de8c0c8303322c03b82f3097e33c41058727041e1c540fe8459089a04840c0862f0f7a05c464e4205834a50b403b82f3097e082c393820f03fa1c8c1be84b309d60484102844d0f7a32c46438c9703020b7c58a841b0666151a102c37d1906069403b84b903fa12fc10281db0e46082c25984eb06fa07f409082f30416321c656818107090df60d2807705e612fc10581fd0e4612e42598cc509d604840c08b15066619a41be438f8066108464c437d85e60e440fe8205071e0dec6e181dd1b8e10840cd41a587220e541e181a506fa32e41c98e31050a0a0467693c11b250df665c839306fa38c21c9c43500ee4f2c22c8d930fd633b21bece2d291e1eb43aa8c8f0b364fc20d2c3c3086a0694658803306fa38a436e83db0726092a1edc391072a0a141408ce5278236321c9c7af233e10d41c9888b1c410e4e03b84bb095a34541ed812086fb01dc9e5845906fa36343df8ce486fb01dc22c80df19c906961e1843506fa0e4c64181a5190e0b9445787b30eee16cc2488cb48b6700e403b93cb1926115413f93c3035a32b20d2c0392852325c6b282e10f62214c0d293ac892300e41c883950bb6189414287d71b7a4f446514393878600cc647804f0b3610d41c9838f024232dc21086970b6e16cc16e885f067a18dc8df437d991e166c1e1843507260df4248874b024232dc674869705ba16da3a5c37d00ee11646478c87196a22bc392c7ad0eaa189443c4491883604821e1cd4319160f0c20f837d19e2350c6478d4b0eda04821e1ccc11a96350c6478c8b0922351c01783c289233304645802f1a860bcc03b8c8f0e4e083c8f28dff0896107c3b087bd274510d62be8d2087b71aa470443c38c4a1d8203ccbc100f1019e172806685e70f1403b42c38b063382127c49114ca2b120d2c697024103ce46482c3047101de03b8cb1049e0f0c03b81a501e6322c64382f30f3e32d2179c20b03fa0e5421a93ab192632e413f84110e49093e1e1808f00ee069410581fd072a0bcc17c8c8b192e0f6c65a8435278a4eac64986cb197209fc12743db80ee322c1e180f319fa19721e1c077197a0df4641426d8af62e1a03bc0f3006a06946478393071e4ffc13680770f9a34a465e837d19ca33b4666841905c2338448281690d2a255a136d3ff191e013c0798035034a0e4c1c7826d08320f0c06c80a707b6019434a876f101a0cf416e82f905f6470c678874b1a950f0e07981a504da0f0c1ca86048787323c01a861d0ed509b6647864f1a8506960d293cb19360f0c0798c8f0c9e1dc406f826d1a851dc604789ba87b7013c01a857b0b3610643b841a5834a0f0c04787c1050a34b20d2c1a5078732f41be8cce834b03cc01d8dc7034a0f0c6a341a59b8e) (q (ReplayFast.packedGroup 6 0x21822d3c2fb2409167eb24855d18e5156e8288eb12006189c88645539ffa412c8828f3f1d562cfc27dc039140d12ae7c58f6b05023f1a0c2c18503ea1fbc1a4447d8fe21f62005d3bf0f66002c34c420f8822083a223c6e10931108e1168858882f243c4d944158cd2131201dc03b006a010471a43ed81be160c0ea88990f660024a0743eb8446087456a43df86ee14ec3e586712bae04f4afc41e786ee079a1edc5fb1486234a00dc5590ab6006a1dbc5e12525019e2bc8066875f1a5c01e82e5115e35a43d8855310a64f6a1acc6e519ce19721a9c223287909563728254860f02cc05582d885ef0bdc20b84151dc10bde89284211d790bd6aeb813d05f6131216dc36b2bad0b662d383ed002e00aa16bcacb0a022daa16ac583115e1b3c42e42cd897612fc3784293856a00a44c94247840207e41049675060d067e0b8882282130bb43ba40d7806657f2066c7df0a52149455f401d8dee151a00ac0a5002a00740118729075e3202031c2f10ff63282025c2b105e219a4053833d061e018c06b850f00fe038c07280cd05e20c3c322876106b20c4406c80a5047e1b2c05783af033e012c430810922b634641238ea110fe39c42ea8e6e848f500c44c8ff88213346438e915b280636e2031c0a705e219a419e8311019a0ad40528645047e0424370858b0db2018c3eb849911ee10a47598a232c2e3642084d30d019b0bc40528645048e1d0435280cd05ae042401184ce848f0bc405382b5014a0cf425984b9097e0c3c06691950e221b841e28b15020a113406b82511aa60fac6c84105914e0f7a06bc0e501c6021c28740cd861e0c4417880a7014a0f1425f8669096612e41549195162a033424c86bd13b64f7428783f6819b0ad4173845900c60fda052d2e10dda1bac36d8a1705ea03349e383690dda1bac70880a5014e0cf2066c0cd06221b92066c66f0dd6033405282f50dda191411f88bb11c20edcae440cd81ae191411f866f11ee0ac406686ed014e2c5432282f529c61bac187850f020a0dbc17b86de820b0ad4a508f572262364206bc0cd0c8a08fcad4866f11ed033617a91950c8a0434a9186e30db64ce42d286910dca08fc375816529c61bb4337849f11de12cc24e88f70d12007415c850f1bd1029617a80a5019a1b8c36d8246819b1bb4066858f0c8a0bd405282d9047e23dc6ee80230b9e118a052c58f0c8a08fc05282930dca191417a94e30dda035c0869185059a041400f802306d2163c0668669047e118c69582d50c921a4c2b18705088d0b566ed843f06a50a4e32283690b1e08fc27d40d78c8a163c06686ed0dc608fc23180d71176171a06bc64506d2163c11f84fb06d20d2c1e78f1e819b0bd437186db00b6191406b836915da0b5c14982b90d1e0b542c780cd2b290b5606b83690c8a0bd402d8aed05ae0a4c1a582b90dc61b6c34786ed047e19bc6c088ef019a1b942ec8c0b0d22110c321429381ae1b8c11f89ff0dca170c3068d8081af191417a805b15da0b6202dc05b0c8a0ddc1b782d905aa007c01186e30db60dd418882470652035c149866f10350a4e322823f1639035e15080d71e41077e14e827480b719bc02d40d78c1e035a02dc05b0c8a08fc052c8bb0ba5016e29d80a500b64c4c0f040a58c8a08b42ff82f125fe0b6202dc2b900b6113423d879680b7117415c80ab05ce191411f805b2602167c14e9233014a10ac89740a5a6324e04b3d948b0b5e130a02dc2f72442247415240078dd21b8436c86eb0b16016c24c835b014a07840ef864505ee001c2e892270571077e37586e9014a078425b81df0dd61ba414941df8db21b8402d84990dd6162c1ad83db0dd202940f081df0cd2457c275877104cf585c0b541df8dd21bac0528d1703c1029622c842b0db21b8402d849906b6162c05886eb00be44bc33288f68113029c255405b81121ba4375805b22ba17ec31f871f00be1b6443081df089611f405241df8dd61ba402d81e1097e1ba402d845e81131ba4375805b03c2213c31f871f00be1b6411581df0bea2184b39808904cd016e058805b097e114c2fd863f0e3e1bac02f86d910c211dc052c423225d016e37586e91bea247442785fb0c7e1c7c02f858b0db21b842fa89a310c202c405580b31bb615d4052861712820b6c02d890a8c2f1bac02f89a3045208b404cc66901310296a4580a522fa08b49158616909f1bac374935b22d612dc22981e08ee304cc58a4715856a00a445d4705ace6213a003c28f000e2382372c6e30db61262102c6bd1b1105ae102848b02d51196027859b08c919864c38909067918be2fd912e8b8f112c317448d8d86376a213c2af056a3642056c427015a1d1c35285c70b160ad4014866111761c52056c2b50052109c2c587470cc622ec33687230d4a171c22d845308b210ac2ed8d5505560acc19d832726de25e43728e110e0a02cc05586d70b5e026c200848d015a218c06b448d8cba1aac3298695091a125c3b8844508762c8c07647058cda11c445f85f70136130c1f8849f0e0a382c74a442798f2109a431c013056a00a41bd94d10396003c6d14427884e0d6a430c58b0dc217d42d28574806f06b4a3b82e5006d1aa62c386a884231b3c108485bac7a46e242cc19306ce0772427d3810571212e23a82b8906b003c1f8482f89265442411c2df240d206e01482b911c2) (ReplayFast.packedGroup 6 0x17456e80a7078a05aa03bc05d15ba192407385370776069c02e8add01ce07dc5df818700ee483c249821914fe04440ad85fd0df22f3c3c98795106e1fdcaa291ff17320da45d1415b80ba2b740ad807709da039c0538a7b05220c3414885630bea230439587450fba2e8a10cc05d15ba056c276920f034e1a8c07380a7052219bc25b821904aa04d41b986b923fa0e2e27e8ba286e7039c337805d15ba029c148830d87c605aa12ad22f2c6d086633486710cde0a4412a88f71ae901de07382910e1e1c7c346807725fa13f41d08ba283ef017456e82912a76127c34694670982110c6c041a780ba2b7407382910c920eec2928bbf2a761b0ca6f868d1b01039e02e8add178a039c29085290a460eec3138bbe81cf017456e84fd066a2e8a02ec05d01ce594c6ba40e781ce017602e82910cbd039e5d7848b14f501761dd805d178a039c5d1852909f9039e19583bb00ba2f145c294f9066e2f0a02ec0e700ba0ccc5c2405d9786069c0738b85077601740fb8b91043221243ff91ff062e2e8a10cc4ff0616300c5df41f789fe08544948bbf0a4a0c2c27e884317460dcc3d341a7877608540b486770d221a1c5c88bc3071605240fb8ba30db208643fc87fd0f1a1f8443d830d18b613f461787e30d3a21a40d380310af2107c1e481f5017628ea0fbc7170e1e039c5c283730ce2553a073c0e7056229ec245855281cf0eec08b82dd02d22e8c27e85210a4a2efc35d877b093e0de428d946700ca07dc1018495087a039c6ba45afa50e35d22a9d2e1175d13f68eb92e1175e13f42a98adc89ab0e8479f41dd845a0654480804303b911e6a469505252d0f96295967c86c701143a7893706c50c2604083288547029c0bf817d0ad108be053802911cd074e334885a838b2aa454e84d514a506eea6983e511e9010e9708043038a06ec0e981d1045e4e4c97f813d00be04cc08882a301563e4a151c05f001e0a8c73a89330c2a15ca151d12f092200741ed894f05460cf43b98a2326724c0c36886e085471d1c0568a7728d908be0e8805f045e02ac2d7422f866e0c7c0e881c503a64bfc09e805f0266010c21487cf1cea11e4499861127021c7c38c808317fe44c422982a3045e526c1d58d5306111f3e15882b3225d1e8e253833c89f73d143c390511d62400c27d910c8ed7437c8228ea10e2b166c4104627832a189a379c81d0e2a0a041428f248d7f2ab435ec48f18cd030e0618f3c8ce7104464f464781163d3a2b0c539254d0f6604783d88037158400d42938c1e0a4a105c583041515ee01a876a89e30dbc37941df8cd213c2042c08503bd157e05289ee8ab3001c02d40d78082035a043c1f70c8d009e1018086802f009c00b44958086125228bc111190901de2fa80768a2315eca3f427b8a2209ea0aac5fd02a9030606094b0810f07dc04345158d7a2aaa26bc3d1056612448ff87f9106257949ce43f18a2a11641f8883508e2072c8ad962c804300a4897843d181200842ac83cd08be157c38c92db0a2e11c426b455f887a45a4aba82032cfd008621e81990a0623dc768813f079e1afcb24845c8027175429087a3087a4c642818851024230240cc8719093e157c00980211da219cc00047a3856a14841a0852915a204f451645d58d76148433895650baa1dd633880008bab1aec014912f2632140c09f926f11ed07b624f85d4836314dc4664175908621043c6879502ea07b40d843c1811e0f0494b446f908a1e043f9879b042a2f3c0c3929702da11bc0fa4771889a57a23b6c68712511da6ac783008de745f415a805b0de5099e47b809b04cd1d866798f128eaf0e844f0474f8102565239ace3b1cca0a1475747298a7604cc48e471b8f2e11721edc2b500520f6a38acf5b04fe424a342c685194d1c160be817f042500ee01d8cd91cce00bc7814615aa2a184430a890e8def20241c146f18b1e191438a46e5a3ae30ea370cb0915ea2c041cd8b0680eb0eb403a46df97460ad453946d98e721cd45d145cb8e6650dc48943d9822214840d683d88aa7029c0b5406782e2108403344b188421db2240c4210ead01d6017857700e9111e3d187cf052d099e3de8d790b8904de9c082b927020a8c37586e10db217f42fa802901120cdc33288f71a1210a438d8453162a099a09ac6d9088d04a625f8064824f04dc0998e231e1e049c316862b02520cec3584129a5c2049c0998129026a388c053817d02fe15a4316862b0c3a00a4240858d096a112c2f989b30aa6066c9c488b31da20c943b48ae88903049c97081331c46029c0be817f0ad21874207819b05560cec192809509020c242a29616881f437487e8eab22121f548824131955a299c5468a9d1556195c5f9412782fe029c9708127026244bc044847b01aa1864943844b0b96114c044828f014e0cd49768bb9096104c62ae80a7005235542c6844b008e04a47688ab2824f05fc0538e23074204c4093884b081d1b361d0947a834b05f40bf81a48d7b123c63246999e7644ba30dc02f0aee107c30d468f81d61d3a344c0411c3900fe01f803d2995192611481332729190e29982068c4f056c97344f18e821b3218ac4f1162d0a0e14183151ede09fc7c74617a75e22ba2ead2990a350d3e24c834f0c450e961d2874c8b9f0a046bd4037850a00da12fd42325d6097a2e3c28507d9170e32c86e10bca))))) (q (q (q (ReplayFast.packedGroup 6 0xacc15a80290cc20d6a063c7d10629026600382b500521c8c9a74069809e09f2024d281253a0de2003d2e1025e001c04c82b900924db489740498132001c15c80690052031c17e82f10092110c2c586e9095e2c44aac88c2818f0264034837d0dd204dc22f40c58d2e1202034c0c70132001c2ed912f02d604bc15c8fb726fe0a3c23d80d50c324a1c130895d0696114c01d81311522031403481110e0a25e40d081510ece0e643fb87c505160a2406f8e2727721d8c5b384d10b36096c0c4826c82a32aa40148a9d154e30fc3fc87f70f1a215407c82d1154a05545564069952200ec66e88331cc64fa443e8465101a1ed403480df153a500ca768aa7155230fc00487fd12ea2532098c0c7013244bc00382b908f6114c7db895d0b9a4dfc13780d5270204bc19882f906da0dac0bf80492c92258436e412f813244bc003844b1e75031e0038099018e112c34c40c78132031c897412b80860a8c2fb40c7818e0c9c04c80071f6e0ae414f812b06224dfc1ab8499074a0b3c2e6847b0052361c94385fd291609cc2ba412b864a0c9c18c84a7162a378c54840c7800e026415c847b1f6e04c49bf80c704de4e04548833106660c045488d550ee60684095811112f20f44014813d025e08c46da800f02a22c540c181c510d246f46088c3301ba05e2098c099000e0ae423d80c715220bbc6c540c785ba031c0f18d86818f113c62340c582ae24641708e14800f056c22c858d066a0cac18f833707420a9c1d18007018e23d409881d30cca1f340624131962204c2063c0070742056c2c6832b063e026406381d30aba2c446ec81310941001e1d0815b06560c7c04c8df7000e031c0e9855d1bb1031e1d182a70742056c22c832b063e0cdc1be8c8d097e0fdc1aa87cc800f026419b832b066a0a9c6fb83a30742116418f816706fa323425f8665000e1f3403c80c708e5059e04c832b1bee0e842c6831f03a61574588964108aa343446e415b866a0cac18f833701320e841d18d5502b6074c2ae8df71bb22c542f394c302ce010c09d8539225e36d42d6416791ea25f403c80970bee0f8a0adc337066a0cac04c837d191a001c2fa815b026f04dc317415b8052117c2fb912f0136360209ac9c10679026604c80b1000204d4970809905f6162c4a9833305ba116404782b1014e03642ed95b322b61dcc2298251084e194493893f321be15f40b3413580020ac4053837d0dd6017c0ad817d026a268c19e415b800202641be86eb0562012c053805f0e3e02bc054815d03d20cf2060c49f16290266000858b2bd20ac405380c10dd617d4025805f0d160262060c0010b16194caf4929925c20ac405385db133259242ae837d2cde3474199831905f60e94060875b0cee1a4c2468651193a056c1a086b71026465a0fbc46510f9074e0e982b1074217f43a2853703ee1bd42b286bb1c5e09cc31741d3874211542fd858d0e8a0cd4195831f066e0ac40fb85651522376458a8273225d06e65ce8bb325ca2eb20d2cb4916b64b945aa417f874608c20bec6590cb904c68ad84590189049e19b86690e82049c897853d040a4dfa093c53b0bf6074a085c1b90a8a531202ac22f0bf618b419d833100aa18ac35840558c560cec1988325024e0acc0be838300ca176c30e80a700520694098845b15da17cc2fc888704321e0c0cd850d003a386c085805482630e0c053816902fe13ec25e82e511f204c20d2c3830bb6116422a80a702622cfc0cd83d30f06151470d417d86620acc1c18f0e818b031420f9628824f05f46aa84bf097629a4093417d8bf605f20bfc03b1c763c047a08f371e2616246ca417d82fe029c099817d0ad2176c159861d02d2049c25d8331067604c41c1803b0be60aac316862b034a1ac466e87872cca0314b148d950a1111ce28b8064826f00a409b84730b85110e338859e8017160c0b8800b2bf5101e226847687c70e848ac43c1808648c21dac5231b6d0e2e1e283e484131e6c3f983c11c0105967218e6d1dba35cc7434115822a46245b440fb8e5a085405084ff01f504860b28aad0562059455682b518ce30ec27f86e50a0e148462e81230336127c09041658412123c633816502462d6a104c2b30d79059627f873702ca318c48188490ffe47fc1c54165856a2ab42428c5524b6080c104816507170acc61d416589fe475c1e3852125ce3172090c2b502420d02091c12302d2286434a833d0cbe30ec50c8aad0d7e0f1c2428c5d18aa05948ca860f0b3a0514ab384a306362a6c4c94123834613fc61d91ff0ff221ec3f0878d05ba0e2c18c8c1b086a0ed403081232a390e2e9c881490632306a1b9c04f1afa09621b4c48b0912296a186c8a72456354a148c8cf050a2e8212ac5832c2108667fe90dd116e4fca0fbc05f1bf9069e05382b515f62d3408b8bec82b7029c15a8c9d0d6e194410f943c80ef029c15a89aa80bb056c03b8add044201745dd81a725c22ebc20f840517dd069e0ad873700ba2eec03b8add04421d2444b84070aa5056e5e1833702b60a4432f92e102d5056e5d1873f00ba2eec03b8add09ea052c14883bb2a962e141c585290a4a2f145df85310ba9039e299928280ef0cd403b805d17762e8c27e852101ce0cec5e140e7814e2f54329956102d501de19a8133014e04445d183bb23fe1ff43cd8bcf177e16bc15c405d80ee) (ReplayFast.packedGroup 6 0x66a042c3a1020235ac1a581c7010a1fec169411589761be2087c2f9025504362cd84211041034e2be8e170b6d033e021955a818f175c45a40c18ad61904322949a815b482c05380291b9a2284087409f9aa64f0445340098012027a01fc03f1ecd026e72a82df1d210266274893a80ab00e4a3a4051800e17fa00ec6ad0e66087c0c3852708f22dcc06781150365001e00382b3003a10ac02880550a6a14e44b1405580a2007400382ab0c5618b415985fb01a60ccc19380c1000e0acc04d85fb00a2034c199837b015a0ad400e842b00aa25e46aa862b0c5a00a42ed86530b16179404c86a50cba368c8e786ab19f6031c59183e710cd034e003809b0bf6014400e842b00aa18ac31682b301a60bec35840d3962a132c08182f9026a0cf41a784a6815b001c2fd8051003a0aac315862d05660ccc19380ad0183130463c966702061824513820d1c5d02b600382b3013617ec19982b5003a10ac02a89791aaa18ac31685db0ca6179404c865d0d0a1aac06383e709224a4c433409b803a001c30e809b22363b4c8a2857b20b1026e04d800700a20ad430080ad003a18ac31684c90b4e132a04dc00705660ad400e842b00aa25e46aa862b0c5a00a404d80c101a6507c0868b091876219c09183990be617e422f843d0992130c63487f90aea124c1938831028a306c2368cf8821b0144003801d0856015431582b3056a00a409383770219034e00e8d5501a504362f8833c81a701440de81c7003a10ac003862b056a00a42fd812d0276219c73a800f052503060288007018217ec71140c180a2209c0ab409b803a0144365809b104e388c265409b803a014404d8a3f003a026c26586cb000e0acc15a801d085601544bc8d550c5618b42ed86530d62117c261865d0a26034a04dc6cb000e0acc15a801d085601544bc8d5500a20aac315862d0c3a176c17c837b0702030404d86530d62190c32e80d39bda33ea060c7e50c99026e66e803b1fc233bc7f1813110fa2d74406905b20be166481e40518136014409e800700a200742158535000e18ac31680510dfa055404d801d055607849b780c101a6272465f849681a70554003862b013618b402886fd01821c5c36b82ab03c24dbc6fa891d06660b7400e842b00aa0ad4014942f08a637bcb3a810d0602162c2d492e7162a0fc2060c0070556026c0f0936f00a20d6c6fa80c106320ccc16e801d0856015422984c309c6056c58a89e327e62eaa060c01d1aa9014600e8d55000e026c00e842b00aa0e0400e842b000e0acc0aa82b500aa026c4bc81a30c5618b430e85db01a602b4095845300a21ac417f870b2cea33740608867092215c434d935c81a7176c00382b3003a10ac0aa80550be617e409782b512f204dc30e803b01a605f209bc6ab173a2ecc591865318f25992069c007003a026c155808b135903067508e651d5a27dc73b409b800e17ec00e8d5501a6026c003801d0856015415580c126de1f1c7d8853508bd030600382b3003a10ac069809b00aa18742ed816705ba0ccc17e813708b6103c260962d0182066a0b3c2b5049e04ac01d845f0c3a1484295817d0371034e2278007003a10ac22982ab0116034c01d861d02ce05f41dd8529176504de00e803b0856001c30e808d02fa2a5c3a940d3803a456a04dc007003a10ac02a82ab0c3a026c09b808b08a600ec8ad806502ce05f41dd8ad707b2034a0bed6290a12327c51c4167946637ca086c10d27aa0c643114137800e0074315862d0c3a456c032803f026e059c2f2831b0b2605f486f93f31ffd05f62888ff902f333cc82241678136055a0adc0070bf217cc15a80291bb618ac316864b1955055e00e84ca826f001c00e809b08be02b4315862d05ba1ac426540d3822e023204dc44f003a456c00e842b000e14d42908055056a0acc127862b0c5a176c37385f30bf214ac18d812f034a026c3558867168a124200ec3c5003a001c15a82b300aa093c2c6862d0052176c2fd844b08aa034c19985f3136604bc20b8653097e1aac04d81570921034e00382b50bf60acc00e80d30896015422c858d055618b4014861d0bb604dc9408b0b254a056c58a849f2ce214641008e0482b73cf475496170f1104de127819b037211ac09b914520b23d4c769901b0dca15f4017894b1b2a2af46794137939a13fc58492e51605034e00382b50566007402a844b0bf6093c2c6862b0c5a00a47878b0b1c460e0c17d8333063214d4262928101a6138c1ad89810d56026c24888751562148c1d840d3a262204c20140cf88f2544428292e4811b3c043b08f40803b001c31683c500aa1164155862b0c3a112c00e82dd06660c6429a813d05b6575c17a91550dde4a9417d86092cea02341ad84e3019e288418d40cf962a44c4213813702a10236003844b05560f1422c801d0a6a0b6c952813d0dde0234b3a862b0c5a0bd43048493066601542c682b500521c5c2e48cab0aea0f3c16c8b15056a135c9ae401d800e17ec15982b5078a015431689790b1a00a42ed80cf0922007443a85f3025e1aac59186530cae26cc9ae40cf800e112c22c82b5005259d410181fb01a6033c47140ed81a610cc37740c788762c8c06380ec82af2c8c43a41558bf6001a0a8cf551e0a33cc78b4137826209fc742908f20621c0484541319faa39ac80e8701204104be003862b0c5a)) (q (ReplayFast.packedGroup 6 0x1f9c329876880ef0074116805305ba01dc61483670ba2108c97f80ce80ef0074582802118be148c4c58c6507420cfc16e801d045a014c97f8323266e306200ec01d155230dc02980db00ee024415c91ff0fea1f9c2428c5101aa18640768c2922fa0dbc0638559074d03b60108c5f0d6a06341a482610549031e8be836f0ab21be203bc01d155230dc39f802118be01dc00e8053141e44bc07680f5026602249458fb703c211ec06389c481eb283c029801d01b6049c8978c371552319458283c718b203b4b3d800715362e042318db5079a10fc220802b09521e4206dc01d155230dc39f822700a6008462f8a0f18ce1ab429180f501b6591497291d70ffa176c89787f31536119c2318703079a10b421f8441160a142c27a94e1092631644848afc81eb008462f8c670a46007461b8a0f011e263405580b323ae44bc4738b0509ea538462c81610d0e057c6cc84ec81b7008462f8c670a4630dc113805316ae11e4972842d16fd024600e8aa9186e1cfc0108c5f00ef2d5ca6a81871336017200ecc370042029c582809129aa007463391d7070a01da048ca0f0cbd014e29b8c6700a6029c5828091186e14e400e40918562014e55482250a6e319c39885210042317c29c8b57030e014c61b898d133611e404892e50b9616f42bf8485235245cc21b40538042317c29c8b57030e2aa4112853718ce1cc42908a0d142244bc5d78439281a250c41e80530f261e643cd85e30bba20dc3be92972a2210b4249863308f62f5c05d83fb1112050c07a84d301b605bc24d8c59105a20a42778b8909d6054c2ab83d118ca19dc12986070d2e168a06dc147029e2c141908c188043283c06d80d9004244ba06dcaa9056230dc0b680db18cd05b655480a7160a283c32f801c81b70ac461b816d141e475c009865f17ee036c5ab416d814e2c1403b84f50eda316206dc0a7160a088439f839d0ffa1e6c3fc878d0d7614b40858391011e07b462c402181b214ac281843d2632008460494670d76169424f817c803b087c39986cb072e0e743fe879b108a1fe43c68b57003a263405087810a524d940858c6509ea06dc93481ef17ee31640888171185219b41c9849f098e3f7c965877115510076047821f0e660e743fb88550ffa21145ab80a10f02319427a8c5902da007462f839301b657a4897416d843e1ccc1ce87fd108a2d5c3c084f518b20284632808f070e025c55480db2bd231441c9846f18bd036e10f8733073a1ff43f9884516ae05b404780db012e2aa4af480a10f02319427a8c5907262e244178c5e82db087c39986cb072e0e743fe879b16ae263429492690a564a0c61440db843e1ccc1ce87f710aa1ff44228b5701421e0463284f518b21a1c00e8c5f087a4d4424f9262803b21143c087f30f36087c1c38187179e00740b680db03e90946003828904a20aa47ed4251800e0a246109299059e0aa400082c501160bc41af871904a10b3e0038289014e0ad400082fd02623272144c2b500ba036400380270c4a413c7579001083e582213ec0a704e74b8447a426d897e000203ac23700e9096e30b855505a907a63128672837b1e343cd810a830352cca1341139e7a44041568ea8820702c405382b507ca004c5688c9d022620142a340b994ce123c5ab408388ba119c04184cb020613040c0802b07c202e2064c0c9000e4002064cffb1cca107406480270aee12fc03286251cca00c40138ffb037a3f42064c02720060f142ed8e0d0c4a032425d8ffd0df21b3c634815718cd032680180271ff6399403284b11fa100d694080c913b64c82013c027000e442a013cead004e3c3c12d402783d211347ff85831d5a00cc013824b0f5e467c87a91a90f6618dc3d5917b209a013c01a90ff1e1e4ea448d848700ca463c1e09078804f3ab4826804f1ffe160c01980351426009c1e0824d00ca1ecc31b90ff1e1e246a12dcfff1e8230c41f641e9a1be456c0f441cd82e2019201ac035039a3d0422c910b1ffe160c12d8a13004e3c3c75680d92c06413212dc5831d5a036478793a9209907360478007039907a67ff887f03d24fca01ad0df1d5a41340278035082603644f241e9804e284a0e6d10b1e823ffc67f8ead1e1e0fb2013cc3105ba04ac16e8c311ffe019466882e5004e4434322805b296a143a02dc2e5221a0b742ed81cd249a175c3a58d6f00b61d3c7cb41cd9a4602042ed8063074607343bc8279057219740f441cd80c60e8c6918583051e413413684b9039a437c57695bf1d5a096c3b1872e84db018c32280810bb609b486f844d2b2a163c78787bd0ab219d438d83c502ad09b61dc875f100645c422e922106ae197412d8c1d067a08a4576425b9d5a0c0c32d42558ba614f45214219800e0862127cff51e660a1486742319dea0a147e442198a6e1272106c4071d650816003966883f7118c256846083d3174c6b741d3816e59d20e2c2fd02550676014819d253a11c20dec42102e236520dcc58f0abd06ce378858f2cd2157a0d2c501277106862908491100233ea0c4c38d088d05f693785c482cf001c8e58876817b02ec05e8bd082b70da40d0401f803e057c1fa41578c3a59a4a368a0f0c1505562c38254828b40447f388111fad04ee5c98be8826f09bc194413585f60002098c065114e05c439a412f8e7a1b645d2412d8fb211f43f64123878a) (q (ReplayFast.packedGroup 6 0x63c1bd809111ce2c1a048c04d000e063c63482b5155627fc02980890ffa21140b4935d01ce31841da807795362c542ce80170525018601d802d00a60e5c003963d13fe0e0c2e9860d043100ee01d802d009a014c1cb80070c3a009c03b8091025636e403285ed00620184050c57d0aee4002048c2b5009a014c04487f70f8a1fd43e48077004e00ec047802d04c2022c6d593c10b720a2c143857701222a049788aa303a6014c15a804d01121fd43e48a81044e1fdc3e28287151a090455588cb046a009c14585770ffa1e6c3fc87e10fb6187414a82970b3621e4384885710be1ea43c28655287a13fc5298325012a2a54553814d0582380408e82ea8123098415a804d00a60e5c04487f50f921ff43bf8027011e187411180a1017603840488294814336acaa9808f014202dc0c580bc8143014c0268bd90e722f1c00380270c3a3f7ca7485d31ade2f6c32b905081132a4c1cc8223155501de01d808f005a01340298397056a29d45d88b7b04461ce49ef80bb0fea3f7c3e48007004e18740958065006201dc80080c91fa207a47fc40778afa523c38a87ad05321d542ca85b0807700b430e8027007615f4050803900ee508c68980888143009c2be8053072e013430e8e3b1e260246019806081131874525403b804e1874064803b1ff2327c7e84077800e009c0298397009a1874757904f00c3365450581691c3d00d604588a2805b00b401a95d5000e0aac01a802d01220b74026861d06d60be417d91550ac2275c266812d05061034027823719e636541e4887911b6282c701821d04ca098c05d88571856271c34740358112014c0488035004e023c0168733073e1fdc3e282ab05ba1874021806500c209840ac828b050e0aec17893f3007a156c03b8cf30d9e115c8254061800e18746dc85ed006233cc80080c903d21c7201ac02d01220aac044836b03ae07449e080a1006a0914019803d00c2393a050c089012200b41b581d7011e014c399839f0fee1f1414682870bc6018602680530e660e7c3fe88450ff221ec3c6800705560ad430e8319066202840308263153230ac44184ff23960ed498c8c2680c32f645e584ff299a10d41e4806081432b841318af0806b0b749f9802d03ae001c155836b278207440e0804d00a602243998091073e1fe443d963d0c3a0c6419882fb102e1eb43aa803519e60adc0508d350a3902862918545182e01846304035805a075c15a8053044e001c155836b27820e5c044873301220e7c3fc87e10fea58f429f8045089a06749bb803520c2419c3679064806b001c30e840d0b62152c2cb8595185a4e94607402d80a60e5c044873301220e7c3fb87c5000e0aac36582dd056a18740678261006a023c91885ef27821d3c143802d067e34649f9824d0f561f4c03b896f05da1c346798f79207605dc82b40778c3a05e4013403581121b2c00382ab019e00d4045826106620134029873301220e7c3fb87c50ffa211416e861d01420a1c0688076806b022c29080350335034616e8007009a0244029839701121ccc1cf87fd108a0cc415580cf0116028446882f922aa1fdc3e28261050e09343d982ed0d9625bc1bf828b0f3618740a88053072e013400382b5162a01e40fd877b036e002c71f856d105611aa050c007056a06bc231852101a2025c05040d194a613fc7e740cf800e0ad40298331044e01341cb80890e6602441cf87fd0f362114b1e86cb0c3a034461089d7099a04b44b782f9019e10348aa8dd481a3001c15a80530662089c026839701121ccc048839f0ffa1e6c422963d0d960b7430e808f019e009c6dc85ed0af61c7469e80c8819f1d5c4d8846b0336060c0da80a180f23f3a048c05301121ccc02682b514ea2ec4b2287fd108a0cc456b808d01420eea046c053056a29d4399804d000e59143fe88452c7a29d447a8427076a4b6c5d6408980a6001c15a8089011a2ab45d98b5b012e21d4274963d0c1e04fc631408d8e86001cb1e95508113079c026833100b731a40908b0880a70acc5ce82b300a60ad44a5804d1692016c61c833115ea001c15a963d0922183c09f89be80ef1cd4019808c80a7014c15982b500b6001c03b82ab2c7a068404495d5173a0dac16285390de5022602982b3187601dc15a8a9d044a2e741558bcd0176001cb1e92db186a1ab40d0860f0346016c16e804d187201f40598319182204f429c808906d6265c60f84ab056e0634163826301d6052408d8fe4811314e46f386c5248901de15a82b30921016e026805305662fa461d8c39056a2a740038225173a1244b1e89ff0c1e068409f9539186a568435680170b3a487c149888f15361e6c6878b4880a70acc15a874302cd013600381568043022c476401d8042014c00e804d16ae535403b8baf000e0ac40448aa917ee10e426a9107025601947058ffd1bce3aac08b81190486016c6ca904a811301dc0268b57003a014c003832f065a0c5c3e58c65160a306407d8c6680ef0e8400e404d803a08b40298a0f175e197c0268c67024e0dd4028800707561ae403b8b0529c2001c18640778d7204cc46b80890e52555413d80d101660e52026ca0f0cbe0074029804d0266108c614807706622fda03bc01d06720c844c4404d960a08840108c5f0a461ab400e822d00a62aa403b8bf7027a0cbc1b8804d29c230a41da883f24be) (ReplayFast.packedGroup 6 0x2942010c00114d9007e0008a58803b000401440138a5e0772000c0130002001c4d340138026000411580b125ae14e432f9299003e28b441d823f2912256c25f82488003000400e80a7005e0bec15883790042009470788c506790096000801d005e0ac44b7804b05f60de437682a9040e029cad98653011e19dc352833d0d22009444886c9287a026451b4025803a00bc15880a700020bec352833d12de012c010820126fa038c1bc80af032e15cc6c0801d005e0ac4053800105f61a9419e869112de012c010820126fa1c7c33b82a9010e1b6cad98653011e001c15a85d9089a10fc01283ef0092017c8ff943d0ff21ff458f850d037a2db202fc02f0562029c00082fb0d4a0cf434882b50d0603c462181a72509012600e871f000e00bc1548021010e0004158896f0db617642268025087e029c17d86a5067a1a4415a80490906017c34180f1187a366c5a5405f805e0ac4053800105f61a9419e86910cee56cc329943d18da2d841c88b0e80931c7c003802f055200840438001056225bc36d85d9087e029c17d86a5067a1a4428687a5012100861548001005e0074158896f0dc6012c17d80a9015e23b428783b3047a0c2401081610ac615ac3a58692803b0074000811f005f007c78783c50025007e215801e804b07242158012803f3554009401da532001c053800105520ac40258385003a48b4128833d1e1e129c0098429003e23a4610401f800e0ad402e827d19ed0076158800100960aa494c8007026a007a009c2b500260072010c08106520c4c2874017804e1894afa40138562001c05382b500263274328821f0e7a49f43fe8845090600841a0801716a200940f98c4d1206141c62781df0d6d009615a80210682005c5a882b10ca2029c01282330d6e475c4f985210ef6127c2ea8d4128ce4a64158800706f211340814025856a00841c2834080430ad41588651014e20e432f8b512a4208cc0f9815f004257a40b188aa80432e241c9849309be313a00bc007016214f45c0826d1459004e0098017026a094200bc0132532267c00b82b1000e029c06c80210082000415480270c4a02847a1904f200250cc01787bf0302438483d8303097e12cc2c782c501160cf406082668043267c15883832532001c00082a90096007e376802108c5005e158856f004a08fc02f82c9026a0eca009c2b1014e023c009805f060a23ec8ff92d70ff21ff4492878d0f36042c09a8990802702c439d82b100262d245ce80170a4a007c61a4017802e0ac40538af5169256cc0478549108620fc4208175106220dc3ca813b24d2307c02496732b7a023414d842d186a4a5c37240498562029c57a808f07a202dc0248c32816f13849648c39063a3042024c2b116921dec7008c34802f0ac405480af014e2734067843a802747fc3fe88450e760ac40038017077602dc8eb89032a4214845d68bb3002610f442886bb00920b9a05bc0a9015e029c47a8a7d03fe057c05e4017815202bc04780cb002e023421e88510e32007c8eb80d124b2060c28f80e507a9007e42886110562001c2908545250626141864017800e0ad405b80d123ae14844aa80172ce6567c95a88f6802f034405480af07a2475c29080a7158e47fc3fc88310f1a005c5a9814b01f2141c26e811116b2124c20a401781960ac400380a72cf60fa4015801f002e1c3c38b869106c1034605480af014e01e40678ac8816f02a405791ff0ffa1e6c3fc878d011e029c2748b0302162fd405b91d709fe13d46308c57019f1a1c00b80bdaa860fa445540b7856a1dd44aa4091814e0ad45738aea811b032caf3408985e2358a03bc113004d01060208e6480c700b400e404180c638ec01c8041000e1cd40448eaf004e15f402d918d0556022c7524063808201dc003808900c6009c75786250afa348c3a7803b089a0f0422b966903463a940328eab0b7a0b54758858f09663a9ca9782dd05be358c747408980c6009c0208077000e3abc312805d0e6a02043a7844d0782115c48e842f0f2d018e0138041000e3abc31282b500ba009c0038eaf0c4a1cd407180e51cee00040e2806300ca3a3c01e82df1e1e33ca03bc0891d42009c1078e768083009c73f80771d42456c02080071d5e36e431285bf0b0101de03b8089800e3aba03bce7f13e216fc03b80270afa18942f4886b0f6a1e740944077804e15f473f85bf0c4a27c42f488650eaa3ac403b8f0f1acd01de34b8ea880c31a5c06940098066037c004858480b715f4a4781d51c75014e31287af0f5a467c3aa966a809b233c1488346807714dc1ed402d855600b40268053072e001c15a861d007602243fc87fd0fea1fdc3ed887b0efe1f2442a80612c7a27fc04880cf02d2087c1c080b700b6034404680bd00ee037406d80e081bb07c406e878e80ef05a4003807681c309a434f8abd0e1219ec33c85e30bba0a5c2d8897b12ed02f60b4805b0cae087c1cb80bd1102036c14b92f10e1208cc1a940db8cae0984a3d82bb05d20bac140827f06ba05c407040b7816e0182067c091000e58f415a804d00a602243fa87c9019e2a0453a80d1155a1d0c27891cb11062f9c55140d1951a195c1cd949509b62a92067c091000e58f40268053019e0e042428aff0c1e4b6c2e98b032bba016a067c61d141e239a05bc0070c3a283c12a4091809a014c1cb861d141e)))) (q (q (ReplayFast.packedGroup 6 0x342268457008a055cb3a813f0082044c015837b001e36ac1a585630272128cb23402b80061874031841f0836001c16e82fb1da63b647358ed704b6395a007c37b0d42048419e400d8006187403184110836107c75b4001800618740318405083e106c760800d00061874031841f0076010420881b7000e0aac087800f00560e0c1bf89b105ba0bb403f8001016a3a0448c85cf179100ae05580b30382072c02b84010425003e0458dab02c6158c1f98247018d0036088815f00061874031841f0836001c15584cd011610c42314003800e187402c8003089a0aac159800d202a44f47658027007236bc843400d80b2000c15981b7089a00340228197055600ec01690231cde003c021812b038a048c19982d72039003e8118f6d0062009c7eb804f046e001c81383ad036e011401d80f100723f9c4d8807b0156072c02a800f005603a4008881f231e560423485050216041c80c4055a82e0512016c05900060acc0db81b5000e0aac022803b001a187401685bd00aa3b6c1eb82b7004e063c6d593c12aa607740b58fc5067e079c865915101de077a02ac027005a16f402c8003056606dc00382ab00761874087803900e251a4366833f010206cc02a40818502082c03d825c80e30b7417d941d050201567c682d5212d00e60da804502ee0204aa981dd02d608140a7833d078a064a016c059078a074a001c00d000e4b140168055039e00e40068059000e1874001913b227a17aca118a4b227e1ecc2dc85bf097e1ddc84382ab1f7209e40d680a280070154016800d000e1874155808b03de037c06780dd01e6160ca118a4b0d821fac00187ab0aa216ec038806f212240cc0d591710312581c0a4934c81e700e484a90650f7e4c54027854d02aa0b7407982391192433c074833f1901073e00381cf050a369c89e405580aa3d3c15581db0116073a02ac00d000e4b12016cf091cde003400390270556118c0458fd71fce013c02a8620801b0034737802d00ab107480e402d800e016422b8449255a00b2006c1d100b2112422b800d1c8a075c02a8eca801b009c0e8858300b20acc00381b50556112422b803303ca073c14281dd1e9e3c6412783ad0b7a013c00681e91ebe35943d5825704761b4c77a41e989720162006c00d00da09d419f81df0d5d07960e8858300b20aac22484570c3a07a41eb805501be1fac2dc86c103ca421a0e8c0071dc218740e8800700b2112422b92ac80b3001c02c81ed1dc2104c0fa41f3801e00aa0f6c02703e60164a2481ed021e07cc02c83fd0c3a480c6d985b91b923f9a0f9c1f3123207d6215802c83e701640f68281004e043c0fa8f8d05561c1c0f941f580b21c1c013828100b2001c68c803b055607cc15989710706068c2b8908a83e707b427b8081021e016401d8dab2b2609d41a581e727d2517202cc1ed0076001c892900900b20a0401390830556348c0c784f727823aec6d58fb3067e0d2c85780ef03be449c17d81e680b307b48048007224a34640f9886b0f6a01643ce82dd02563eca0f9c007224a346430e94312352420c6d3911683e3246414282f683db001c0f6846083df001c30e8ee11ae63a220f6c42b0556022c0e781e903da18740319449123107b6003861d224a420c6b9900883d30aac0ed41e78cba35ba0efcc0105c251520eec2ed2a5616cc9de41db800e18747ae8e451e120f5c2df85bd0c8e3c9a0ebce6f050a39120e9c0071dc218740e8c063083a45220e7c00713ad01562c1805482fb09c40be41c98cd21d0440440938cd2024a097c61d025d071609982a2837b001cb1f41bb800e1e8205cc0070171062e0b4818a836f001cb1e41b5800e27fa0d8c6a506b106161c48184835f0b9430b415d840605720d0d1d709161b7a0c9c53902430cc41ed8133056608a40d0837b0326076c09091d0834f1c847b641a1804e010430e841f00c502be24780ae833b123c29280a682371d9c05840c981923fe206bc209111d031e393811a807f1a2406b803e800300041b140b98002031a041c0010171007600e80828337000453c415b8002056a0cbc0010339063e00083c0831b000428a40578002015a0c5c0011b3d05fe000817e824f00040934181803a06ea0bec01d0b2105e600e81b082ef00043a7417580020bca066c001019905b600e830682d700044cb4167800215620b1c0011c490586000816a82bf0004248415d803a153a0acc0010f2d02d600080b482af0004aca4153800218120a8c0010cfd053e00e815c829b00047db414b800225e209cc01d0271051e0008a9082870074768413f803a24ca09ec00117f104ee00e8dda826b00045764129803a073a090c01d1b81047e00e8d8082370004238411980020b2a089c0011995044600082ae8217000432741038002187a07dc01d121103e6000937e81eb007447f40f180025342076c001156503ae00e83d481cf000489740e5803a1112071c001057103860008a5a81bb000445c402b803a00aa06dc001149103660008a4e81a7000454240d18002298a067c00114dd032e0008a8a8183000454140bd8002295205bc00114bd02c60008a9c815f000455640a9800229d2053c001154d02860008aa281330004540409180022a22046c00114ad021e0008a5c80bf0004523404b800229aa024c00114cd00be0008ac08053000454340258002) (q (ReplayFast.packedGroup 6 0x7ca046c081012a0152043c02f0666021c0464097810201c401793bd024e5282046c08100aa023404ac0f301cd021e0438071000e18a41e1408d805e020403880e1053e06c4078808d277a211a046c02f010201c4070829f036203c409394a1108d021e04080e100e20154071841f08f6351430c80ed28e20d440468b5f06d6021a046c08100e200bc02a800701e206c4766810f13b1021e0388081005e0ccc1c14081874201c6787805480d7428c1428f2a80bf001c0eb8ee080af001c0648f37050a4382017c0550912122c0174055800e048c02b8127027e0cdc070828f00aa39c47ec9027009e0164a2985671a321eec25f8637121a407a02ac12300ae049c19b833301c20a3c02a837b01e204fc003824300d6017c08780710ca60b8404084cd277a102a040c00700fe4ef41278059208101c6070800700e201fc14f81b122a60164834407f800e275c02c812c80e3001c77284cd0d4e1a9409b406b82460ccc078824300ae0cdc09380e1051e0154193813f000e0b7c172806b00fe016477280711d3901fe0039069208201c635386a51572184c24c406b86f6038400390cf22a64ef455c8c1d13ae19740e582a11809017e0038e5b1f9201647c0405780ae048c19b8333064e0384078828f00aa0e0c1bc86ed0e82017c03593e929423514071406b800e043c25d817d13ad017e09180e1051e01540318625000e0e0c376840d0e8203c402f80591ce2102c77294a105ca13340958e5a80bf03c40038fd920d20b941708f8102b2410202cc0e1051e166c68d40578246001c19b833301c20a3c02a81c9070501560038093004e010409f9001209e170437d9452809710f40714031865604aa012c00708b900861d08021008614e42114021854e0cac18f8095066a04d4aad80f1066e00940188021003f006c247801e8043062c40280550042012c06688b080ab2014003805500ae195c4c58065020e178480082df221e30748514057891e016202ac48f00ad00c61dd8805024100960038712803f007c038805d004a01fc09c80070a7200c40a7845c804b03bc29281870036025c00381390062009402a873126ca476c3c98837252e5444216849308f6139c059808109a60fea012c01b012e13a403585250a6e17fc7cb8e01016a10b42a0401f803e038400d8485250e028a00fc007003e009409a80ef0a060f9421e83cd079e050a012c0ab045a03ac077401f8a56001c2318467087a042a00ec32b01e1006e0438025003a007c00d805f011a02dc003847916e610b404792ad027102360038087004a023400d805f003a007c0c39259011e00c4986408d803a007c00d852500bd021e06d81390036017c00e801f0a4a086c0038087016e0f1429b8d2b1f2e17fc047842d01b24d8c9619268810f006c02f801d003e031c06b82d0803b001c077838b0271006e09c801b000e031c241838b0179006e0438139000e03bc018853900361174335866302524aca00dc0ef000e00c400d8539003a1092043c139000e021c00f838b01dd021e04380e5011a19f408c815b01e2040c05b8657018e1ab4291814d111e211427981eb06c9039629c814b045a040c05b800701ca007c29180db028a0e84883414d820602dc29186ad02b603c490f808681cb14e40ca849f05c603920a5c15b01e2021c08180b70cae00941cd9495011a007c0ca852f25ce07e496780e48207021c09c80c70e76001c29d8103004a052c9ef87f910f60574046811917ba194c01881bd08ce053436a415d810e040c0a5802527be1fd43f3815b0a7602e406c9273003e475415d87a28207056c29d80b9000e0dd40dd81bd0d72059c18f82a7020609dc49e80da82b7031c1ef80b702b61aac356801f25b6120c05e415b8656009406d83df016e0384063814b09060edc05e8523250e007a07ac08f114d03ae96d87190a660654950843d259e06640ae80eb08fd006eb2c91c9003603d2078d2e101e105668b095150c99055ea29804f100d054e29e80b92441053e0a680070f850536226842a828f18d40d74145816e1784063413f815e1784031413d851e0382057c0af00c5046e02e848f019d0006000811a8107000404141398002056a091c00103190176000805c824300040ba411380020582085c00102b1041e000875081f300040a940f380020532078c001028d03be000813c81db000407c40e7800203b2071c00101cd038600080e281bb00043a640c78002038205ac00115e502ce0008ae281470004586408180022c4a03fc001159901f60008be0805f00040174029800200a203dc001166d01c60008b1880d7000457d405980022dba02bc00116d901560008b20807700045f1403980022f7a01ac04f0f1500c600083c502b500b6334806a80570c4431e400f8e6a1084453400185660002001cf1105be3ba2000c001078a000a006c3830081000e2158001800e0aac001861d00c6104420f800d000238f448c8bc9113a292c75a85bf0116199a000c00d0002000c30e8063083e106c01d80070556003c015802d1c8239ac76b889d1d9100b6003861d0892022c21e8b3302c900ae00680030c3a018c20f841b000e0f0a007c001036e4b6c00680030c3a018c20f841b0076001c00784cd0916066c0d0400f801a001c1558034801b0004307820500061874031841f007606dc155807d041a) (ReplayFast.packedGroup 6 0x1c01580151ac61a9c35283272b7e03a4011800d099e3082006c001097212fc0f0800d015a00b200ac02b003a000400784bf017212e40f08007096619a497e803b061e0c94751817f00e6005407081810152308201dc00f0cd200ac000801d017212e425f95bf067a03a40b48f0f0076021c070403b83c21d94016d15528ca1ecc3c2810d00ca047482581ad1e2500ae0078001003a12e400384bf0209007605c800f000206e41938ab90cba184c070400f805a000405c804d008e040400783250282068c00e8027000e07f401d8041291e04343d98f1d0eee518200ec001017200b402684b50202011c25d800f064a05046f88327060600740038041004e037402e805b01c2308414f802a80bb1eac8b894272092411c319805c801f000402684bb000e05548b2800f03fa01dc771914b1ebe419c027858480ef001c0fe803b00820434828403b800e3d64066914c801f001c0aa8041004e01dc45386c7001e00ea03bc0410066009c3188007012e01dc02ec7ad0eaa1ec442980c50b6a413c367904a809b001c0788065017e223402080271bae0b9478582850e2a4142022c0bf0082009c1568dd6805b001c05c800101c200b402381010976021423a875d0e2254548f686f706f604cc0e387e9067900b6070828f000e055405c80f1012a0fe402e8303008a1edc02682e5005a452c0c89066809b3bd47bf823106e60752022c0b901c20a3c04a805d061e0c0c0038045011a02c4026408d87f2455400380f1012e1eac8b880bc808b02e4070828f012a017418783f9000e0554078808d008a02c608494a1053a070c262408d85ca455400380970f5645c404686970185023672b94531ef501761fc9155000e055407881e3019e011402e80970f561ecc40c8637011a032c1728ef51f9209ac7c6408da2aa001c1fc8155008a025c3d5917101e202c4312808d28a641a2064d05f28a63b62058c7ad0eaa1eac8b88819000e03c417280c9016209ac77e94531dd1033e1a58342819b417c30d8ed8819704948a587b70f72419a061c3f922aa025c3d6875505ca030c6b380c985ca0234063cf81018a3f02058cf731f12043405840c38f6e030677a85c71f9102f605e825f1dfa509c78e40bd811a509c83440b980020cac05bc0e100920f1408940b19d1a393c3548e82815b073402040a9853a1fea000c0b1054e02a400080ac816b414c07e911c815b02b46aa887f0ed502a605880a9000310ac00040a9815a02c4153833106320ccc8ad82bb0856017409780a9171a2e745d88ad707d635b4a8e40b3a242449c75f810d20ad02c60598d550162001c056802701c20c7c0959161018602d402b81fd0d8e1a5c2cd884c816b010443f90e3208a1a5c1c740b39aaa02cc07083a30162078c0788007015a010403284c708124f1c01081d9018602d40b880570d021b1a05ac3bb022e007a059c31f01c102c619580e0815b10ac1d0809481573d2471e87151e2902461fc8090814f0b8485140a585ca203a04ec0190d2e42ba04cd0af1e5a1acc81d4091811e5122025c04b00c901f61a6806480f7189402e404b85be40e2014c337066a00a2022c4cd009a3d5c4eb869700fd00ee34b805880731b6c05286e30cd2163c25980390c7204dc138826f053a0a7c31f813b0e0a1f041e580ac80730b349054029885610a43ac83dd0215009629b80e30002001c0478713058a068c014802501f2456c0258de6805300040478713058a068c014844d013900a62c78463026a01143328142803f0cd400f401381c20cdc009401d800e12fc08a40138052123c03e80e10052004c00e848f0075007601c801d01e100e639b8029007213fc048807b0236001cae285210bfe0e8404f409189fe001c1ba853b0bfe06ec4ed8d53023500e619a8029091e02ca014c0cf0122004c06580ab01c200e4003809901a200a4420879510861e3407883a1066a006c07a94c481330dd429d8051013e033a014c0290616122406980a702f20262055c0130196038400ec00726e5004e0098091019e038401c80290bc2001c00e403989fe0cd400d401d87424402009c0b101c202ac11780ab091e02cc00e898b0742148c0098038815702ac03dc48f00f502ae07080ab003902c6247807c8157123c03e94f9066a02ca053c483091e0302051c13b09d902860478110812f055412540958226023e00080e0811b3b9472d82e51ce1021e14780808107085c10a801a80bf171c82a4049878a0006000804900be001c1e1841f13b1015602a8ff280bf01240008083083a017a041c41b000101260008d55089a11ec071402d800e334c8144001854e018c2478063000202c48ff84830142351413087f710aa1f141459287005a029c16880ae800304fc0008049005b14dc01680b901da038a016c007011e14dc2338463005a012e031804b033a020a016c063005a1a5424791d701c613fc0a88d4501aa006c1e686a3094901260718001027e351423d928702a6021c05384e90091021e24780628103001c39a915502ae1b1c7e8402f826e09c407d402d805a0cec0174071800e447c6ae900480ab001c86382851e6100b6016808101c201c40178333011a0a7c0d8402d810e0204038802f00aa001c19980f1011a025c76682490c5200b40f8893e805b038414e8007008e12ec07f802d07060dec0e385df04de))) (q (ReplayFast.packedGroup 6 0x3efc8a589d929f5004600280111d6e004e3cf8e408023000c16e8005007e57ec3d9880b0f5645c419583ff005d003e01f81a9077e0ab4777400b884200cc00182dd001601840924005800a01040028027001e000c16e952d0f5a1d54002800700260bf40084013800e001400182dd2a5a1ecc31b800f00ca413c01a9100801f000c195802b05ba54b43d68755001d0046827910f018a4402002c0030656001c00082f905f6001422b80e1051e00440098e591d363b8477181471db5004e0098ee51cb6006476b401380060b740098e7d024a3b6401e8625083633ca009c013002a006620d83ae802b000474b81471da5004e00182dd000239447268e570c6a166c312869711a9004600182dd000200cc40b87b30f621e1431b88530022006400a80128033419c8a58125009e107448d40158066000c16e8015003210740054019800243140a39144802b00047cc82111f89004600182dd0066205c3d986370f5645c40aa9453002a417400880671f0100563d591710066000c16e8015024a0324210800a802b1eac8b894530032019c00a905880333df400ac6cf00a50016003800305f60be416e9155102e1ec44298005002a00047728ee11cb63a746a78ed6802b001400182fb05ba001c17c9155102e005472c8e451daa3b8c01b86a91db612b47674015800a000c17d82dd000e0be48aa88170f62214c00a828500f500560008e491c6638e46a78e4080131eac8b8800c800b000c17d82dd000e0be48aa88170f661e1400080050012004e8a490cf112a3f22004c00500060bec16e800705f2455440b87ad0eaa1ecc31b87ab22e20cac0048011a0d2049401a914c8013031c033800d20b9001600182fb05ba001c17c9155102e1eac8b8832b000a03840478285051e0fe4004823100162762004d4531e2e3c741d78ee8800b000c17d82dd000e0be48aa88170f5a1d543d9877702aa003c00480051eaa067c77a4009800243140048f32800b000c17d82dd000e0be48aa88170f661ddc0aa8331055a463406f87eb23625184002801b00de020c008913f08921bfa008c7b110a61eac3e98635195237840a4863b0309003e00182dd0c4a4fc42a8941c801b04f4a294003801a000c15383a10082003c01380071a3200cc0098001046a456c00a812b0032015c36388a718420ea40278261003a15ec1de94032772180c0b9816f017620340c4818301ee34140368010803b000403540199a3203c400c887f20890066019824b0f5645c440c80011afe509c84d82bf057a0b0479b90e100ea485c86b808b20dd005600380f1000201f400c804f1afe005401093c100390056078800100fa001c09883bc801f03c400084bf18a60cd419b800701e2000400c800f00424f0400a801d80ca0b7c49e4015800209cc59d400f801e001c00a8131003d0056027857d01e200040df80ad1675003e078800108422cea001c0030062003c02080f1000200540958cd0802b001c68c915b025600cc078800100fa006401d8b3a801f00c4003800301e2043c007801d004600a4107802c801f00c40878003001a03c4000800f1c6e00e443f93b9100620348b8876f002a03c4000810f2a0e03841478007009e168412c891b02d20c0c7e4833d034e348c0d8403981e200040488e36801f00c4070828f0006043c0788039008a003c43f404581e2000c018810f01c20a3c01c80011752003c38a4039807e00041fc8419011e01a45d4403180063554018800f10fe3aec0038d5510fe02ac12f8ebc8063000c01c800f000e355401883450156171c89240398006003c01c403b81c20a3c2328059034a055a01cc003000e336468c824b0f66202c1ff80070006355438a805f015500c60038d190062276443f911c80633364003803100e20ffc40684650f6a4174a118f16806321fc38a9052805f04f405a402d8002026a015c04901c1000e001844d01c211ec1e280a08007003400184bf000e03c40008b3b18a6010421080190e2a0384147813101010066000804a8007003425f8019000e03c40008003003a008c014802b284638cc16f8e38805715f439240298002540a011c00129fe3932001c019001a163c07880010052008c00180e1048600ac34a86690d4e01fc017837a80571e8c3ac4003800e03c4001800101820b7c79985c7219d000e00380f10002043400182ad19e9008e00380f10002008c40a82df00a900a604a800d000e0c9490584b925160e0c070803906f1008e07880012a0e1c54a84401d800205ea00cc3f9012900567bf82df207d003600380f1000200341d080410f06009c26c812b1bc60f8c78580190d66005434b84b51afe438a00cc00103fa0a1405340159e1600cc01381550002025c35985ab0f561a5c27c882500324edc87d400d816e0034095800702aa03c400080a5007e398c9f48125106625a417081f71ee9003605b800d001f10ac047400d800e02dc66c80970f66202c0068d5510fe03c400080b305c2027404c400d800e055407880011fc656bc43e8419145e3852000c01d001a003c0188001017203c419a8015111a02b40148138803b0e84007c0b70001003600780b90002003400ac0070b1e0cdc18f8089278e12e42ff400f801e003405c80f10002001c18f8335008a011c080933b028212ec2e8400f8742003600e8027001e00042c7801d0172) (q (ReplayFast.packedGroup 4 0xc16e945d000e00140008ebd0066000c19582dd1a32449482a800904990006002800305ba000417c80070856355400b80628003000c16e945d001a000c00082fb008100060008005001a3a44005800305ba00fcafd87b110a61eac2c182351d7e18d44498eb908a23ad41d685bd0f523aec2cd8e78801b00343838002801b003400182dd000a160c000800f02e200442a190ae8023000c006800f05ba001401f95fb0f6618dc3c58067009e000c002905705f64112007c00305ba001401f95fb0f5645c4195802e801b00140018fb305ba00fcafd87ab22e20cac0068f788017002c02080110006002c16e8005007e57ec3d9880b0b06003c9d38064801f00440058005001e009c0b8800305ba10841619044801f000c16e8005007e57ec3d9880b001d004600880130022000c00582dd000a00fcafd87b310160ffc01340118022002c0204011800a0044156911c8023001400182dd007e57ec3d5917106563d240068f14801f003c7d9400b8022000c17d800505ba002c9f9879f127d002e00182dd007e57ec3d888530002002c75d8e5509ca3a42005c00305ba00fcafd87ad0eaa000400a8019050a002c0cf90ae8017000c16e803f2bf61ec4429800a80333d247a680c51e2900567d98125018a3de2008c00305f600140038011223a) (ReplayFast.packedGroup 2 0x70002000c1d08f0e80034b8400183a1000a00041538335022614ec04991fd00a21be435c89db013e308458a80430cde047c6fa816d01450016000853700060e840008093000a4b8402886f9054e044c04f802500f10006000800325c20e8480080af00c617840894005866a000e97080948003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37309 : (runProg 6 (evenMask 217) (s37309,get4 s37309 0) p37309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h48 h68 h84 h86 h88 h92 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7246 u30 30) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4566,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5563,Z1822,Z1822⟩,⟨Z2806,Z6628,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3864,Z7449,(R u65 Z226 65)⟩,⟨Z1083,Z4803,Z1083,Z1083⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5942 u116 116),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3037 63),(R Z6783 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,(R (R Z7725 u30 30) u108 108),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),Z5015,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2262,(R Z6126 u30 30),Z2262,Z2262⟩,⟨(R u63 Z3234 63),(R (R Z6906 u30 30) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4346,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1551 u86 86),(R Z5328 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2547 49),(R Z6308 u30 30),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R Z7066 u83 83),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R (R Z7286 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4630,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1838,Z5660,Z1838,Z1838⟩,⟨(R u40 Z2862 40),(R Z6690 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3911 u86 86),(R (R Z7585 u30 30) u116 116),(R Z271 u38 38)⟩,⟨(R u88 Z1165 88),Z4857,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2112 106),(R Z5992 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3096 u28 28),(R (R Z6829 u30 30) u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z483 u42 42),Z4148,(R Z7762 u108 108),(R Z483 u42 42)⟩,⟨(R u92 Z1426 92),Z5055,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2348,(R (R Z6170 u82 82) u83 83),Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z6936,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5368 u86 86),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2610 49),Z6420,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7120 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7330 u83 83),(R u1 Z45 1)⟩,⟨Z881,Z4726,Z881,Z881⟩,⟨(R u102 Z1901 102),Z5730,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2943 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4000,Z7622,(R u15 Z317 15)⟩,⟨Z1239,Z4901,Z1239,Z1239⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6034 u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z506,Z4188,(R Z7835 u108 108),Z506⟩,⟨Z1464,Z5117,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6989 u30 30) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨(R Z1736 u42 42),(R Z5411 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2712 49),(R (R Z6516 u30 30) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,(R Z7165 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R (R Z7392 u83 83) u116 116),(R Z162 u20 20)⟩,⟨Z1023,(R Z4752 u86 86),Z1023,Z1023⟩,⟨(R (R u102 Z1973 102) u104 104),Z5781,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2992,(R (R Z6749 u68 68) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z374 u24 24),Z4048,(R Z7695 u30 30),(R Z374 u24 24)⟩,⟨Z1297,Z4956,Z1297,Z1297⟩,⟨(R Z2214 u47 47),Z6086,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3214,(R (R Z6881 u68 68) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),(R Z4294 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z5170,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6262 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7036,Z3327,Z3327⟩⟩,⟨⟨Z722,Z4522,Z722,Z722⟩,⟨Z1798,Z5506,Z1798,Z1798⟩,⟨Z2768,(R Z6560 u116 116),Z2768,Z2768⟩,⟨Z3575,(R Z7192 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R Z7254 u82 82) u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4571,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1826,Z5579,Z1826,Z1826⟩,⟨(R u63 Z2826 63),(R Z6662 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R Z7479 u108 108),(R u65 Z238 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4811,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5960 u68 68),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3056 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4110,(R Z7729 u30 30),(R u65 Z449 65)⟩,⟨(R Z1363 u28 28),Z5020,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2312,Z6136,Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4364,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6332 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3430,(R Z7077 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R (R Z7291 u82 82) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4646,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5669,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R Z2881 u24 24),(R Z6702 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z3943,Z7591,(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4865,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2125,(R (R Z6010 u68 68) u108 108),Z2125,Z2125⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z6834 u30 30) u68 68) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z489 106),Z4152,Z7768,(R u106 Z489 106)⟩,⟨(R u92 Z1430 92),(R Z5080 u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u48 Z2364 48),(R Z6182 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3263 127),Z6945,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z684,Z4424,Z684,Z684⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5374 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6436,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3467,(R (R Z7125 u30 30) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3764,(R (R (R Z7348 u30 30) u83 83) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z886 u20 20),(R Z4735 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1955 102),Z5750,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),(R Z6730 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4010,(R Z7626 u108 108),(R u79 Z334 79)⟩,⟨Z1259,Z4915,Z1259,Z1259⟩,⟨(R u106 Z2187 106),Z6042,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3175,(R (R Z6858 u68 68) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R Z4259 u86 86),(R (R Z7846 u108 108) u116 116),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),Z5138,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6228 u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3297 127),(R Z6998 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z710,Z4476,Z710,Z710⟩,⟨(R u102 Z1751 102),Z5429,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2731 113),(R (R Z6524 u30 30) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7170 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3814,(R Z7397 u83 83),(R Z166 u20 20)⟩,⟨Z1038,Z4763,Z1038,Z1038⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u106 Z3003 106),(R (R Z6755 u68 68) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,(R Z4060 u86 86),(R Z7701 u30 30),Z406⟩,⟨(R (R Z1310 u28 28) u30 30),Z4973,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2237 u108 108),Z6094,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,(R Z6885 u83 83),Z3220,Z3220⟩⟩,⟨⟨Z565,(R Z4308 u86 86),Z565,Z565⟩,⟨Z1530,Z5184,Z1530,Z1530⟩,⟨(R u113 Z2533 113),(R (R Z6274 u83 83) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,(R (R Z7048 u82 82) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),Z4534,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,Z5532,Z1809,Z1809⟩,⟨(R Z2776 u38 38),Z6568,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,(R Z7201 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R Z7262 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4579,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1830 40),Z5598,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2846 127),(R Z6674 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3879,(R Z7483 u116 116),Z249⟩,⟨Z1141,Z4823,Z1141,Z1141⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z5968 u68 68) u83 83),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3063 127),(R Z6808 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4118,(R Z7736 u108 108),Z459⟩,⟨(R u92 Z1371 92),Z5035,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R Z2319 u47 47),(R Z6152 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3250 127),(R Z6919 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4382,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6344,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3439,Z7081,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7302 u83 83) u108 108),(R u1 Z37 1)⟩,⟨(R Z810 u112 112),Z4688,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1886,Z5709,Z1886,Z1886⟩,⟨Z2912,Z6710,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z288 102),Z3976,Z7596,(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4878,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2169 106),(R (R Z6018 u68 68) u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3137 63),(R (R Z6838 u30 30) u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z496,Z4170,(R (R Z7788 u108 108) u116 116),Z496⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5086 u86 86),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u102 Z2382 102),(R Z6194 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6966 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5380 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u20 20),Z6446,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3493,(R Z7132 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R (R Z7352 u30 30) u83 83),(R u1 Z92 1)⟩,⟨Z934,Z4740,Z934,Z934⟩,⟨(R u102 Z1959 102),Z5765,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,(R Z6735 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4020,(R Z7631 u116 116),(R u79 Z343 79)⟩,⟨Z1280,Z4920,Z1280,Z1280⟩,⟨Z2192,Z6062,Z2192,Z2192⟩,⟨(R Z3199 u30 30),(R Z6873 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4267 u86 86),(R Z7850 u116 116),(R u15 Z531 15)⟩,⟨Z1481,Z5149,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z6236 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z7024 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z714,Z4494,Z714,Z714⟩,⟨Z1765,Z5465,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6532 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3542,(R (R (R Z7177 u30 30) u82 82) u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R Z7436 u30 30),(R u1 Z199 1)⟩,⟨Z1064,(R Z4785 u86 86),Z1064,Z1064⟩,⟨Z1993,Z5830,Z1993,Z1993⟩,⟨(R u106 Z3010 106),(R (R Z6762 u68 68) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4068,(R Z7706 u30 30),(R u1 Z415 1)⟩,⟨(R u92 Z1318 92),Z4992,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u48 Z2247 48),(R Z6102 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3224,(R Z6896 u108 108),Z3224,Z3224⟩⟩,⟨⟨Z580,Z4322,Z580,Z580⟩,⟨Z1538,Z5192,Z1538,Z1538⟩,⟨(R u113 Z2537 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R Z7052 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4543,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨Z2781,(R Z6592 u116 116),Z2781,Z2781⟩,⟨Z3596,(R Z7221 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7280 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),Z4586,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,Z5614,Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R Z6682 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z264,Z3885,Z7488,Z264⟩,⟨(R Z1154 u24 24),Z4839,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,(R Z5980 u68 68),Z2102,Z2102⟩,⟨Z3092,(R Z6814 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z476,Z4134,(R Z7754 u108 108),Z476⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5048,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2343,Z6162,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4402,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5360 u86 86),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2597 49),(R Z6408 u30 30),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7104 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7321 u30 30) u83 83),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5715,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2929 49),(R Z6718 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3987 u86 86),Z7604,(R u15 Z305 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4891,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2179 106),(R Z6026 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3152 127),(R Z6844 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z502,Z4179,(R Z7811 u108 108),Z502⟩,⟨(R u92 Z1439 92),Z5105,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6212 u82 82),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3271 63),(R Z6983 u30 30),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4462,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1712,(R Z5395 u86 86),Z1712,Z1712⟩,⟨Z2700,(R Z6497 u30 30),Z2700,Z2700⟩,⟨Z3500,(R Z7149 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R (R Z7388 u83 83) u108 108),(R u65 Z129 65)⟩,⟨(R Z938 u20 20),Z4746,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1969 102),Z5776,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2986 u42 42),(R (R Z6745 u68 68) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z353,Z4038,(R Z7691 u30 30),Z353⟩,⟨Z1286,(R Z4944 u86 86),Z1286,Z1286⟩,⟨Z2204,Z6078,Z2204,Z2204⟩,⟨Z3208,(R (R Z6877 u68 68) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z544 79),(R Z4274 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1492,Z5155,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R (R Z6252 u30 30) u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R Z7030 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z718,Z4510,Z718,Z718⟩,⟨Z1788,Z5471,Z1788,Z1788⟩,⟨Z2750,Z6548,Z2750,Z2750⟩,⟨Z3564,(R (R Z7186 u82 82) u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3858,(R (R Z7441 u30 30) u116 116),(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z4794 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),Z5862,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3019 63),(R (R Z6769 u68 68) u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4080,(R Z7719 u30 30),(R u1 Z424 1)⟩,⟨(R u92 Z1326 92),Z5006,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2252,Z6110,Z2252,Z2252⟩,⟨Z3228,Z6900,Z3228,Z3228⟩⟩,⟨⟨(R Z590 u28 28),Z4330,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1547 u86 86),(R Z5316 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6290 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7058 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4550,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R u102 Z2791 102),Z6616,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3616,(R (R Z7238 u30 30) u82 82),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R (R Z7247 u30 30) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4568,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1823 40),Z5564,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2815 63),(R Z6654 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7450 u116 116),(R u65 Z227 65)⟩,⟨Z1086,Z4805,Z1086,Z1086⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5954 u68 68),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3045 127),(R Z6787 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R (R Z7726 u30 30) u108 108),(R u65 Z441 65)⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨Z2295,(R Z6128 u30 30),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z6907 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨(R Z1552 u86 86),(R Z5330 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7067 u83 83),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,(R (R Z7287 u82 82) u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4638,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5664,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u40 Z2865 40),(R Z6692 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3915,(R Z7586 u30 30),(R Z272 u38 38)⟩,⟨Z1171,Z4860,Z1171,Z1171⟩,⟨(R u106 Z2113 106),(R Z5998 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3097 u28 28),(R (R Z6830 u30 30) u68 68),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z484 u42 42),Z4149,Z7765,(R Z484 u42 42)⟩,⟨(R u92 Z1427 92),(R Z5075 u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u48 Z2351 48),(R (R Z6172 u82 82) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3259 127),(R Z6941 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5370 u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨Z2619,Z6428,Z2619,Z2619⟩,⟨Z3463,(R Z7122 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7331 u83 83),(R u65 Z66 65)⟩,⟨Z882,Z4730,Z882,Z882⟩,⟨(R u102 Z1905 102),Z5740,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2946 113),(R Z6727 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7623 u108 108),(R u15 Z320 15)⟩,⟨Z1241,(R Z4905 u86 86),Z1241,Z1241⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6036 u82 82),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6852 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4254 u86 86),(R Z7836 u108 108),Z512⟩,⟨Z1465,Z5124,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6222 u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6990 u30 30),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z707,Z4472,Z707,Z707⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5415 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2717 49),(R Z6518 u30 30),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3527,(R Z7166 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z163,Z3810,(R Z7393 u83 83),Z163⟩,⟨Z1025,Z4753,Z1025,Z1025⟩,⟨(R (R u102 Z1974 102) u104 104),Z5782,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u106 Z2994 106),(R (R Z6751 u68 68) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4052,(R Z7696 u30 30),(R u88 Z382 88)⟩,⟨Z1298,Z4963,Z1298,Z1298⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨Z3216,(R (R Z6882 u68 68) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z556 79),(R Z4302 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z6264 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R Z7038 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z723,Z4524,Z723,Z723⟩,⟨Z1799,Z5507,Z1799,Z1799⟩,⟨Z2771,Z6562,Z2771,Z2771⟩,⟨Z3578,(R (R Z7197 u82 82) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7255 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4572,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1827,Z5584,Z1827,Z1827⟩,⟨(R u127 Z2834 127),(R Z6664 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R Z7480 u108 108) u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4812,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z5962 u68 68) u82 82),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3057 127),(R Z6791 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4112,(R (R Z7730 u30 30) u116 116),(R u65 Z450 65)⟩,⟨(R Z1364 u28 28),Z5031,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2316 u47 47),Z6140,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6915 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4366,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z6336,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,Z7078,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R Z7292 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5670,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u88 Z2889 88),(R Z6704 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3955,(R Z7592 u108 108),(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4866,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R (R Z6012 u68 68) u108 108),Z2135,Z2135⟩,⟨Z3124,(R (R Z6835 u30 30) u68 68),Z3124,Z3124⟩⟩,⟨⟨Z491,Z4158,(R Z7771 u108 108),Z491⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5082 u86 86),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6184 u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3264,(R Z6960 u30 30),Z3264,Z3264⟩⟩,⟨⟨Z686,Z4426,Z686,Z686⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2664,(R Z6440 u116 116),Z2664,Z2664⟩,⟨Z3488,(R Z7126 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R Z7349 u30 30) u83 83),Z88⟩,⟨(R Z887 u20 20),Z4737,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1956 102),Z5751,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2955 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4011,(R Z7627 u116 116),(R u79 Z335 79)⟩,⟨Z1260,Z4916,Z1260,Z1260⟩,⟨(R (R u106 Z2188 106) u108 108),Z6044,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3177,(R (R Z6860 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R Z4262 u86 86),(R (R Z7847 u108 108) u116 116),(R u15 Z519 15)⟩,⟨Z1478,Z5140,Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6230 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z6999,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z711,Z4482,Z711,Z711⟩,⟨(R u106 Z1753 106),Z5433,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2732 113),(R Z6526 u30 30),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z7171 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3817,(R Z7412 u30 30),(R Z167 u20 20)⟩,⟨Z1046,Z4766,Z1046,Z1046⟩,⟨(R u40 Z1978 40),Z5825,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3005 106),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4062,(R (R Z7702 u30 30) u116 116),(R u1 Z408 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4976,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,Z6886,Z3221,Z3221⟩⟩,⟨⟨Z567,(R Z4310 u86 86),Z567,Z567⟩,⟨Z1532,Z5185,Z1532,Z1532⟩,⟨(R u113 Z2534 113),(R (R Z6276 u83 83) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R Z7049 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),Z4536,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1810,Z5534,Z1810,Z1810⟩,⟨(R Z2777 u38 38),Z6572,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R (R Z7216 u30 30) u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7267 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4580,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1831 40),Z5605,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2847 127),(R Z6676 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z255,Z3880,Z7484,Z255⟩,⟨Z1142,Z4824,Z1142,Z1142⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨Z3068,(R Z6809 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z462,Z4120,(R Z7738 u116 116),Z462⟩,⟨(R u92 Z1377 92),Z5044,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2338,Z6156,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R (R Z6921 u30 30) u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4384,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6346,Z2594,Z2594⟩,⟨Z3451,(R Z7096 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R (R Z7304 u83 83) u116 116),(R u1 Z38 1)⟩,⟨Z811,Z4692,Z811,Z811⟩,⟨(R Z1892 u38 38),Z5711,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6713 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3978,Z7599,(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4880,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2170 106),(R (R Z6020 u68 68) u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3139 63),(R Z6839 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4172,(R Z7790 u108 108),(R u106 Z498 106)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5087 u86 86),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u102 Z2383 102),(R Z6196 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),(R Z6968 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4450,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5381 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u20 20),Z6448,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3495,(R Z7134 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R (R Z7357 u83 83) u108 108),(R u1 Z100 1)⟩,⟨Z935,Z4741,Z935,Z935⟩,⟨(R u102 Z1960 102),Z5766,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,(R (R Z6737 u30 30) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4028,Z7632,(R u79 Z344 79)⟩,⟨Z1282,(R Z4940 u86 86),Z1282,Z1282⟩,⟨Z2193,Z6064,Z2193,Z2193⟩,⟨(R Z3200 u30 30),(R (R Z6874 u68 68) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z536,(R Z4270 u86 86),(R Z7852 u116 116),Z536⟩,⟨Z1482,Z5151,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6242 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z7027 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z715,Z4502,Z715,Z715⟩,⟨Z1770,Z5467,Z1770,Z1770⟩,⟨(R u113 Z2743 113),Z6538,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,(R (R Z7178 u82 82) u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R Z7438 u30 30),(R u1 Z200 1)⟩,⟨Z1065,(R Z4788 u86 86),Z1065,Z1065⟩,⟨Z2015,Z5835,Z2015,Z2015⟩,⟨(R u106 Z3011 106),(R (R Z6763 u68 68) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4072,(R Z7708 u30 30),(R u1 Z420 1)⟩,⟨Z1320,Z4999,Z1320,Z1320⟩,⟨(R u48 Z2248 48),(R Z6104 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3225,Z6897,Z3225,Z3225⟩⟩,⟨⟨Z583,Z4326,Z583,Z583⟩,⟨Z1539,(R Z5313 u86 86),Z1539,Z1539⟩,⟨(R u113 Z2538 113),(R (R Z6284 u83 83) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z7053 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),Z4544,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1814,Z5545,Z1814,Z1814⟩,⟨(R u102 Z2782 102),Z6596,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3613,(R (R Z7222 u82 82) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R (R Z7283 u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4588,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1835 40),Z5616,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2855,(R Z6684 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z268,Z3886,(R Z7578 u30 30),Z268⟩,⟨Z1155,Z4847,Z1155,Z1155⟩,⟨(R Z2107 u42 42),(R (R Z5986 u30 30) u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3093 u28 28),(R (R Z6815 u68 68) u116 116),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z480,Z4140,(R Z7759 u108 108),Z480⟩,⟨(R u92 Z1423 92),Z5049,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2344,Z6164,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z6930 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4404,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5361 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7322 u83 83),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5716,Z1897,Z1897⟩,⟨(R u49 Z2930 49),(R (R Z6720 u30 30) u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3990,Z7611,(R u15 Z308 15)⟩,⟨Z1235,Z4892,Z1235,Z1235⟩,⟨(R u106 Z2180 106),(R Z6028 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3153 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4182,(R Z7812 u116 116),(R u106 Z503 106)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5110,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u106 Z2393 106),(R (R Z6214 u82 82) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6986 u30 30),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z702,Z4464,Z702,Z702⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5405 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z6504 u30 30),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3505,(R Z7158 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3795,(R (R (R Z7389 u83 83) u108 108) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z939 u20 20),Z4748,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1970 102),Z5777,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2989 u42 42),(R Z6746 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u40 Z357 40),Z4042,(R (R Z7692 u30 30) u108 108),(R u40 Z357 40)⟩,⟨Z1287,(R Z4946 u86 86),Z1287,Z1287⟩,⟨(R Z2210 u47 47),Z6080,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3210,(R (R Z6878 u68 68) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z545 79),(R Z4276 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,Z5156,Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6254 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7032,Z3324,Z3324⟩⟩,⟨⟨Z719,Z4512,Z719,Z719⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨Z2753,(R Z6552 u108 108),Z2753,Z2753⟩,⟨Z3566,(R (R Z7187 u82 82) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3860,(R Z7442 u30 30),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z4796 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),Z5866,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3023 63),(R (R (R Z6774 u68 68) u83 83) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4082,(R Z7722 u30 30),(R u1 Z426 1)⟩,⟨(R u92 Z1327 92),Z5009,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u48 Z2259 48),Z6112,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3229,(R (R Z6901 u82 82) u83 83),Z3229,Z3229⟩⟩,⟨⟨(R Z591 u28 28),Z4331,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1548 u86 86),(R Z5317 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6292 u83 83),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R Z7063 u83 83) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4552,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1819 40),Z5550,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u102 Z2793 102),(R Z6618 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3617,(R (R (R Z7243 u30 30) u82 82) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7252 u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4569,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1824 40),Z5575,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2821 63),(R Z6656 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,Z7451,(R u65 Z232 65)⟩,⟨Z1095,Z4808,Z1095,Z1095⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5956 u68 68),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3049 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4102,(R (R Z7727 u30 30) u116 116),(R u65 Z446 65)⟩,⟨Z1355,Z5018,Z1355,Z1355⟩,⟨Z2300,Z6130,Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z5337 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7071 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7288 u82 82),(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4642,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5666,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u40 Z2871 40),Z6696,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3927,(R Z7587 u30 30),(R Z273 u38 38)⟩,⟨(R Z1181 u83 83),Z4862,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2115 106),(R Z6000 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u92 Z3101 92),(R (R Z6831 u30 30) u68 68),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z485 u42 42),Z4150,(R Z7766 u116 116),(R Z485 u42 42)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5077 u86 86),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u48 Z2352 48),(R Z6174 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3260 127),Z6942,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4420,Z676,Z676⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5371 u86 86),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2632 113),(R Z6430 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7123 u30 30) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R Z7343 u30 30) u83 83),(R u65 Z68 65)⟩,⟨Z883,Z4732,Z883,Z883⟩,⟨(R u102 Z1906 102),Z5744,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2947 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4006,(R (R Z7624 u108 108) u116 116),(R u79 Z328 79)⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6038 u83 83),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4255 u86 86),(R (R Z7843 u108 108) u116 116),(R u15 Z513 15)⟩,⟨(R Z1469 u30 30),Z5128,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6224 u82 82) u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3294 127),(R Z6991 u30 30),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,Z4474,Z708,Z708⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5416 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2719 49),(R Z6520 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R Z7167 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,(R (R Z7395 u83 83) u116 116),(R Z164 u20 20)⟩,⟨Z1026,Z4757,Z1026,Z1026⟩,⟨(R u102 Z1975 102),Z5786,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u106 Z2997 106),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4058 u86 86),(R Z7697 u30 30),(R u88 Z393 88)⟩,⟨Z1308,Z4969,Z1308,Z1308⟩,⟨Z2230,(R Z6090 u116 116),Z2230,Z2230⟩,⟨Z3218,(R Z6883 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),(R Z4306 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1527,Z5180,Z1527,Z1527⟩,⟨(R u113 Z2531 113),(R Z6270 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R (R Z7042 u30 30) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4530,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,Z5509,Z1800,Z1800⟩,⟨(R Z2774 u38 38),Z6564,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,(R Z7198 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7256 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z4577,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u127 Z2837 127),Z6668,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3876,(R Z7481 u108 108),Z244⟩,⟨(R (R Z1102 u24 24) u30 30),Z4816,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u40 Z2049 40),(R (R Z5964 u68 68) u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3061 127),(R Z6792 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4114,(R (R Z7731 u30 30) u116 116),(R u65 Z452 65)⟩,⟨(R Z1366 u28 28),Z5033,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2317 u47 47),Z6148,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3248 127),(R Z6916 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4374,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5342 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6338 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R Z7079 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R (R Z7296 u30 30) u83 83),Z35⟩,⟨(R u79 Z787 79),Z4684,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R u88 Z2900 88),(R Z6706 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z284,Z3971,Z7593,Z284⟩,⟨(R u88 Z1216 88),Z4867,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2167 106),(R Z6014 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3127 63),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4166,(R Z7782 u108 108),(R u106 Z492 106)⟩,⟨(R u92 Z1432 92),(R Z5083 u86 86),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u106 Z2380 106),(R (R Z6190 u30 30) u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3265 63),Z6961,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4428,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩,⟨Z3489,(R Z7127 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R (R (R Z7350 u30 30) u83 83) u116 116),(R u1 Z89 1)⟩,⟨(R Z888 u20 20),Z4738,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1957 102),Z5762,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2956 113),(R (R Z6732 u68 68) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4012,Z7629,(R u79 Z340 79)⟩,⟨Z1273,Z4918,Z1273,Z1273⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3188,(R (R Z6869 u68 68) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z524 15),(R Z4263 u86 86),(R Z7848 u108 108),(R u15 Z524 15)⟩,⟨Z1479,Z5145,Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z6232 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u112 112),Z7000,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z712,Z4490,Z712,Z712⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5454,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2733 113),(R Z6528 u30 30),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3539,Z7172,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z7422,Z194⟩,⟨Z1048,Z4767,Z1048,Z1048⟩,⟨(R u40 Z1980 40),Z5826,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z3007 106),(R (R Z6760 u68 68) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4064,(R Z7703 u30 30),(R u1 Z411 1)⟩,⟨(R u92 Z1315 92),Z4977,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2240 u108 108),Z6098,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R Z6890 u30 30),Z3222,Z3222⟩⟩,⟨⟨Z569,Z4314,Z569,Z569⟩,⟨Z1533,Z5190,Z1533,Z1533⟩,⟨(R u113 Z2535 113),(R Z6278 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R (R Z7050 u82 82) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4541,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1811,Z5539,Z1811,Z1811⟩,⟨(R Z2778 u38 38),Z6580,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3594,(R Z7217 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7269 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4582,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1832,Z5611,Z1832,Z1832⟩,⟨(R u127 Z2849 127),(R (R Z6678 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z259,Z3881,(R Z7486 u116 116),Z259⟩,⟨(R Z1150 u24 24),Z4828,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,(R Z5972 u68 68),Z2095,Z2095⟩,⟨Z3071,(R Z6812 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z470,(R Z4126 u86 86),(R Z7743 u108 108),Z470⟩,⟨(R Z1393 u83 83),Z5045,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2340,(R Z6158 u116 116),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R Z6922 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4390,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R Z7305 u83 83),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4698,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z5712,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z6714 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3980,(R Z7600 u108 108),(R Z294 u86 86)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4881,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2171 106),(R Z6022 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3140 63),(R Z6840 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4177,(R Z7795 u116 116),(R u106 Z500 106)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5092,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2384,(R Z6204 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z6970,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4452,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5391 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u20 20),(R Z6494 u30 30),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3496,Z7136,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R Z7360 u83 83),(R u1 Z104 1)⟩,⟨Z936,Z4743,Z936,Z936⟩,⟨(R u102 Z1967 102),Z5767,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2969,(R Z6738 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R Z7688 u30 30),(R u79 Z346 79)⟩,⟨Z1283,(R Z4941 u86 86),Z1283,Z1283⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R Z3201 u30 30),(R (R (R Z6875 u68 68) u108 108) u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4271 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1490,Z5152,Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z6244 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R (R Z7028 u108 108) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z716,Z4506,Z716,Z716⟩,⟨Z1783,Z5468,Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R (R (R Z7183 u82 82) u83 83) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3848,(R (R Z7439 u30 30) u108 108),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4789 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨Z3013,(R (R Z6766 u68 68) u83 83),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z421 1),Z4074,(R (R Z7709 u30 30) u116 116),(R u1 Z421 1)⟩,⟨Z1321,Z5002,Z1321,Z1321⟩,⟨(R u48 Z2249 48),(R Z6106 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3226,(R Z6898 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R Z588 u28 28),Z4328,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1542,(R Z5314 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2540 113),(R Z6286 u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,(R Z7055 u83 83),Z3376,Z3376⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4546,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u102 Z2787 102),(R Z6610 u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3614,(R (R Z7224 u82 82) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4626,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1836 40),Z5650,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2859,(R Z6686 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z3895,(R (R Z7583 u30 30) u108 108),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),Z4849,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R (R Z5988 u30 30) u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u28 28),(R Z6816 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z481 u42 42),Z4142,(R (R Z7760 u108 108) u116 116),(R Z481 u42 42)⟩,⟨(R u92 Z1424 92),Z5050,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2345,Z6166,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6931 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4410,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5363 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2607 49),Z6412,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R Z7118 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7327 u83 83) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4722,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5726,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),(R Z6721 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3994,(R Z7618 u108 108),(R u15 Z309 15)⟩,⟨Z1236,Z4896,Z1236,Z1236⟩,⟨(R u106 Z2181 106),Z6030,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3154 127),(R Z6846 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4184,(R Z7815 u116 116),(R u106 Z504 106)⟩,⟨(R u92 Z1443 92),Z5112,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u102 Z2394 102),(R (R Z6216 u82 82) u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R (R Z6987 u30 30) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,Z4466,Z703,Z703⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5406 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z6512 u30 30),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R Z7163 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z150,Z3797,(R (R Z7390 u83 83) u108 108),Z150⟩,⟨(R Z940 u20 20),Z4749,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5778,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2990 u42 42),(R Z6747 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u40 Z360 40),Z4044,(R Z7693 u30 30),(R u40 Z360 40)⟩,⟨Z1288,(R Z4949 u86 86),Z1288,Z1288⟩,⟨(R Z2211 u47 47),(R Z6082 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3212,(R Z6879 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z550 79),(R Z4282 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5166,Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z6256 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7034 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z720,Z4514,Z720,Z720⟩,⟨Z1796,Z5486,Z1796,Z1796⟩,⟨Z2762,Z6556,Z2762,Z2762⟩,⟨Z3572,(R Z7189 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R Z7443 u30 30),(R u65 Z221 65)⟩,⟨Z1075,(R Z4797 u86 86),Z1075,Z1075⟩,⟨(R Z2028 u104 104),Z5867,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z6778 u68 68) u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R (R Z7723 u30 30) u108 108),(R u65 Z434 65)⟩,⟨(R u92 Z1330 92),Z5010,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u48 Z2260 48),Z6118,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3232 63),(R Z6902 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u92 Z594 92),Z4332,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1549,(R Z5321 u86 86),Z1549,Z1549⟩,⟨(R u49 Z2545 49),Z6298,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z7064 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4558,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1820,Z5560,Z1820,Z1820⟩,⟨(R u102 Z2796 102),(R Z6620 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3618,(R (R Z7244 u30 30) u82 82),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R Z7253 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4570,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1825 40),Z5578,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2824 63),Z6660,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7465 u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4810,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u40 Z2040 40),(R Z5958 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),(R Z6789 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R Z7728 u30 30),(R u65 Z447 65)⟩,⟨Z1356,Z5019,Z1356,Z1356⟩,⟨Z2301,Z6132,Z2301,Z2301⟩,⟨(R u63 Z3240 63),(R Z6913 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4362,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5338 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6330 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7072,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,(R (R Z7290 u82 82) u116 116),(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4644,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5667,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u40 Z2876 40),Z6700,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z275,Z3934,Z7588,Z275⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4863,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2116 106),(R Z6008 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u92 Z3110 92),(R (R Z6833 u30 30) u68 68),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z486,Z4151,(R Z7767 u116 116),Z486⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5078 u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2358,(R Z6176 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z6943 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z678,Z4422,Z678,Z678⟩,⟨Z1659,(R Z5372 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R Z6432 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R Z7124 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7347 u30 30) u83 83),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z4733,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R Z6729 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4008,(R Z7625 u108 108),(R u79 Z331 79)⟩,⟨Z1247,Z4911,Z1247,Z1247⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6040 u83 83),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z6855 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4258 u86 86),(R Z7844 u108 108),(R u15 Z517 15)⟩,⟨(R Z1470 u30 30),Z5135,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6226 u82 82),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u127 Z3295 127),(R Z6996 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z709,Z4475,Z709,Z709⟩,⟨(R u102 Z1750 102),Z5421,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2727 113),(R (R Z6522 u30 30) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z7168,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3813,(R (R Z7396 u83 83) u116 116),(R Z165 u20 20)⟩,⟨Z1027,Z4758,Z1027,Z1027⟩,⟨(R (R u102 Z1976 102) u104 104),Z5787,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u106 Z3001 106),(R (R Z6754 u68 68) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4059 u86 86),(R Z7699 u30 30),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1309 u28 28) u30 30),Z4971,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2236 u108 108),(R Z6092 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,(R Z6884 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z562,(R Z4307 u86 86),Z562,Z562⟩,⟨Z1529,Z5181,Z1529,Z1529⟩,⟨(R u113 Z2532 113),(R Z6272 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7043 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),Z4532,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,Z5530,Z1808,Z1808⟩,⟨Z2775,Z6566,Z2775,Z2775⟩,⟨Z3589,(R (R Z7199 u82 82) u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R (R Z7260 u82 82) u108 108),(R u1 Z13 1)⟩,⟨(R u79 Z754 79),Z4578,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1829 40),Z5588,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3878,(R Z7482 u108 108),Z247⟩,⟨Z1129,Z4818,Z1129,Z1129⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5966 u68 68) u83 83),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3062 127),(R (R Z6807 u30 30) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4116,(R Z7732 u30 30),Z455⟩,⟨(R u92 Z1370 92),Z5034,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2318 u47 47),(R Z6150 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3249 127),(R Z6917 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4378,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6340 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,Z7080,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7297 u83 83),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4686,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,Z5705,Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6708 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3974,(R Z7594 u116 116),(R u102 Z286 102)⟩,⟨(R u88 Z1218 88),Z4877,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R Z6016 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3128 63),(R (R Z6837 u30 30) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4168,(R Z7787 u108 108),(R u106 Z495 106)⟩,⟨(R u92 Z1433 92),(R Z5085 u86 86),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u106 Z2381 106),(R (R Z6192 u30 30) u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),Z6962,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4432,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u20 20),Z6444,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3491,Z7129,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R (R Z7351 u30 30) u83 83),(R u1 Z91 1)⟩,⟨Z889,Z4739,Z889,Z889⟩,⟨(R u102 Z1958 102),Z5763,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),(R Z6733 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R Z7630 u116 116),(R u79 Z341 79)⟩,⟨Z1274,Z4919,Z1274,Z1274⟩,⟨Z2191,(R Z6058 u30 30),Z2191,Z2191⟩,⟨Z3194,(R (R Z6871 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z529 15),(R Z4266 u86 86),(R Z7849 u116 116),(R u15 Z529 15)⟩,⟨Z1480,Z5146,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z6234 u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z7013 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z713,Z4492,Z713,Z713⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5461,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2738 113),(R Z6530 u30 30),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3540,(R (R Z7173 u82 82) u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R Z7434 u30 30),(R u1 Z195 1)⟩,⟨Z1063,(R Z4784 u86 86),Z1063,Z1063⟩,⟨(R u40 Z1981 40),Z5829,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u106 Z3008 106),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4066,(R Z7704 u30 30),(R u1 Z414 1)⟩,⟨(R u92 Z1317 92),Z4981,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2241,Z6100,Z2241,Z2241⟩,⟨Z3223,Z6891,Z3223,Z3223⟩⟩,⟨⟨Z574,Z4318,Z574,Z574⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6280 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7051 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z4542,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,Z5540,Z1812,Z1812⟩,⟨(R Z2779 u38 38),(R Z6584 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3595,(R Z7218 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R (R Z7278 u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4584,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨(R u127 Z2850 127),(R (R Z6680 u108 108) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,Z3884,(R Z7487 u116 116),Z261⟩,⟨(R Z1153 u24 24),Z4836,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,(R Z5978 u68 68),Z2096,Z2096⟩,⟨Z3085,(R (R Z6813 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z471,Z4130,(R Z7745 u116 116),Z471⟩,⟨(R u92 Z1421 92),Z5046,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2342,(R Z6160 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z6927 u83 83) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4400,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5357 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6406 u30 30),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,(R Z7102 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7306 u83 83),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4702,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5714,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6716 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R Z3986 u86 86),(R Z7602 u116 116),Z300⟩,⟨(R u88 Z1228 88),Z4882,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2172 106),(R Z6024 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4178,(R (R Z7809 u108 108) u116 116),(R u106 Z501 106)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5099,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6210 u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6982 u30 30),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4458,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5394 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u20 20),(R Z6496 u30 30),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3498,(R Z7147 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7361 u83 83),(R u65 Z127 65)⟩,⟨Z937,Z4745,Z937,Z937⟩,⟨(R u102 Z1968 102),Z5774,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2978,(R (R Z6743 u68 68) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z349,Z4032,(R Z7689 u30 30),Z349⟩,⟨Z1285,(R Z4942 u86 86),Z1285,Z1285⟩,⟨Z2203,Z6072,Z2203,Z2203⟩,⟨(R Z3203 u30 30),(R (R Z6876 u68 68) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4272 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,Z5154,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R (R Z6250 u30 30) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7029 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z717,Z4508,Z717,Z717⟩,⟨Z1785,Z5470,Z1785,Z1785⟩,⟨(R u113 Z2745 113),Z6546,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3563,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3854,(R Z7440 u30 30),(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),(R Z4791 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z5855,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,(R (R (R Z6768 u30 30) u68 68) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z4076,(R Z7710 u30 30),(R u1 Z423 1)⟩,⟨Z1324,Z5004,Z1324,Z1324⟩,⟨Z2250,(R Z6108 u83 83),Z2250,Z2250⟩,⟨Z3227,Z6899,Z3227,Z3227⟩⟩,⟨⟨(R Z589 u28 28),Z4329,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1545,(R Z5315 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2542 49),(R Z6288 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R (R Z7057 u30 30) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),Z4548,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5548,Z1817,Z1817⟩,⟨Z2790,(R Z6612 u108 108),Z2790,Z2790⟩,⟨Z3615,(R Z7226 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R Z7285 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z4628,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1837 40),Z5653,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2860,(R Z6688 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z270 u38 38),Z3903,(R Z7584 u30 30),(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),Z4851,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R Z5990 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3095 u28 28),(R Z6817 u68 68),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R Z482 u42 42),Z4146,(R Z7761 u108 108),(R Z482 u42 42)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5054,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6935 u30 30),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4414,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5367 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2609 49),Z6416,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z7119 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7329 u83 83) u116 116),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z5729,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2940 113),(R Z6725 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3998,(R Z7620 u116 116),(R u15 Z314 15)⟩,⟨Z1238,Z4897,Z1238,Z1238⟩,⟨(R u106 Z2182 106),Z6032,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3162 127),(R Z6847 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4186,(R Z7816 u116 116),(R u106 Z505 106)⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6988 u30 30),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z704,Z4468,Z704,Z704⟩,⟨(R Z1735 u38 38),(R Z5409 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z6514 u30 30) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R (R Z7164 u108 108) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R (R Z7391 u83 83) u108 108),Z152⟩,⟨(R Z941 u20 20),Z4750,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5780,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2991 u42 42),(R (R (R Z6748 u68 68) u82 82) u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u40 Z366 40),Z4046,(R (R Z7694 u30 30) u116 116),(R u40 Z366 40)⟩,⟨Z1296,(R Z4950 u86 86),Z1296,Z1296⟩,⟨(R Z2212 u47 47),(R Z6084 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3213,(R Z6880 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),(R Z4290 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z5169,Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z6260 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R Z7035 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z721,Z4516,Z721,Z721⟩,⟨Z1797,Z5500,Z1797,Z1797⟩,⟨Z2766,(R Z6558 u116 116),Z2766,Z2766⟩,⟨Z3574,(R (R Z7191 u30 30) u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3863,(R Z7448 u108 108),(R u65 Z225 65)⟩,⟨Z1082,(R Z4798 u86 86),Z1082,Z1082⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z6782 u30 30) u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4092,(R (R (R Z7724 u30 30) u108 108) u116 116),(R u65 Z437 65)⟩,⟨Z1333,Z5013,Z1333,Z1333⟩,⟨(R u48 Z2261 48),Z6120,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3233 63),(R Z6904 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u92 Z603 92),Z4338,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1550 u86 86),(R Z5327 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2546 49),(R Z6306 u30 30),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R (R Z7065 u83 83) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),Z4560,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,Z5561,Z1821,Z1821⟩,⟨(R Z2801 u86 86),Z6624,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3619,(R (R (R Z7245 u30 30) u82 82) u116 116),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37309 ok37309)
