import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 9002857885863061717048) (lf 57349)) (node (lf 87971266216078) (lf 774698305040252944) (lf 87971266216078) (lf 87971266216078)) (node (lf 1026937276495052932) (lf 9150485872852442087464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1117015860944175200) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 774708755769425936) (lf 127558113624156) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 954855485616750616) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755149) (lf 927836086473424940) (lf 6241755149) (lf 6241755149)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 1116985077504344104) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 1117015860944044056) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 7516815412) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 115458653700116) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1008916278633300040) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297257) (lf 981870486714155036) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890928797) (lf 136347495530560) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 115461338054716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3408215) (lf 134152767569976) (lf 1335435)) (node (lf 1368227) (lf 963849490866274320) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 8265105207707556298792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474212521) (lf 8560036922513145774088) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5033271307) (lf 89619862257680) (lf 5033271307) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 109955995041816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231113) (lf 1116987273641852972) (lf 5302231113) (lf 5302231113)) (node (lf 13724918087124272185396) (lf 8707745985290935238668) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1812111379) (lf 94568939651116) (lf 1812111379) (lf 1812111379)) (node (lf 3825639445) (lf 6862963500321660567580) (lf 3825639445) (lf 3825639445)) (node (lf 1098995421161226388) (lf 954863182198341686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846266557) (lf 120957419880486) (lf 16846266557) (lf 16846266557))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 6862963506918730334248) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 954873077803089992) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 120959567364166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 129754989428796) (lf 9463472261)) (node (lf 100617059377319) (lf 8265042144118633463824) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839325892) (lf 963864884029063212) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 7305757404690416893960) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 116561319460888) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884139) (lf 102259682131992) (lf 130304812884139) (lf 130304812884139)) (node (lf 7584096329) (lf 100060658843700) (lf 7584096329) (lf 7584096329)) (node (lf 7986798679) (lf 107762072190996) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 113262784528436) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 954848888547082268) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 9150539923744552026166) (lf 51133398278219) (lf 51133398278219)) (node (lf 1126034063100707004) (lf 115460130095146) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 103914386186381) (lf 702640708586242064) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 92363272126504) (lf 35738221977629) (lf 35738221977629)) (node (lf 1597603) (lf 1117002666804641864) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 1933420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 8707908145663846449220) (lf 11208351879)) (node (lf 57727112241161) (lf 774704900767711256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 900814488306450476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 130307833233580) (lf 7453151215494289850380) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6346382602072256233604) (lf 107212853313564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 116553870311448) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 117653516058676) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466164280) (lf 101165002326036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 102265521045562) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 900805692213428252) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 102262098198586) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 127555295051826) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 702640711807500304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 7379535391378320605224) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 119854284357708) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 107764085456946) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 8117450199120411656248) (lf 155659)) (node (lf 4362346525) (lf 7822194185559232315408) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 1008898681950797864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261111943) (lf 819744752043212816) (lf 9003074085033454960744) (lf 110512261111943)) (node (lf 10994736881380184383498) (lf 94561490010136) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59928551661581) (lf 1008900880974053420) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 6936804511016068513804) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973581) (lf 819749701120606252) (lf 1140973581) (lf 1140973581)) (node (lf 1089973376418857106) (lf 6862945485923151052828) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206611) (lf 113257214492724) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 3959660571) (lf 116553870311491) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 7822347314543632957468) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 1117005965339246656) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 129754989428796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 3557105669) (lf 1116971880478572560) (lf 3557105669) (lf 3557105669)) (node (lf 40136939708425) (lf 9150593959243499175976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 101164197019656) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403029131) (lf 92369915805720) (lf 10403029131) (lf 10403029131)) (node (lf 4094009387) (lf 117653515960344) (lf 4094009387) (lf 4094009387)) (node (lf 6510207049) (lf 900815588086579246) (lf 6510207049) (lf 6510207049)) (node (lf 16712114419) (lf 8707773006888699510796) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 95668450885678) (lf 10134659219) (lf 10134659219)) (node (lf 7852236853) (lf 7600833263271384809500) (lf 7852236853) (lf 7852236853)) (node (lf 1540278906820018198) (lf 900819986133090358) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 17248985277) (lf 8560118003799113007142) (lf 17248985277) (lf 17248985277))) (node (node (lf 51129237020685) (lf 116555749425219) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450858) (lf 7822194198753371848744) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 109958679593032) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1654858) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 111063828348996) (lf 13221601413)) (node (lf 127005875314855) (lf 1008885487811264528) (lf 127005875314855) (lf 127005875314855)) (node (lf 127556839309448) (lf 819749694476828716) (lf 127556839309448) (lf 127556839309448)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 10939662360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129754989961386) (lf 113254932676632) (lf 129754989961386) (lf 129754989961386)) (node (lf 12396716463577138528272) (lf 1008906378532012084) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130775) (lf 1212436) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237074) (lf 123158389325876) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 85769423585308) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 900822184887844922) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 129753781469226) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 819734300642705424) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107373) (lf 954855485616848936) (lf 12685107373) (lf 12685107373)) (node (lf 7852597349) (lf 113257214492748) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 134155183489116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 120959567364166) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 900805692213133336) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315497035) (lf 963864884029161516) (lf 7315497035) (lf 7315497035)) (node (lf 7449731119) (lf 6936723446222775697420) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907278172292) (lf 774711505823563816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130853629149350) (lf 7516815384) (lf 130853629149350) (lf 130853629149350)) (node (lf 8929188018558074372242) (lf 136347495432244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 8560136008302017871892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 13086851136) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 1008892084880932892) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 109956263641152) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 107764488110136) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 6715371526736136437776) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 92364077531176) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8265096221399022469198) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 115460666966066) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 8560181064089500958776) (lf 1204357)) (node (lf 6509830169) (lf 9150359758868735950864) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 8265069178910537269288) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 6936642379230459625480) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261177481) (lf 900809545336029200) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 94563100622872) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 927836088755142700) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 8707691942095406694412) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 94563100811308) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 7822176177757792567324) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 117655261069364) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 97867675353126) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 119859854393420) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 8265096193911231774748) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101296800) (lf 116555749425216) (lf 15101296800) (lf 15101296800)) (node (lf 3326221) (lf 115461874925636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 73733) (lf 3440993) (lf 8560181066288524214332) (lf 73733)) (node (lf 1315079681447624708) (lf 7822257235954015617040) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 7047028805) (lf 7822203208151649861676) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 1114120) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 13086654488) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 100059853537304) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510206993) (lf 954858784151928878) (lf 6510206993) (lf 6510206993)) (node (lf 16712114389) (lf 134149814779916) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 100066497314868) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 774704905331245084) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443613405) (lf 134151559610406) (lf 16443613405) (lf 16443613405))) (node (node (lf 85837127537679366701088780) (lf 117658683834454) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 783718697629237288) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 927851481917931592) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 134153975529546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 8117513256112264724548) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 8265069165716397735952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 837764092986343468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662957) (lf 111059801817096) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81000834017453136398098436) (lf 774704902311346204) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129754989961356) (lf 136347495432216) (lf 129754989961356) (lf 129754989961356)) (node (lf 102158438002440724053245970) (lf 900822184887795764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 134150351650836) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 100066497495094) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685277846) (lf 7822239228152575868956) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 981886979388473402) (lf 138003407855819) (lf 138003407855819)) (node (lf 1720445434587955310) (lf 129753781469226) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 121508719763613) (lf 954842291477086224) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441187618913452064) (lf 819747495453573160) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315693637) (lf 1008922871206674508) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 6936804531906789441586) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 120959835799626) (lf 22541666164743)) (node (lf 128105521160329) (lf 85769423388696) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 1116987273641459756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 92369916002344) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 113257214492696) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 981894675969933364) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238713) (lf 107762072190996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 10939662400) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 7600959364060951412764) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555702301) (lf 109958679560256) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105569) (lf 1507384) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 756683907336044560) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 1008898681950699560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9150593980134220103758) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 134152364916786) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 115461069619256) (lf 1204359)) (node (lf 10805813393) (lf 900799095143563280) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 8043735271623384268840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915945) (lf 91268592222216) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812293645844612) (lf 963859940119330832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129204361715851) (lf 1116987273641295896) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813011087502) (lf 963864885774172204) (lf 113813011087502) (lf 113813011087502)) (node (lf 9224480056519836713138) (lf 7453367388276404027404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170764) (lf 963864889196724268) (lf 87970662170764) (lf 87970662170764)) (node (lf 3557187605) (lf 9150341751067296202780) (lf 3557187605) (lf 3557187605)) (node (lf 134704470204565) (lf 136347495825460) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332141) (lf 108862791794726) (lf 16846332141) (lf 16846332141))) (node (node (lf 12550627475) (lf 136350381572172) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 1008892085954936860) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 123152819290176) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 129755526299716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 115461338054716) (lf 4630618117)) (node (lf 1315106070263595012) (lf 79172353916944) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 128106595147973) (lf 900814488306352172) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 109964249595928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 954863182198259736) (lf 7315234829) (lf 7315234829)) (node (lf 5167980561) (lf 954858786031042606) (lf 5167980561) (lf 5167980561)) (node (lf 2023543) (lf 93468420816916) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 13086752820) (lf 14161436819) (lf 14161436819)) (node (lf 11437512781245968597014) (lf 85766202359836) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135254360342678) (lf 8265069186607118663734) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058959936815324) (lf 103365502009386) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 8043564134837543878696) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 8265123239698251857992) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 129756465823826) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 129755526299716) (lf 9597689991)) (node (lf 1384489) (lf 1008885488885170192) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 7822257251347178405932) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016382146554406048989228) (lf 134149546344456) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720901) (lf 837759151358033948) (lf 86321394720901) (lf 86321394720901)) (node (lf 1360147563759878182) (lf 1008916274136809496) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 118211795902611) (lf 102262098051124) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 97866467393556) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 102265520652346) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953558581) (lf 7600896313666168111132) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 8265042167208377647162) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056439) (lf 107764085456946) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 6346382602065745772560) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441222253865271328) (lf 8264961092519480180776) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 827461) (lf 1008923970718318668) (lf 827461) (lf 827461)) (node (lf 3326259) (lf 8117414167024857743410) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 89619861536784) (lf 120960372670546) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 92363272028184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241755205) (lf 7896107278036934131756) (lf 6241755205) (lf 6241755205)) (node (lf 7584194665) (lf 1146892) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892722831) (lf 954855490918711336) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357093109778) (lf 1117009263874179096) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 46734814781461) (lf 116553870311476) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 108861583835156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 109962102145096) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 900805694897848348) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853205) (lf 117653516156992) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 134152767569976) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 756683909751963664) (lf 1319055) (lf 1319055)) (node (lf 1026937276696404162) (lf 7600959370658021179432) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 981901274516242516) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 7748479288848530505784) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7305793459875714990136) (lf 90117)) (node (lf 1318945) (lf 7379472327789397770256) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 927833887450169384) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869320014209028) (lf 783715955024183312) (lf 129757136912476) (lf 79791760605869320014209028)) (node (lf 32438613270539) (lf 1008898681950502936) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315496973) (lf 954857684640301100) (lf 7315496973) (lf 7315496973)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 783720904101576748) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 136347495825432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 136347495530548) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 8117513229723985657876) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330428900450345598984) (lf 109962102440008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416630952) (lf 1008892084881031196) (lf 12416630952) (lf 12416630952)) (node (lf 15101304989) (lf 954876376337989696) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 1540156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3424599) (lf 8707854095871248138296) (lf 1597579)) (node (lf 1400995) (lf 981863889644191760) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 8265123222106065813544) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 9002758780282980319240) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885902347) (lf 1116982327450206224) (lf 2885902347) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 5100699672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510207053) (lf 954858784151732270) (lf 6510207053) (lf 6510207053)) (node (lf 112434528969722038816768052) (lf 108861046964236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 1116987276527599660) (lf 3422724115) (lf 3422724115)) (node (lf 7852204085) (lf 774704902110019612) (lf 7852204085) (lf 7852204085)) (node (lf 9003002017000365523092) (lf 1008906378532094006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846135485) (lf 127554489745446) (lf 16846135485) (lf 16846135485))) (node (node (lf 8043618171440365453450) (lf 981901280086278228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 774711499179786280) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 963880277192048712) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3490073) (lf 127556637229126) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 134153036005436) (lf 10000343173)) (node (lf 96218610196615) (lf 900799097828081680) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514207752328) (lf 981879282806980652) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943787) (lf 103363220307976) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 119859854393368) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 954865381221548056) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510157841) (lf 927841584031383604) (lf 6510157841) (lf 6510157841)) (node (lf 7986667575) (lf 108861583835156) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 116559171977268) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 963856087936040988) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 1008906379606097974) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153055660864929980) (lf 1392682) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 121506572230797) (lf 756683904919994384) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 900812289283096616) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 954876376337989708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 1998964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 9003056050843736145988) (lf 13355835527)) (node (lf 3825541129) (lf 85765396856856) (lf 3825541129) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 94563100786732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 954870333855924252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 117653516156952) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 119852807749684) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 8560117993903508357140) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 1116994973108994106) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 85767007764508) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817037) (lf 8265096210403906191418) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034801) (lf 129754318340146) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414155484147122316) (lf 7822122127965194256400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 8264979106917989695528) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 123152819290188) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 9002893911361545863218) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260743) (lf 8560172056890246201400) (lf 9518817189505810874372)) (node (lf 6509830173) (lf 8043555114444149587984) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 92366493548584) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 81372987424776) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92918464454789) (lf 837759150552727568) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 819749693805658136) (lf 102816082665643) (lf 102816082665643)) (node (lf 59929625468941) (lf 94565516804140) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 837764099630121004) (lf 1140957193) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 756690503600504860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 981901273039798324) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056411) (lf 129752305074196) (lf 2056411) (lf 2056411))) (node (node (lf 6107144219) (lf 116561319460940) (lf 6107144219) (lf 6107144219)) (node (lf 136351858475176) (lf 8265069172313467502620) (lf 136351858475176) (lf 136351858475176)) (node (lf 8657838173) (lf 963886874261880896) (lf 8657838173) (lf 8657838173)) (node (lf 3178765) (lf 134153036005436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3490139) (lf 8117450201319434911804) (lf 1089541)) (node (lf 6778429481) (lf 819734301314039824) (lf 6778429481) (lf 6778429481)) (node (lf 7047028807) (lf 1116985074618597416) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 103363220307976) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 94568939094040) (lf 11476770955) (lf 11476770955)) (node (lf 3020251149) (lf 123151745187864) (lf 3020251149) (lf 3020251149)) (node (lf 7583948873) (lf 7822320302841473335342) (lf 7583948873) (lf 7583948873)) (node (lf 136905641320661) (lf 115458116829196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 95668450983982) (lf 10403094675) (lf 10403094675)) (node (lf 7852171285) (lf 7822194192156302082076) (lf 7852171285) (lf 7852171285)) (node (lf 1540295949585891350) (lf 7600959378354602573878) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17248919773) (lf 8560136018197622521894) (lf 17248919773) (lf 17248919773))) (node (node (lf 51131384569877) (lf 116561319690324) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486450842) (lf 8043555127638289121320) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 1117002666804346952) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 120959835799626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 8117477227315245695044) (lf 13221666949)) (node (lf 100617059360903) (lf 79172354015248) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8560172030501967134728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 136352529055768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129753983303820) (lf 116553870213144) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728595) (lf 100063074762804) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 120956211920916) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 10939662388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 6863008536317934354460) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 102259682181178) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 134151828045866) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 79169132363792) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 981877083783725096) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1117005965339246668) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 129757942218856) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 127556637229126) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 85767007469592) (lf 101716168335497) (lf 101716168335497)) (node (lf 5167996941) (lf 981879282807078956) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 93467883945996) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523460) (lf 92369915904040) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130853629149326) (lf 136347495530520) (lf 130853629149326) (lf 130853629149326)) (node (lf 8929206032956583854226) (lf 109956263641140) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456441) (lf 9002857866071852417044) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 113262784528448) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 85769423683612) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 927851479636181056) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 108863999754296) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 6862945479326081286160) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 927833887450071080) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 954876378217087054) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 120958225186866) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 111063023042616) (lf 1335429)) (node (lf 4362346513) (lf 7822203192758487072784) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 927833889731887144) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487591464) (lf 7231790284410349322248) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 756683911430455428) (lf 89619861962768) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 954857684640038936) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8043735273822407524396) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 7231970430594467725324) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 107213927055404) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864371) (lf 8043537106642709839900) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 1008926169741606964) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 101166210285606) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 123156241842252) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 954848890426392604) (lf 67623924949035) (lf 67623924949035)) (node (lf 140752589652128) (lf 1117009263874179136) (lf 140752589652128) (lf 140752589652128)) (node (lf 3490065) (lf 1605700) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 111063291478076) (lf 4630585349)) (node (lf 1315106070263595048) (lf 79169937997840) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 4899512329) (lf 819749693805723692) (lf 4899512329) (lf 4899512329)) (node (lf 7315742795) (lf 120955406614536) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 100066497314840) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 900819985864507416) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948817) (lf 7822347324439237607470) (lf 7583948817) (lf 7583948817)) (node (lf 136905641205973) (lf 8707854071681992327180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161207443) (lf 102265520603188) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 9150359765465805717532) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 954863182198439990) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443613373) (lf 9003056034351061729318) (lf 16443613373) (lf 16443613373))) (node (node (lf 85837127663781805736280084) (lf 1008926174237950042) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 783718698434543656) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 8043735289215570313288) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1720402) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 9002956971651933814852) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 927820695592353808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 7379535393577343860780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722466349) (lf 120955406614536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720907) (lf 783715955829489692) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 109956263641112) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 102259682132020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1008906383028650038) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986675685179542) (lf 837755296893321244) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 1008908577555349562) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 134151828045866) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 1008885487810838544) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441222253865304120) (lf 7379517376979811090472) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 893029) (lf 116555749425228) (lf 893029) (lf 893029)) (node (lf 3457327) (lf 101167015591986) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 129755928952906) (lf 13745036271621)) (node (lf 101166412513416) (lf 774711497837576216) (lf 101166412513416) (lf 101166412513416)) (node (lf 59929625469003) (lf 900814488574951468) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 103363488743436) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 900812295390167080) (lf 9731956875) (lf 9731956875)) (node (lf 32439284441139) (lf 1117005965339246616) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1008916274136809524) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956185273) (lf 8117450179329202356244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 13087146048) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 7822320292945868685340) (lf 31339638497305) (lf 31339638497305)) (node (lf 51132995575837) (lf 1117002666804314176) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018081) (lf 120958627840056) (lf 17249018081) (lf 17249018081))) (node (node (lf 1288047087359016974) (lf 7600815242275805528080) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 97926681115943859833552900) (lf 92366493450280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1117005965339525198) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 9003001997752602951730) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 120958627840056) (lf 1335431)) (node (lf 15100813469) (lf 79169937899536) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 8265096200508301541416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812294115631238) (lf 981891930814890000) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 129205167022219) (lf 954858784151683096) (lf 129205167022219) (lf 129205167022219)) (node (lf 130855776895118) (lf 8265123224305089069100) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 981891932693938220) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852171315) (lf 6420241642551826022428) (lf 7852171315) (lf 7852171315)) (node (lf 1098999269653364932) (lf 900819985864589366) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846332125) (lf 111061815083046) (lf 16846332125) (lf 16846332125))) (node (node (lf 14698111123) (lf 136352529055820) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 1116978477548830748) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 1117015860944044096) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 134153572876356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3260771) (lf 9002956967253887303740) (lf 172037)) (node (lf 1368103) (lf 1116971880478670864) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 94563100688428) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 9002812823478508863496) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 10939367448) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 1008906378532012056) (lf 59927477723149) (lf 59927477723149)) (node (lf 7584096333) (lf 9150539919346505515054) (lf 7584096333) (lf 7584096333)) (node (lf 8121147479) (lf 97866467393556) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 109964249595956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 900805692213329948) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360244374) (lf 927841586313281590) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058959936815292) (lf 107763548586026) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 783718701655769128) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 981894677446475848) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 134154512400466) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 134153572876356) (lf 10134560903)) (node (lf 3825541159) (lf 9150593946049359642640) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 8043618180232095678508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429720636300764741676) (lf 9003056017858387312648) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 89620667170844) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147563759878158) (lf 109958679560216) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 133605361361107) (lf 109955995140148) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 8560090972305744085012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558232961156) (lf 900827140340645946) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772813353) (lf 7822257242551085383708) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820175514) (lf 900822187572265018) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056431) (lf 115460666966066) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 702640710196887568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 819747498674798632) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 117655261069388) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 8560136024794692288562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926016521) (lf 107212047581200) (lf 127557442535506) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 900812289282998296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315497029) (lf 8043681230626878980140) (lf 7315497029) (lf 7315497029)) (node (lf 13577380161132323242088) (lf 120955675049996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 963862690173468712) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 1008923970718318616) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 117653516156980) (lf 64327135158293) (lf 64327135158293)) (node (lf 1121531563521933496) (lf 9002902902068126203924) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84626873552489231146975240) (lf 954873085252239432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 927827290380402716) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733455517) (lf 119852807848000) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 107764756545596) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 9150341744470226436112) (lf 1269911) (lf 1269911)) (node (lf 954873085387358340) (lf 7822320299542938452008) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 1008922872280514644) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 103366441533496) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 7453367412465659838520) (lf 155653)) (node (lf 2214830105) (lf 774698305845559312) (lf 2214830105) (lf 2214830105)) (node (lf 47834058006599) (lf 954855485617045544) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 89619861766160) (lf 134155183489116) (lf 92918464454791)) (node (lf 58827831877675) (lf 92366493253656) (lf 58827831877675) (lf 58827831877675)) (node (lf 59929625468997) (lf 963864884029259820) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 7231925394598193938444) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 94568939159596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 6346436651858344083484) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12544308438262509879316) (lf 954876376337989684) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255135803) (lf 9002956945263654748180) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345582600) (lf 1117002671837872200) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858475176) (lf 85769423781916) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832803997) (lf 1008919572671742016) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 120958896275516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3490135) (lf 7453367414664683094076) (lf 1335443)) (node (lf 1466531) (lf 1008885487811067920) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 981877085260431400) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 93467615510536) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 113254932578328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948877) (lf 7822239238048180518958) (lf 7583948877) (lf 7583948877)) (node (lf 13724904574675183108148) (lf 111060070252556) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570207763) (lf 95668450787374) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 7379472334386467536924) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 100063074844726) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985325) (lf 129753513033766) (lf 17248985325) (lf 17248985325))) (node (node (lf 1286173) (lf 1008922875703066708) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 7379472340983537303592) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 981894675969966152) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 129755660517446) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 9003002003250161090620) (lf 13221568645)) (node (lf 127005338443943) (lf 927820693310636048) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 1008900880973856812) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250187) (lf 8560136001704948105224) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217707533) (lf 123156241842200) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884109) (lf 109955995140120) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583899665) (lf 954863182198259764) (lf 7583899665) (lf 7583899665)) (node (lf 16712130803) (lf 111060607123476) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465157) (lf 116561319460916) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 981870486713958428) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374874) (lf 9150593966940080570422) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056891) (lf 120957688315946) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730843) (lf 774698303697911824) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 92364077432872) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 963883575726948428) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 127558113624156) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9003074065242245660740) (lf 11208417415)) (node (lf 7046897705) (lf 819740897712504856) (lf 7046897705) (lf 7046897705)) (node (lf 5167996997) (lf 927836086473326636) (lf 5167996997) (lf 5167996997)) (node (lf 7584211023) (lf 8117234002149041668108) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 1008895937198424092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 119852807847960) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 123151745286196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710125199416) (lf 103364025614356) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 109964249595968) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 954865383100809274) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 134152364916786) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615890572) (lf 6346436645261274316816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 837761897184313384) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1117015860944044108) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 9002902918560800620594) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 8707746009480191049784) (lf 1106053)) (node (lf 2214797329) (lf 8264916043329066860560) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 1116985074618302504) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 6567707497755597504520) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110510650499205) (lf 89619861864464) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218878664843) (lf 94562295316504) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 1116987273641558060) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 7453313345080875483148) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 94568939257900) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 7379454319987958022172) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319301) (lf 1008922871206674484) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056379) (lf 134150351650836) (lf 2056379) (lf 2056379))) (node (node (lf 3959644179) (lf 117658683621452) (lf 3959644179) (lf 3959644179)) (node (lf 16644513960) (lf 927827292662120476) (lf 16644513960) (lf 16644513960)) (node (lf 1585337444088905760) (lf 981901273039798336) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3244301) (lf 108864805060676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8707746011679214305340) (lf 872488965)) (node (lf 3557138437) (lf 7822239221555506102288) (lf 3557138437) (lf 3557138437)) (node (lf 4899528713) (lf 783720897457799212) (lf 4899528713) (lf 4899528713)) (node (lf 1117020816129196200) (lf 107761266884616) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624254603) (lf 95668450738200) (lf 13624254603) (lf 13624254603)) (node (lf 7315234859) (lf 7516618776) (lf 7315234859) (lf 7315234859)) (node (lf 5302198289) (lf 8265042160611307880494) (lf 5302198289) (lf 5302198289)) (node (lf 16443662549) (lf 120955675049996) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7895981168451274506268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295949585793046) (lf 8265042165009354391606) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17248919741) (lf 107763280150566) (lf 17248919741) (lf 17248919741))) (node (node (lf 51131384569869) (lf 1008923975214694486) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486385306) (lf 8264916056523206393896) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 7822347338732888768584) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 127556905664586) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3342701) (lf 8707773037675025088580) (lf 1105927)) (node (lf 127005875364007) (lf 1116971880478769168) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 819749697698054188) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 756694358065217564) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674252) (lf 123151745286168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 50033618231379) (lf 1116992771199516724) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 100066497396790) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 828762948696850582) (lf 819740898383806492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139083) (lf 927843783054721082) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 8707709972986590625834) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 79169937670160) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1008898681950601256) (lf 12684992669) (lf 12684992669)) (node (lf 860261) (lf 963886874261880908) (lf 860261) (lf 860261)) (node (lf 3457325) (lf 134155988795496) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3219847) (lf 129755660517446) (lf 1122313)) (node (lf 128105521160359) (lf 954848888546885656) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458688581) (lf 1008900880973955116) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 6936741460621285212172) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 819747502097350696) (lf 3154255887) (lf 3154255887)) (node (lf 130853629116558) (lf 954876376337989656) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929206034056095482002) (lf 927851479636181044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 7453367392674450538516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 123156241842240) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 1116978477548437532) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767885) (lf 954873077803057216) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657838145) (lf 111063023042616) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 756683906530738192) (lf 221207) (lf 221207)) (node (lf 97926681115943860034904130) (lf 954855485616947240) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 963883577471844430) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 127555295051826) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8117477220718175928376) (lf 1597573)) (node (lf 6509830161) (lf 819734300642934800) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 9150512894450206359592) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 81372987424776) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 900799099506311300) (lf 927831143100301328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649227) (lf 1008900880973791256) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 8265096202707324796972) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 103363488743436) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 927836092177694764) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094074931) (lf 8264898035527627112476) (lf 4094074931) (lf 4094074931)) (node (lf 121510330671253) (lf 123152819290164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 103365233573926) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 123158389325900) (lf 12550643867) (lf 12550643867)) (node (lf 11585104750433446281242) (lf 963856089681149980) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140752589652128) (lf 117655261069376) (lf 140752589652128) (lf 140752589652128)) (node (lf 3178773) (lf 120959433146436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8117477222917199183932) (lf 1409392645)) (node (lf 1315106069726691332) (lf 954842291477413904) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 57729259970569) (lf 837764092583641132) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 127552476479496) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 10939269144) (lf 13624369291) (lf 13624369291)) (node (lf 4094009357) (lf 100060658843672) (lf 4094009357) (lf 4094009357)) (node (lf 6510190665) (lf 7896161322331974303790) (lf 6510190665) (lf 6510190665)) (node (lf 16443547861) (lf 91269397528596) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 107214866432052) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 819740897712701468) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254360342726) (lf 100063074943030) (lf 135254360342726) (lf 135254360342726)) (node (lf 16443482301) (lf 97867943788586) (lf 16443482301) (lf 16443482301))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 7379481348182792060968) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 8265096218100487585864) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 120960372670546) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 120959433146436) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 8265096187314162008080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 837764093791649836) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144652) (lf 127552476479496) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 95117487743115) (lf 89620667072540) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 927851479636181016) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 954865381221548084) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 1008913531129298998) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986125593821334) (lf 7379535384781250838556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020867820241098) (lf 102262098100282) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105591) (lf 101167015591986) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 79172353589264) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664571351072) (lf 819747496258879528) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7852564549) (lf 1117009263874179148) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 9002839868166017318962) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 134153975529546) (lf 22541666164741)) (node (lf 127555698237606) (lf 92362466721816) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458688525) (lf 7600959372857044434988) (lf 51132458688525) (lf 51132458688525)) (node (lf 1076488969238724782) (lf 107761535320076) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731956871) (lf 900827139132686376) (lf 9731956871) (lf 9731956871)) (node (lf 63225878437907) (lf 1008922871206674456) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995624981) (lf 109958679560244) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284712) (lf 8707745989688981749780) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 136350381572160) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 8043681221830785957916) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 113254932774976) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 7822176171160722800656) (lf 1319067) (lf 1319067)) (node (lf 125908377215173) (lf 1116985074618204200) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 963886876006727764) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 7231970454783723536440) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 127555697705016) (lf 1597575)) (node (lf 15100813457) (lf 927820693310439440) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 954855487496159272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 6936723444023752441864) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294115631236) (lf 1008895936393117712) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 6862972516324592599178) (lf 100059182432280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130855776862350) (lf 981879284283686956) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528305913909) (lf 8117450174931155845132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662154376) (lf 1008900885470511148) (lf 87970662154376) (lf 87970662154376)) (node (lf 64324987412501) (lf 774704901304713244) (lf 64324987412501) (lf 64324987412501)) (node (lf 990909030104334484) (lf 100060658925622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846332093) (lf 115459861659686) (lf 16846332093) (lf 16846332093))) (node (node (lf 12550627467) (lf 1008919577168183374) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 774711498374479912) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 136347495825472) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 111063962566726) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 120958896275516) (lf 4630683653)) (node (lf 30239724216359) (lf 900799095412162576) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 927836086473228332) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 13086851096) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059404) (lf 100063074762776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510190609) (lf 100059853537332) (lf 6510190609) (lf 6510190609)) (node (lf 8121147447) (lf 101165002326036) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 10939367476) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 85767007666204) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 9150512902146787754038) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058959936684220) (lf 108863060230186) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 103914386186389) (lf 136350381572208) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064438813) (lf 819747494782468136) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1008916275210747976) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1802332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 8707854102468317904964) (lf 11208302727)) (node (lf 2751782921) (lf 1116971880479064080) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 8264979109117012951084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726061) (lf 81373255860236) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 900827138327379996) (lf 95118293082253) (lf 95118293082253)) (node (lf 1360147563759845390) (lf 1117002666804314136) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 120410819158163) (lf 5100798004) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259515496) (lf 9002812830075578630164) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954848892909928580) (lf 102265520750650) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 8264979100320919928860) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 954865381221695546) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023663) (lf 1458226) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 9150404808059149271080) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1117010363385823308) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 9002857882564526833714) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 734172510832263184) (lf 134154512400466) (lf 40134926082057)) (node (lf 127555698237576) (lf 92364077334552) (lf 127555698237576) (lf 127555698237576)) (node (lf 5167947789) (lf 8265042159511796252716) (lf 5167947789) (lf 5167947789)) (node (lf 1990771) (lf 127552744914956) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 1008898686447255592) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 117655261069336) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 119852807847988) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315186360) (lf 111060607123476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330320810210796666888) (lf 963880284506996808) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 954848888547278876) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 123151745384512) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 108864268189756) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 774698304234946576) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 8265042157312772997160) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1117009263874408532) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8117414170323392626744) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 107764488110136) (lf 90119)) (node (lf 2214830097) (lf 7600833256674315042832) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 963862685006004264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 7231754255613330292744) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110510650499207) (lf 107212047810576) (lf 134156257230956) (lf 110510650499207)) (node (lf 10994736874783114616842) (lf 1116985074618007576) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51132458639373) (lf 981879282807177260) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 7453286323483111211020) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 107213926858796) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 756690502795198492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 1008919572671742004) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056435) (lf 120956211920916) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 116559171977292) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 1116978477548535836) (lf 16644513974) (lf 16644513974)) (node (lf 1008927827197329564) (lf 113257214492736) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293449) (lf 127555966140476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3539287) (lf 7748515319844572790844) (lf 1597587)) (node (lf 3557138473) (lf 79172353818640) (lf 3557138473) (lf 3557138473)) (node (lf 57729259987013) (lf 1008898683024703528) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425576) (lf 97865662087176) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9597722763) (lf 107212852920344) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 116553870114840) (lf 1417261) (lf 1417261)) (node (lf 5302231057) (lf 954858784151830574) (lf 5302231057) (lf 5302231057)) (node (lf 13724918087123332661300) (lf 8117477196528920117260) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 5570453523) (lf 5570453523)) (node (lf 4094074901) (lf 774704902915325980) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 1116992771199598646) (lf 1761367) (lf 1761367)) (node (lf 17248985309) (lf 134151559610406) (lf 17248985309) (lf 17248985309))) (node (node (lf 33537050976269) (lf 1008922877850550356) (lf 33537050976269) (lf 33537050976269)) (node (lf 846779546229620890) (lf 7600833269868454576168) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 1008916274136842312) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 134153707094086) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 108864805060676) (lf 10000375941)) (node (lf 100616656707719) (lf 954842291477512208) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556839325832) (lf 94565516607532) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250155) (lf 7305793433487435923464) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217805837) (lf 123158389325848) (lf 42334217805837) (lf 42334217805837)) (node (lf 103365704237196) (lf 5100797976) (lf 103365704237196) (lf 103365704237196)) (node (lf 7584096273) (lf 963870381587218484) (lf 7584096273) (lf 7584096273)) (node (lf 16712130791) (lf 115458653700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 123156241842228) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1008892084880834588) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191309338) (lf 1116992771199991862) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056887) (lf 127554758180906) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 79168327057424) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399599773) (lf 927833887449972776) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315726437) (lf 1008919572671742028) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 129757136912476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 115462009143366) (lf 13355901063)) (node (lf 7046766601) (lf 85766202163224) (lf 7046766601) (lf 7046766601)) (node (lf 6241755211) (lf 954857684640202796) (lf 6241755211) (lf 6241755211)) (node (lf 7584210991) (lf 8707529812508821061644) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523466) (lf 89620667564060) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 96218677297294) (lf 123151745384472) (lf 96218677297294) (lf 96218677297294)) (node (lf 8043744303020015894674) (lf 7516717108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 8117414150532183326740) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691192343) (lf 10939367488) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 954848888547180572) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 9150566947541339553850) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 103366441533496) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 756683905725431824) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 900812289283194920) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 136347495825484) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440955) (lf 111062620389426) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 108863999754296) (lf 1138821)) (node (lf 4362346521) (lf 774698308261478416) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 7822347321140702724136) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807456308923179341512744) (lf 6789068426640514777096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261111941) (lf 107212047908880) (lf 110512261111941) (lf 110512261111941)) (node (lf 129204361732267) (lf 900814488306286616) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 8265069181109560524844) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 94568939356204) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639475) (lf 756690504405811228) (lf 3825639475) (lf 3825639475)) (node (lf 117112149942421) (lf 116555749425204) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 117660831105100) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 17181712604) (lf 1008922871206674496) (lf 17181712604) (lf 17181712604)) (node (lf 3293453) (lf 111063828348996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 9002893916859104002108) (lf 1409359877)) (node (lf 6778429485) (lf 9150404794865009737744) (lf 6778429485) (lf 6778429485)) (node (lf 57729259986953) (lf 783720898263105580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020815994978472) (lf 111059801817096) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11476787339) (lf 10939170840) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 136347495333912) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096335) (lf 900815590502498350) (lf 7584096335) (lf 7584096335)) (node (lf 16712114405) (lf 129751768203276) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 95668451278894) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 900819988549009462) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248788669) (lf 108862791794726) (lf 17248788669) (lf 17248788669))) (node (node (lf 85835946946058649289785356) (lf 1008923977362178134) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126002723126591642) (lf 774711502401011752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 8265069196502723313736) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 129755928952906) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 115461874925636) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 7822347307946563190800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979639883) (lf 9150404810258172526636) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722662989) (lf 8560181037701221892104) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000834017453136196747268) (lf 774708756574732316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062952877763674252) (lf 7516717080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 63228026216531) (lf 102258876825652) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 900827140072210486) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107986675685277862) (lf 819740899189112860) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 954865381221597242) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 107763548586026) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 927820693310210064) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916332482716) (lf 92366493351976) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852630117) (lf 981901273039798348) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 134153707094086) (lf 13745036271623)) (node (lf 128104447402121) (lf 1008892084880637976) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 94565516705836) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 97865930522636) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 837761900606865448) (lf 5301739535) (lf 5301739535)) (node (lf 1071952929991475342) (lf 1008919572671741976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 954873077803057204) (lf 1744981) (lf 1744981)) (node (lf 141303956283577) (lf 7748515297854340235284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 123158389325888) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 900805692481929244) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555767837) (lf 1008916274136809536) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105593) (lf 115461069619256) (lf 2105593) (lf 2105593))) (node (node (lf 221199) (lf 7379454313390888255504) (lf 221199) (lf 221199)) (node (lf 97926681079912863791333380) (lf 981877083783823400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1008919573745631310) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 129754318340146) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 8707773031077955321912) (lf 1138823)) (node (lf 6510092321) (lf 79169132593168) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 7896161319033439420456) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835915977) (lf 9002677715489687502856) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454313395251101828) (lf 954852740864573456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167055019) (lf 94565516541976) (lf 129205167055019) (lf 129205167055019)) (node (lf 130855776895174) (lf 954857686519414828) (lf 130855776895174) (lf 130855776895174)) (node (lf 16309182643) (lf 8707709956493916209164) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724123619464) (lf 954870334929666092) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538661834773) (lf 756690506821730332) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 1117015860944044084) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 107763280150566) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 10939662412) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446215706) (lf 8265123215508996046876) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17181712544) (lf 119854284357696) (lf 17181712544) (lf 17181712544)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3162467) (lf 8707773033276978577468) (lf 106501)) (node (lf 1315106070263562244) (lf 1008885487811166224) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 7047028745) (lf 94562295382060) (lf 7047028745) (lf 7047028745)) (node (lf 7181262891) (lf 129751499767816) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 13086752792) (lf 13624500363) (lf 13624500363)) (node (lf 7315365933) (lf 927841584031383576) (lf 7315365933) (lf 7315365933)) (node (lf 7583932489) (lf 8265096203806836424750) (lf 7583932489) (lf 7583932489)) (node (lf 1117027414004498644) (lf 91269397528596) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 10939269172) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 837755296490618908) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 118211594469526) (lf 1116992771199696950) (lf 118211594469526) (lf 118211594469526)) (node (lf 15906611389) (lf 101166478721066) (lf 15906611389) (lf 15906611389))) (node (node (lf 85837127663780156267462668) (lf 123156241973344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 7822203205952626606120) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 954873079682203720) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 127557442535506) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 127556503011396) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 954842293356625936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 7600896322462261133356) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144620) (lf 129751499767816) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293049483) (lf 107212853116956) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 954873077803057176) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092925651) (lf 1008908577555300404) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150697582724241866934) (lf 7305712375291212873748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 100066497790006) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 837755297698627612) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 7822320309438543102010) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105583) (lf 103366038880306) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1116971880478343184) (lf 121508719730837) (lf 121508719730837)) (node (lf 1441222253865304096) (lf 7600878305864728363048) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 958565) (lf 981902372551442508) (lf 958565) (lf 958565)) (node (lf 3162419) (lf 103366038880306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 8707854105766852788298) (lf 22541666230281)) (node (lf 127554691580040) (lf 819747494782369816) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710733) (lf 7822320301741961707564) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211049) (lf 111060070252556) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745239183) (lf 92369916100648) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158069854226) (lf 116555749425176) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327135158341) (lf 113254932774964) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360888) (lf 9002893894868871446548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 963870385950048390) (lf 136352529055808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 8265042150715703230492) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890977949) (lf 116553870311488) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 8264898028930557345808) (lf 1319063) (lf 1319063)) (node (lf 117111478853765) (lf 900812289551695912) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8265123246295321624660) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 7453331383668640809016) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 129754720993336) (lf 1204363)) (node (lf 123156108116112) (lf 954842291477315600) (lf 123156108116112) (lf 123156108116112)) (node (lf 8486466154191170060422) (lf 9150539916047970631720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 91268592222216) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 4295393304) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071970524325265550) (lf 1008900882047959084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724918087124272316500) (lf 8560172032700990390284) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1204243) (lf 1204243)) (node (lf 4094107701) (lf 6715389547731715719196) (lf 4094107701) (lf 4094107701)) (node (lf 1098999269653364884) (lf 927841584031465526) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846266589) (lf 1359910) (lf 16846266589) (lf 16846266589))) (node (node (lf 14698111115) (lf 113260637323342) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 6715389554328785485864) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 927851479636213832) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 1622086) (lf 3408153) (lf 3408153)))) (node (node (node (lf 565253) (lf 3342691) (lf 127555966140476) (lf 565253)) (node (lf 10847144912192706764806) (lf 7822320286348798918672) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128106595131529) (lf 954857684640104492) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 8560117987306438590472) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 113262784528408) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059277) (lf 1116992771199516696) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583932433) (lf 900819985864507444) (lf 7583932433) (lf 7583932433)) (node (lf 7986896983) (lf 103364025614356) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 13086851124) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669491) (lf 927827290380206108) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 954863184077553718) (lf 1794139) (lf 1794139)) (node (lf 1153058959399813308) (lf 111062083518506) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 121506572230805) (lf 136352529055856) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977645) (lf 837761893560385576) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990819) (lf 9150593976835685220424) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1900648) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 9003002007648207601732) (lf 13355786375)) (node (lf 7046766631) (lf 756690501989793816) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 837764096207568940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 89620667269148) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 113254932774936) (lf 96218744414351) (lf 96218744414351)) (node (lf 133604958691475) (lf 116553870213172) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259515448) (lf 6936804515414115024916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747780) (lf 1008908582051905594) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136309) (lf 837755300114546716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 963872580610654266) (lf 1810525) (lf 1810525)) (node (lf 140754267586798) (lf 120958225186866) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 8117414157133615939732) (lf 702640711002193936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 837761893963087912) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1008926169741606988) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 7453367409167124955186) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 756694357259911184) (lf 9003002015344788996178) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 927833887449874456) (lf 1400875) (lf 1400875)) (node (lf 7315628109) (lf 900814490990870572) (lf 7315628109) (lf 7315628109)) (node (lf 7852679251) (lf 129751768203276) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 92369916395560) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 123152819290136) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 123151745384500) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410180968632) (lf 8707773011286746021908) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10330428900450345598996) (lf 981894683016511560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 963856087936237596) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 7516815424) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 111063291478076) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 6862963493724590800912) (lf 1237135) (lf 1237135)) (node (lf 8412670170696942895236) (lf 900812291967615016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1008923971792142422) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8707709980683172020280) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p38707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc8d9c1890365414627d9050a363067c0798200a337085c8cd51af831e1c142668544a35b1c341d451ab852e0ea28d4c04507fd18ae2fb862aa34f20c4431c86510c54696105856f0b19468e8d191a514f20d9453b51a586fa0dac5e851a386fe0da41bd8ab0a34303740f14d979b2236542668d96a33f17dc313517780ba010c049507f823a1fea82fcf0f20be13e483f4bdd8eaa1d6439c414b87ba00f40a5917707e113a634b84e8957f2f7455f519d87d60f94290503b8da2104429d502f9dd640ec27c902e9f773e6c76884f91f7513a609c84e8a3371db42c6912d07ad46661f486490b85349e2d9801d04a92f76693837906c62f72693cbf506ce349a55fcabf150e0d845685197825e13aa8cac015003a024a8c9d18d231d464600c8092a31f017412a518d8bfe17ec3af518b85160ea28c4c3eb025e13a28c3c70d075546161f584e8a3072acc1b08ac4908f211c3c3c82d0f0d460611085f704a145fe07682dca2fb1c341d6517b832a078285cc649016e0a8a82bc21901ba0462158ce6b1ce60ac473f4eb38b961842754c2e91d4319c433685c28513027c1444e9d9d3a415c21790468f8f0acc3e34e9d886a10a48354ce99d1e05e47314ccd999a33a474e846f1d6533a66668ce908da3a82753c4350b960fc2674c473199b3aa475384851d312abe85c8aaf19d232f41be8ccc99d30d8c1b58ce8955f42e45578a9d06ca2a7a8bcc7590ea61bf282ec47508e241723e3c4890ba218d41ee809f00720a243e383f2900720b44014799905a1e628bbc8050f371fac3cd50c18c0243028bac147036545ce2ed85f7229145c607c849aa2df199c07682da8e87037406b874300c200a28b6c3dd08f617441f7516b90261ed28b4c11d0f29459e8a4876f0ebd459610e91448faf1bac379875e850f0294143411d90d61f5a08bc11d03f2045a8b1c0f9022941962eb85d320c9458635485c2a2bf04e427647838f061ff28aec03307dd456e1f38063020610828acc33b2181455e01490c705fe0d428aac0ad08b9454e0cb819308b945468648029032208028a7c4c7095e29123e7c8730f9d453612e8eb4a29720bc3d3c86f0f4d452638487070b85451e2b28c86a28b03dc08d40eb8c8219d2073c0e7001e03aa129c22104a5450e056845ea183088486051418c8a117c22d80210e1e170a89fc5dd0de2189a89ec70b0afa1cfa89dc18b0a8d436608190d8a27302b423051378e1e136c2ac51358afa0f343a051338bb644c631e8660a25f03dc08b512d8fea20ce41a8832a257085c1ec5129808e210401451278e0a063c1ca512580960ff2891c6170de94486358873ca23f1a5c09c830683cb1a1c2e186c70d6d078e0f181f503c944761bc83671a39446e2e68236a233097488bc235222b01fc436c7b70f0721b43c15113808e0552888c12d0dff011c0e981548df71bfc3aa86faa21f212c3dc479d903e21cc3ce510d84ce08d2016c02d0906042c065510b8eee1fea884c037057208e2883c39f040144163ff884b90be212a880c1cd022203823e3d1010f8d1df63be88590d49440e36a817506a12046408910190d61fea87fc017001e025287ec023001e0ff287dc6950e2e0c2287cc4fb024a053287bc5d7065608e287ac6d502ea14e23cbc14d0f76213c3cb50f3902221ac3c550f18dce1bb43af50ef80920ff2876c6e321d71e8c41a8866a1d3059c35e83390dc61f74439886082bf1c2c2ac415982be00440ac409d8156038204dc09d001a026a870c3e921c1439e2fb826d0682019412a50e590820552871c63308e6196a870c649016e117a86fc715075143762cf860ea1b7001486a4841825604a410047c190821f0286cc6730935435e0ea81d30e814246339849e8e8706ec0e380d7040204a484847418e821d4c3a150918442038c01481bb038e4242858c2252161435634082f6901b20b4406480790d620423bbc777100d434e403884190d62102866c3e52199204e43587c69013202440950d188e63e52867c7570eb61cea40dc77d1035210e2f584068ef71dec42148098ef620223e1c86d0f8543362f285190801432e43587c0a19305bc0b98028a18f05c40b68028a18b1c2c861c1970ab143060348254a17f04b418350bd810a022c01450bb851a0baa85cd0b921760ddc1af8ab0a17742e4693835d15a142e61b8835906de2afa85bce6b05723d2285ac22105be0a726a8c2b91d01316e6a883bf0766316c62e856118b1354685a8d51077231ac2b08c6c9aa3354c2b08d50a16b319c859c3b91a9d42c6096868d060d42be0fb81fb03c142b60c9819708c142ae855901709124012855c47708e2403284fc1950326427a854c1f903fa0782853c33b070d400611085b105fa095a7eacfd520020c8c1878fdca14b1d4c14883ac9fab0c7c7ea509d863e4272851c31b1ead42862a08990a0033f54800509f825a00a42de83089fab0ca418a8fd4a13b0ca47bc50019fa20c6c800509b9ec619e47b05095a12a36bc84b90999b4e131c51e5097898212ac6e35095a12a378c52584c31b51425684a8a439b7a12f45215095896a12e42508a5091970dbc1b888ca9b5f12dc25d84a51b5d424e030909180ca0802847c04908014236023815c9c0700c401d80371c050aee15d82b11cd5420e8468eaf090e420a846c489090a3ab2845c21707a9) (q (ReplayFast.packedGroup 6 0x349c8e852a580320552951c19b04014a863aa875725391fa63d587e8a53f1f943e8409d808e02722a2c18b0a894a6e12082e905ce1d7494d529d84820bb494dc1ff06a54a6626a90f4831b06341ca51d18206474294bc77b0ff904560f190a903c20454021808724d14a5602491caa5271c5414983aca523010c8ae8028a51f410c772850320514a368ae80929a33087492d4a299452346268bc1fd0235340e02283fa945328a468184bb2506345a945c7a10fe20f62944c649093528a65148d03097e3462943c40f09314a16096815aa50708743b88596a503169c2db86b6a4df0a44937527f8e120a8a93ec5a7227149ee1eb81b524f31eac3fa5277a46a0fc293ac1f90b2d49ce3ad9218a4e3092c937c2fb005149b60c88193217949ae145917ca4d306440c98028a4cf059c0c15265868e0c1a931c19522f949863aa8352a4bf06440a881dea4bb1d543ac873e909b1e444264e779cf639d42368e76a4b71dc42c9525985023ce292bc4711f314956366875ea4a71c441d592518d221d7a334c66905b5493e308924d8ef61eda067c039019d492e925848708ea3e3a925cf9508e23eaa924c6470549491e38a83aca48b1c2c2ba873ea48706241db81b4a4831d6c1d6523f8c7e0a7a91ec21b0ee2160c2c9523b8ef6212291cc04907f548de17382ed0cda0a8a91ac7bf100948ce2ba8592a463022c06d8116a45f0f54916d1df030548ae8638352a453024408b52278e2e1572912c2c5022d488e06d80d500514886361816b0a59487e02380e2a43b03d408d521b81ee486614582eaa42f03e408d5215831e1c141cb4547831e151a909c2a50595484607b9056a41f0174129520d8bee094a905c5e307f148260b48182a40f065c2ad52058c02107a901c1fd022948063998524a3ff443c32d51fd83421c5c2ad51fb881612628fcc75d0a7547de10491f58ed60f5a8f9c7930fe947c607b82eaa3df160c8ee51ed8eda0f5a8a5d14b036947ae02c8092a3d302b407451e788f639d28f2c70b0ab521563fb8854a3c708742c951e1843a165a8efc7a30fe9477610d8592a3ab457404b51d18ce60baa8c1c66905b93eee8c18fbaa347177c1fc5193903620028b9c7f5106646fa8b0c16902fd457602c805b04011dfe3bf87b0a28317d4891c5db0c4d20f60f9883ca243005c04951198baa4742880c5db233d43de205853aa1d304e434b8308a13f003400c815ca0bb02ec08b4743808e1d0a753c5e122c12afe11091d490ef08848c9487580624462439c7650b1921c61b590e890df089484f486b88ee4172432c0331d4d217e8d18abe90b308848b9485387ba4572143c637050d210e1ef884290a300ec87b483580824402416c3e9228120ae36391228ff31dbc890440987be1022228c3e108a10fbe1ee83ee87db0f741f643f387ba0fca268c3e309a1101e1ef84068fef1fe43fb47a58ff21e920f9c83503e51eae41a87aa8fd720d44154793906a1e4a3d1c8350f45002e3f5800a8f7f1fac3df47918fd61e423c4c7eb0f111f663f587d88eff20b43bf478f905a1e3a427c85310a11f4e42987d28f9b214c3e6481d90ca2072411c865104520a643788288fcb21bc3f247db90de1f6a3e5c86f0f9520ee439883a8f0321cc3c0481f90e6207a3f1c8730fc51f7643987dc907f213c42c481790be205a40ac85f10291e3642f878c906f21ac41b477590d61dd240cc86b10311d4643b8750907b21d43a8483b90e21d422d1c83b0b4520e641c85a2906f20dc2d147b3907e168a3d8c83d0b4507ce3d981f28f5b1ec40f947818f5a07ca005c78100151dfe3bf800a8ef31de400547758eea002a8edc04b0a2a100284bc4b7212d114e1f0845289a70f8c26951cb87ca472a8dfc217237d46a61f291a8a31f08848c7508f87ca423a8ccc2232331465e1f59196a2b318048ac512b8eda44aa8a9c3e922a545561f49154a2bf1a5c8af513987d244e2884c5d3221143ee11290faa2870fa48a1512587ca4492877c3e521dd43162be90c4853b088c14e42a184460a8214fc223053d471e1f4908e87ff0f941ff43fd87ca0ff21fdc3e507f510061f2840087f30f941fc446387d2118a22ec3e908b9116e1f4845aa17f089485f44e587d6139212ac22104a90946110825084af088412b42a384460a8a85ac0af21690c0e1128302860f089418344ed87d613b2273c3eb09cd093e110824e883f0f9c20f430b844a0c2a182c22506090c261128308854b088c152442187ce108220ec3e7083910661f3841888370f9c20d445f87d2117a230c3e908c113ae1f584eaa15b0fa485650b987ce471a693c223217117062e08d26a23f089488f50e78442439a866c04b21994766021919102a945a609182f722d205328ebc11b00c2094a3d0c8650f41475612782550bf60baa3d7c7af03e51f1643287c4904b20d441247df90ca1f7a8e9c0610401474635191cf87e24736401885aa397178c20051c9833e057a172c75f05ca08028e3c0690c0210828e2c0ff01f600a28e1d14b23490fc61ee83f0a38316cc00e8252a37f1db42c651bd8afe164a8a7c4bb229d069e7658f85034e39ea852c19d214946ee1db91b6a307460c27d84f71de1460e7808503209d2f4e8dd918314f60d8c5e9518386f2460a8ddcac51a360d9c5f344e987d613a28dcc3c3236f15bc8cd51b58412) (ReplayFast.packedGroup 6 0x4c0e1108274a40b01a49025301a6064c045b8541fa52e183a901c1f52405400619d9001060d50762fb93faa8371cdc28f53c5814211d49e24e0d86360cac70645a18b42134a9bac0a10c664dd2a0cc5f50839505e1cc833b060550563858554a1f315046e7485ba1f21e663cc885b0d49504e31f8660a82316c412a540f8c7a117aa06c2a1281716bc12954098c921182a03c5c7277e50169268234a807120c33c8658a8030f3416853ff814211dc065402d8f1e00b29fed1ff04694e36319867927194fd61cc83089087028431993f4901717ac2178055080d0ace269880b10850a2631a82b305114fee19d8254a7f317b496253f18cfe4fc411b53f78bd610bc30847c3886e19e430747798f861de29fac47708a14fce19d8306a7e31df43dd52f58daa4bd29f7c4190842017c22453ed807e08e2964c3cb2591381e01b80311c0d4fae148819d074d4fa6023815d27cf007c0745193a3260fca9f2c7c30f6d4f8e00f80e4a4f7175c340823705ee04743da477f8f021fb2142c20924f50a0e14182850efd4f86093868509a54f7e23786330cb54f763b386df27b70f643ecc7f710d11ece17c87d90f654f663b383d8a7af18d432c53d5802e03929e9c04126f14f46008801f01c54f3e2ed8624a79b007c18153cb8cfe1a929e4c5b706094f1e15c8234a78b150422953c384664f068878658a77f17ac33c842b0c1d4ef603f88470c1d4eee2f5860e9013202422853b98d1646129dbc51902b54ed611b923507dd4ece0e980e8a763346c1b58d72a75f16dc15253ad80660fc43c1807ea7570b44163863f05494ea61b5837d18914df614f937d05394e9e0b4907721d743ac0bf53a58c7a450a99fd33f17794e7601f939d046d4e8e02a8080a64700ec0bc826326454e862d88250a73f003400c815aa73b1edc9a8c77b26a14e6e93b8236a7330c1418185b1272f006412b539581560a929c9c1d905914e4604f80caa71f192405b82a4a71b11a432c538b8c6a20da9c4caeb270b4e1469b5387802210029c2c36306d63602405c81b1015493e2e6924f223521b64368234a70727241b289caa7031a1441b537f8c0201a412b532582f24c929bec5af002e095a9bdc63d2271438e2e98239221e438a9bcc09526ef005c07153758f6a1ef43dc88070f1e212c22880cb096619629b9d27903654dc62ef91daa6df152489c536d80be107a9b5c5e50a26423a9b4c04507f94d9e2ef908e8caf212c32b53658f1a032a627cc7106c6313a9b1c68d06094d8628b81d502b14d7e00f815a8f1b1e343dc535d8c460e1a9adc5dd0d6d4d660ea908ca6af178c9a1535581560a72204c42f0bd6015420453538bca46a29a8c4270bd63aca9a7c5f5083d1346342812709a14d360218511269704bc0ad4cbf997e2a841b18cdaa69308e4351883f0f754d1e022843f07f94d162f29343808a10029a0c68b232d4cfe99f836106ce2a7a99fca7506c62f0299ec05d049d1f763ee87eca67748d411a53398b62107429e533784460884174453d89c214f2928c69524a142ee01491c521754cd601d8230a667030c10381b4a6631794877532f8d5a1ad4750532d85d60bb414782450b854cae3ab8596a653165c0fc849aa64f1aec0b4852ca64b00c413185d706464c8e040932190da08da98fc1a10e2e156298ec76f26371ac437c53198ee61be298bc0f301ea00a22c0c581262b1dcc8ee51f3a3e60f62989c3c922f94c46369835486731b0c0b58338a61f05a435d852aa61b1efc3d9530b8bb20fc2984ce2904ce3dd2983d0c90a754c1603e8e30a25302ac1119128a60713042548b8ca60312bc5bc52ff8416062c2b2914ba296163297ec36b02ce1af419c52fb857239f297cc2b91ce14bde7e082b91cf14bd60ba853ca5e708440c150778d761b7a825cccd10d6412c2449076826704dc0998200a4af41cc92b8eaea5e3003400b80e8a5df041c07352ed843616042c852eb832a0802974c19507594b8e03c9266a4cb40049325289854219ac9444dbfa47a36fc97192e91be212946f252e9a5c64b9e25d84af1b954b8e91e8df39be638026dfd23d1b7e4b8c52d52e58ce6040c24e52e3a47a086407c811b0122297234fd1cd0d3d4b8673982ab1e714b7e21d843904ed4aa60b592a8a5bb10ec21c827ca5b74acc7ea52d9872e4b5c1eb51ed85020ed4382818f23da0e5c96bc7e50fdd29766f38a5d1bc94b5605587cc9b7f48f452d821901f236fc6e0c09102351f3631f82a08f93199c1da8281057a1f243e687cf0fe60b6c0f591f49b7f370470084b71b7d370652e84b51b81498e1e59262a5a7085c8f645478e0a151a967c281076a0af43e487cd0f9e1fcc16d874907ad37ce6f384a31be5297625d84c11b55296e9678a5b14ba12ec52652d1832a461a967d2cf097a131c6f352cf9c0212fc6f252cd8a321ada965c68d0d6d4b262c1821b22f545be109916f0ed61f3c3f683d8a53f062c2b491748c5f1c1494f462d8c5a1694317526b832a49aa963c04101c14af695e819b06054b16029823ea55719cc95552c383fe0d52960c07903054af688f92bd06094afe18d8e38a57b1a542ac52bb8086025295cc16d06994ade1799126a56b0bcc1ca52b3825a0c0a958c1750a754abe8e282eca55b0fac1f48556a557040c176529f850245bc94f8396a5531b0c19b52a7a1b2))) (q (ReplayFast.packedGroup 6 0x1e8c0c0c18503d20602aacc1ed03652eae8938baaaaaf0cac2819436aaab42e48ad82e6aaa7107407f82e6a52f54ec034867329613ace759929707d955466848a2709623452aa7c199217955365578f70a7071d9c9174a2f945e4e0c1b58377142928be5178a2906ba275a6a3cd471452332c1b58aac9a8f351c1bb835f1579351e6a3835d1605552e4fc89f32a9312bc4fb554786de2f3aa9ecc132a7a309aaa2c06504a954a62ee952897b72a145f9836317b548be107922eaa4b02a4a925543815a0392aa0d0e906a9361e6bf8d990946361aa9fc1a1075d54f62518c0aaa7701a412955399b0e12a46cc552180ca5482a8ac04901d14b8e3ad87570eba439c17250ed8d7a43b497152fd81f6545252cc767041e4bf2529ca5314b2128c5255537841e54d61ea87d90dc5543e3ad87572a1d54ce34e81431e190e7e0fe839f05cd54c61cd8308a98f1e843ef8863298e05fc18e86deaa5f1d5c3ae86fcaa5b003c00b8098aa57017402d8354aa531be4316552786de2e8aa92c1c101c1548e006951caa430d0412a551f8eae1d7437a8386aa3b02a40e080e8a5fb4bf43ee83d4aa370d94545439f873e02cc91b55198fee0f52a8bc1d702b1545605582e6aa2707642924405880a14b2a88c17f03da06ba8dfc1d302b144b60ff8112a11746fc896908a908f211c03f550f8afe1ce2a86c0532759542e0ec80e6aa131d5c3ae86f4aa0f30dc1bb8a8caa0b0df454840d182862caa066c6bd0dc5000e068800301991e0e0198782aa0710f402f941890a712c4648478380fe1e0c429550181ee0b9aa7ed4fd2a020dc41b78b02aa0328a4a7fc37d155953f66ce8ce706ee2b3aa7dc2e10ce931c66388a2906de2a62a7cc0f729ef086408d54f596620f0463754f381560392a78c33d29df04c418354ed875a4ba40ce80e8a9d7010407254e98432076aa73c05f08395396218916ca83f507c1f754e38432044a86ac12321a95386170829ea9bf16a42d2833b27f60064185474384421d0a3d9c3e30f654f0e2e993c2a6eb11a49ba50bba66e42ea996cea1265949c61129270a99f190423051578b7a455aa3ec6cd299d1f0e01b947c8b8f171c3e1527b863649eaa01c5c728054e762e5939ca6470c84991526580ca499297dd2fb1f954b8e10692e2a96b17c4a5a54378bb250daa45c56529154f1e01b93c6a87300e4a1c53bf8b8e4efa9efc5d127bd4e362e3938ca9bb1764a6e4fe582e23f929fcc3c323ed4436018910ca4d709849fc4e07807e381a29ec6cd0a7946f61e4926aa3571c548d548658ee246f21eec3dd10c9422e3b6908aa5ab0b0c96a53418a224d02a6ec03f07dd536e0fa81fd023153660ca83aea9af01248f4485b89f6216aa6acc0309623022a69c54908c1534691b829ca99f16fc2de90c90052104c29d54cd9082057208ac21902294ac636a92b0a99717c42f9875ea68f177c9a354c98bbe43baa63c6bd066d5316145924aa98702ac05382eaa983086c2c854bf80fa0d9c97954bd80ce106aa5dd4bb086610b482354bb9c9a109472454b983f607dc0ee5339803205bc99c54b78c82118aa5ac6390bb6170aa59c271013552c62fc841ca95f018c10054ada95a130c26084b5149552b6a568a59096e2922a56c4c50972378a7f2c24706a53a76718810b1cf1393e19383151db1392e10c80f50401391e74e8e471c9e10ac7254e479d3a393c7234efb82461e5a76bced706360c6477d4ed79dae0cac7f24e4f8862109472754aba4a20c22a54c0f90401529e107817ea94b08841f386012291528e1048213041e2702a50c56f1e0d527ea4f94a119be04fc56554a1828e050454f549f94ce2ce40a18b66a93b13342b48f02a9370ecc1db8b46a933192405b857d08c1525e33585c2a92b02d42a78460a86f00fca1b549381560a8aa48c7570eb61ce2a47c76f0de9522e0c5948aa91b082c0d9548b841606d2921c209248552261b283631601521e3b29076a90b11a42478dc890b700ec195885aa9070b0c07254818d1613b2a3fc68d27e51e5e01d8797046d51f615c9406a8f7303c60d84af183945ae09f8bcc90c341dc40fc81f10c1295e6f58dfb0962295a2d0c5410b424f12143c85122d60a1aa3cc28b262551de2528c10901b20343de54758bca423aa39c84b0ca951c6135918ea73700fc9cd546f81560a82407c789101d43e6278846d21f151b619d8304a8d7178c877538b8b8e4e2aa34c307075d519e1b7946582fe518e8ef83d48f67049c34287b2a8c3007c0ae545f803e0552a2ec33b049d21d60298874a8b7075ca2cc12d02a9515e24793a2a8ab201c4215453808646440ad510d8b9a4432a28c5cd0469513e31f82a2a89b18dc41b5173842e1db48b983d8a897172c21a82670c215126021826b288f017404c54458096472aa21c54127c15106346943f825a0c22a1ec33b21614fb62ec93eca7eb1a349fa53a380ae17bc203485b8cfe216a9c3c5a9270d4c8699093a290031df44004cfd99fe2cf42b28cfca877178c8ed543988e20fcaa1bc3f3246a4fb2a1ac68d061150ce25184af15d150c656f84bb15e150be1cc83cea85b00fc99d83f2a8570d541c3466981e219a21e9c76b07a5020e4368082a8530cbc1c45427825e13b28afc3eb22bd50961958236a84718f422d542180be106a925c71703420eb273bd24b1ced) (q (ReplayFast.packedGroup 6 0xdbc1b889d6ad1728a450b837d138d5a2635e83652a695a1e26384bd1afd105e020809480d7105c0355511840a04fca885465827e5194b42c1ed2c6521b625d8a32810321b40405683825e146ab40d0e928821472b3fc0130042038ab3ec40f00d559ee1bb8cdaa6ef00349bb5679a7a20c22b3bd24d0465403e8038425201d59d639891e295ab59d456a8ad8aceb13042558aeeace70eec6a45671826255eaaa7c19d2a9d59be10e80f9023159b61a8826b06a959ae059964aacd300fc01d8ef0accf089409a90bcaccb43d41c34e959d2a40cc2389028acc7056409d56618bf21082b2fc33b04ed3bd62388ef4ac8b15c4b22565d8d1a0c1ab2dc0f90931336666c8ce71aaa0eec5b556598eca1d9c6cc5657894a2e2aa9ac7672a69595607a806aac331d6c3ae84df2c31594e3ad82bf0756592a88bc031222d54de3b39536aca300c488a823080cb0194b174f2f80aa014c7974e4daca210dc2158e4caca33954216906aac9f085c105821114cd3f8682d831b1fc1593681f9029086a390ab25c643054959262ee95e6ac8f086406e8112ac8b1da42c656438bf21062896c1f7225958d607a817100d54ea62d29634a60f190c16449778ece083c9d349398fb61fba465cfe522ad22de9d49306916322dc4658a2906fa22c245bc93912ee0ddc45b5641844a170c17f9222abf307dcafc4a6f841e082410b8a6eac7f2b341028b68ac7b05a4a32563b86fa0dc4550561d8d1a5872b05c2230595020e2e9808283730f04b0592790371361e16683ab054936166c3963b1b0a12946be563b895e12ec6ba56398ae235dab1bc5db2bcd58d62d386749acf062c0c48d668f0717443c1563384120f04b059279035d58c63ad875d0b7a1a6426f802899b358c45a483b719b158c61e083b316bd58be3ad87572c452596320845e91bb259446e83c1127558b605480a704015356a6a962d13e50e7e17082e3073d441eb0b95bb220d58b625189f0873704d41cd830280c7018c20e562b8c860a82b14c2f32551589e2b88c04ac4b02cc1005519aa32209ab11d18d04ad58860dd80e89a2f07d468b561faba6146ab0ed5d30a4125be4b78969094625aab0dc377178157de0fb95f682c305841aa56198d5a1a626e0c0f91b81585e321829ea1d71aec0b490eb0dc5585602d817696a304fc0a18b50979305045e44ad5895e2b52b09c169270557662bd95d8a98f059c35e94c6ac2315bc2c6560f87824a7a9f7d3ef0881583602380e89daf17c43144e0d9c1a10b476b560b84120f041ea5609844209cab03c5b10b6e19d2b02c13f0782556610283d50fe21fd43d087ab2ab156ce0b386bd2b65580e0fb8538a26f15e489b5601ac022c741db8c34ac030f041d98b20abff311c1e095f5211557f61a8834f02e2094aafdc19d054157e60ff811aabef07fc08c4c3d987a128c61d55f58ae2322a26bc4d70a7157ce0ac8ee0abe306241dd9174abdf056477255a1ab4205faaf6c221044a0d3aaf5c64328dd40ee0ba903aaaff43a487a458d840a1634418882f0f421e9caacd55902fd40ee81d957eabd317c431355e78be21892af2c031222a4432af1c6390cc1525e3379496abc31d5c3ae86230de9577e00a802301d157767788ef908523852aedc36f28c9576626d90c2aa1f4cbca8755d781224592747d01f200e12247475465841e04fc1e09464a7530fac1f38534989f4ea462755d582ea0d5487a95d3844a0fac34b85c2a3f307dc8fc55d18c461bf248fc91d123e170a066c365019957360208098ab8b571426b843d2b9a14e2ae7c6092b8d57360fb811aab97088c1109500ab9303445448a93028e2982372c68b0d6d1b8637287470dc1571e35d86e2ab8b135c29a55c38b86570626b90f4ab7f041410052ff818e4bfaadec36f1451565629d95950a6956ee05782a0ab73050c58854bf82ce52fa917c169245d56de3ef8336aa0f541c1be8371151131d663e8c75094631ca8ebd20f23ad56d62be9206ab6743ac36f55b187320a7aad7c17506a953562c484bd29a956b60b5852aa46f4bf491b55abab5a56ac5a455ad827e050468755ab82862e4a068d5ab01a22c72ad5c13f028230faad4c06d04ed281e2638a06ab4f090413a4a07895e281a407c80f00fd569609f817eab47017c24c55a18f46219c066559f871a3dc2acec4cd0a55566e10c94a8ab3315fc2925597870e09d2acac16f09d5109e7788ef9084e3c22ac9c1fb06a956462ad855503364612ac7c3c3169156368ef94a6ab17059c0bf55898aea156aac3c27704820e1c13e48718c0e21c21cfc39f0401561601f83f2908f015442393baab0712ac6c255818d7a0dac37140838062020aabfd2b12afb102c33a5463841e04fc1e09463030155ee09a8200a15712ac2608c8e9d1b0dbc1b18c329d1742ac7488e8b08de3a32abcc2772aef09041c35575865e0e1aab9c1a1033213aaab8c031221a10bc02a9114aadf05d41a9556d89822832438c76310e155ae01f8236aad3006404a5567944e55962568d08aac71d6c3ab956187961cfaaaec03f2ab9195e32b87b89fdb3c2418c8fecaa6304d4a98555f826613aaaaed33b29b941b62578bac8f1b00dc3c693909c7700dc001878d8f1a08d270bce5720b210a48364e0d9c1a385c18c8e3aaab7087499541b7836e079c0dc41e9807608d20c2c6e510ce) (ReplayFast.packedGroup 6 0x400e801900b084a404242dc5d710b549960989264a3db085c8f654fb8c8653ea4efc20d13bd135e36684d6acb31d8cb2c55898e165622a70c64329c14ce63669338a78f174c9e357478ee64782aecc70f2bb156d638595b4aadf1b54ab7553b8c0254ea29ec16f0a794b461e592d0ae7f0104b9f574584b63c8a94bc5fb252d5d0e6de8dbb0aca2de2ba0c25f1e255cfe91e80e8ae635cc439f573b8bf2170a92bcf771ed239c4a6e923522113a6692b847b090611a474c570bae165cfcb9d8d80ae7f0dec1bf8ac687db44141f6573d88d24012b9dc37915d55ce6008801901313d367368f4cae6f11e42338f8eae6b097c79257338be2177c3145731a6d60b423e2cc81191212bc645426984d21f143f84d619afe35841db8b849cdb0adc73657258c82116a62acc6318aa2c9a736c2b9055a39b284bcbff17fa12ec5fb44a1ae4a425c25084a91b915cbe009801b01315cb602f94b0ae5717c433a57299f7e097c78f57278bb61982b92d0970942378ab91c4b7184d37be25a8e008943425c25a84a11bdd5c862f19368ae3f060c8ef83d0ae3317e424894e6ad9f0174b834df78ad615c46fb41a3816a154c0d14b71ad9e2dc29dac5d9007e4ed25d3cba7175d54f66bb83c316f903260d4814d001203228e7c5d5007a140c8e786a6a8ef54f4b8c84bb28ed42de85b8ed109fa3b0285bc50109fe3e6a7a8d0b71ea15c761bd8b0096e32dc45bc84a516dd5c6e07b811290ab2154b6656f1ade22fcaa7dc5fb29f53ca67948e2897ab29f45f4836317a955660a09558a0db3f2c1338e36974f41b45d35719981212bc6014f519ea20aac757564f890611a47524df1894a37c262ecc5d2c9d215642a867aae2f2fc458a83c317595c565f38ba507862c329d4d3a92bc55c4e56a8adaad935b246d4571196be31bab87c5e32bc55c366e98dd1095e370a93bd3ed0bb200fc93b570b94fa30341be8be8ae13098c70c5089a7da48d4a6e4e3f8bae3f3a710c5cd2111386eb848e1b04ca096c7104e1b9c3638fab84c2631e53099c12e8f28a0c317342e985d920c15c1e2fd8252ae0b3f3c2818ece9c37097c70d524f84be493ab81c5d70bb23e6a352c6810d491e0e23d8782ae033d0c1568fc0a7cf3f0c2818ec89d8f099471a4ec59d8a3b2c76090f91d8d3cae00893e69c3b3cac722825f1c393cae12e82671e5511464088450adff38dc712c2ad1c495bf66db8dad095e36d2b7dce3104ba3c7ab7ccbf717f2128c5fe56f79c623efc1308f1eadeb17c4b79c5db0c515bc65f283b7162d5bbeb778431086e38b2b77ce3508663e5ab76ce3104ce3efaa8dc3b72a3536be6d78da6add72fc458a83b717c55ba68dd96e792f2260425d8982a37746ec25a84c1132d46ee4c984b7136d233647c88fd11e223348dd88eeadcb19ac89c965a9b63128c6d856e38c1a182c6f34ab786ca2ada85bc2ad216d5b86170962aadbf38c4b6ec4331f2544560189115046d5b6e24880eaa3a708948e951ff857247fab45c6972d15384e01d8e12ac9f593c5b456d99ed23dac2148e28a90b3f047cf8fbf1f5219e4a4256d38cf236a2992ce311f3e3f0c7b88ec900aa4c92a44d4892da55b5e234847b1f1d5b561568f3a9a930ab479e4c5398a62d8463083bd1a915b0eb618f97084a3e8aa44c2b705523d2215dc6430ce90abe15782bb1e9129be5379488ada73ce41568f88989f313c54656bfad7e5b446be84c11ad15b4625d84b71add5b3eb6784b709562deab67cb8509422e32b27cd53077a31b2b1fc5651b9d314eb1f83c3076e314ab1fcb25076a2d52a8dc1890509347e1b58d1e9533313ca8d8a98a00710c42159002ab670dacad955839ba615bc5c25489ac9e58fa7a6ce9705563d3262ac3b7078631523ecc7670fb20f6262fc3bd1a952d7e62f8b31076a2d7a921c013004203a26d7cdaf1b793c0e5bb92431ab13516a448d4506fa2aea779cf0309ee3bcaa46c18b0aca52326b5d5391ade35ac6b85539aa721304ac156cd8ed60f62b65ce791f263ea4238955d8bb25572b64c4af1b3d5b1e1b2837d156949ee091927a9a5734bc2578d2aad8b3ef47c98fa921f23ecab61c42b08623e326a1cd4306c62bfab60cf711f7e1b6c7e14d6b895e35aaa50c14129415afe6bf8d71096a366262ecc5d16ba0ed4597467b8ed619eaafdc76b0cf621548fa4c5f87860edc62f4c5d87860edc62e478d85561e3281ad1ad2bf6461a815d02b08f2119c812502ba06a119481556bd87ce0f9422156bb851a035416556b982721482b5bc28b07920b22b5ac0bb058d5ace1f5801507ca009cb58c1550a393516a448d44a5cf4b9c6f9557d8bf255f23f4c3bb224e1fa494f56af879a44f2b56cee106323f4a826c643054a59ac0578200a09707b41ca4ccd8af21ce2435cccd209621ac245848720995aaea4f8ee0ad530f0477247d98fb21b82b53c223058d5a9602b823ead4707dc2c956a18afe1cf24eec3c107662772b4fcff51ffe11bc7fb569d8082038a0dcc13f03715a6e2668f00ad33129c6f756978fb241dab4ac57f0e7d3f461c38ee093bf083c10289de9dbf3b7c18c8fd09473197c2e1486d90da28e28e9d6710051019603291d304ad5a4e0969112ad234f44889568f839a087ab46c40b256159eeb3d8ac4ad1704e42754a3b8aea1ce24ebd68b13ae28ec1bb89ca93af)))) (q (q (ReplayFast.packedGroup 6 0xcac7694edd9dba0c641938fdc9dbb3bac18a8edc8e9b09041764545899a1d342a25857876e47dabdbc29d01fa5eda933c36324cd55c61339570b0ab14640ac5853a4a20c2ac28c4ef02b242dac27c5e10cc161360638284b0971494a698520b09305d436a910306aa09041c658478a2661162f284008a6714cc2105843815a556c8b857bb8432077aa19c0432f752bbea188aff15ce12945775431a86650c2c20c38d06a5434623790d08e971d2c1ca583f8b9610d49d6554581ee540417582010ce25512a14c6d9285160f6347955eb0770a74b12c0af2c4960e612d825d1c515c26b848f12b06f1d6c3ab9835a99644fac19c6cb0df960c64b48967005122f645e88bb005160bec1795bd15d560be1b8837d154560b60c0928b841e4a2a17bc12705ed08ce2e68232ad9f1d74b678352b05718f423046df841e1b7ac14cac71a3a0d7466e58278c32187c2e14c4f8b6a16b43124a999532313ac12c2231ea2243a76aced51fc60c6477b58238bea4f3ac10d007203213e4770564f8122593cc0fc47b1f25593e1c6901eab3f5c2cacf4eafac9e3abc2359072b03b16bc2d38626b037123c22858198b6a16b4313581790be3dc2a82cc632a0a3232c0ac5af0b4e1892bb3c2232ecd604e87a90c0aaf705b4abd98118d960d429e0c5d327824f1a307c5ed0c1d603e42089d38086056a32dc20f0426274a11ec361047a3c4a0d6c6350cb506ae0d68e5d035639cac06c09f0ee94f2e25d8c8e88a3119422894dca39b13dca1c91cd27954fc62eb93f0a767011c9d944d38cfe134ac05c04901c560260cd813aa7ef1734133910d249a4fdac03d53b02065ea28bdd2d1032a45ec0ef8047250915162b48544b00b1b2429a482190522082c01c6b30d56170ac00c6710ebd5ffe10c80dd03c1452e105914aaffb1dc42ba858eafd315d40af419f833e5fa2be0c0412f815fee2ee8624aff32ddc679813f15b11a26344868b21855fd60d0922709d25fd2bfbc1a12feb1c5c1d541b986de06e2bf9c5f526d95fc636490f6a68711049a18446afdf19e46f157ed93ee12fc61357cd87d21784be652f38eae1d5497957eb80961002bf4c19b0051517e007945eafcf08648b150ed86d643b2b01c1490d92580abf2d27907a95e463b89790afc74da408b57e1897e264a913c1a1244d5f7e38787130b855f7607c849cafb7012c1ff57d9abce18942fa849c816b02d423057d781f2415abeac013004a055aa30c00f28c15f4e2f986cd0b855f4602480ad01c55f3e31d863d0aa95f3631e85c2af9716bc33057c98ee2163abe3c77327fd5f1602f843b013115de2bb94c0af87017c22051978a16465a249c0412272124c056854f0402044407157c1815a00a2bdfc0a7015a126abdec4ef07f55eee097802888131ddc20442f78d0a0bda229c63308a55ee626384b31a0d5edeb0b97b5a71e126abd9c6a90d5e525abd8c6cb0ebd502605b9408af5301a4bd457af81f21d5c24e53e380224f8abd6d09304ad3b56195831b1da95eaebd589fd018e276abd5c0c3018a2c72bd4c60108395e9e368853aaf4b0e8493f5799af320ba2bd1d25106094d262eb9348af434384bcd845eaf3f0afc073468f8d261a3c3af579d8bc60ff2bcdc0fb05d55e6607d82a2af2f17dc12a5795840a081c4e65697947a2fdc03b8ad2902f205c3ff51df8d121a1c3af518384261d9cb4b83d88d071c341d74543a2721c5432483ac81e303c48c142b38eda085c1ec87f110c61aec37186df02d2477c303837d0d761db410b84af0cee45cc1ec87f10fda1e84411883b294e4c9c98786830a86049402a82b2a3bf0df48ef479d828205fc3ce852aaf271b1c36285c29473197451c47d18daa1f42bc8c57f0b1d4ffe36486f4a5e7102c87b81ff093943ce9ff90f31085477e97991df22551b7e0b486bb0ece0f643f887a11046218ca53930f09f61b7abc7c40b088d4b0610692c0af1b477cb6657878c2e5e1abc5c70b0e0e1d64a4786b10d5e56542089148af131ac4a4753db8eca0dc49ed9486af0f18748a457858ede1ce2bc1c40b25c95e061be912aaeff03e4a7b577d8d52523a7e9cfd306364082298c53100ce107abbdc6c90a755de61b79462aeef1dcc2c757458092177c1ff5741ae820994ba257758bfa1d7abb9d4cb0c495d7ebaf862caee317dc139576fa40a0bb43399642aedb1dcc2c9576ba66e00a48e2805d05d95da63038bceaecf08841775567aace5d9450c84ab14395d9626284b319d9559eab38cf4a9031494a40851caec7084c1eb57618d161392bafc2730bee1892baec5f50c4942ce859975d187e0ecc62c575d877e0ed466a50b398ce42cc66f53e7a7ce3e4abadc5b100c542de85b8f951f92140c765575989fe3e42babc09700b2017c24e5741ae823dd2baacfb71f2e13e476657539f2a3ed427c8ecaa0971fc43f687df0fc6412c19b557f8d6255062c28740a5b338cc2398e2e8fcb55fc88147d182ea4ac487a953b2a810e5e9ca82c883d71d4c3ac86f483cf1d6438d948e829f0ed4140876b0cce053c16d81eb03de4b620a7c7d10f9e1f943f6839703ce47d20a4c7730b2d00160a7800502915d466878a1f09663412ba7c5f5087a18a2ba6c5db0b5e18ec3eb8626835b06a40d68ebeae770f9cb9d574b86f20d8455d574985c25b3a808c50324ed402e73e82ab1e8d) (q (ReplayFast.packedGroup 6 0x5748ba894511821ddc4a748c186520c9c78648b18e6e23023ffc44f07ca0fa43ff88b111ea39da458c5ab0b7a1adc01183e5002a0fa41f580e31162253c39a94152d8922c6447974707d20054013815d07ca0fac45892270b0e5b12458c5bd004e0c2472788d7076e24d23ffc44f0c56008c1f2801507d6244c28e87ff122e038c4a786b10e6222c4b2788dc92b7407c803494f87ca0fa4c379028922f0f941f488f58e623a62460c3e507d23a523ffc3eb07ca244c47a444f804e0f9400a83eb089e1ffc4608917132a253c39a96b0929f238449f8027002a262c0ae81470ade1cd4783491791821ffc470893f004e0f9400a83e907d6245c4c5815d028e3b7439a8ec4922f0f941f589130afe1472489c027002a0552460c7ff004e0f9400a83eb1182238e0aa85209183009c00a898b02ba45d23ffc3cd12251ec60ad91748eef0054013815d0b7a45d448b88e311820f2409f83093159113e22783e52052537440287bf0ffe212c1f590390eee1ec482184f7131621be2c2851a8eef1ddc82187b187d640e41f4903307ca40a49ef90410e6240f4a0a90a08eef009c00a885102aa3b92227c44f127e23841e0888e899f3adc12f8f08889f18ac013801d07ca00541f48777089e4124aae94dd04b220143df93ed06520c5419390751fce133c77e47778c56009c00e83e5002a0fac827955d29ba096440287bf27da0ca418a832720fa3fa478084cf90de056c8ca8517129d113e4ad893f0b7a009c1ed83e507ce0fa41f5831f064e25dc7788e4f1dc23be42ec94dd06120c1c3fd8803244e4bd419d87771322263c75b84cf0bde4e8c22787b092ef009c00a858502b5256e4d590a10c5600741f2801520aa5574a6e8259100a1efc9f68315064e3fac783886f232a253ebff89129277148447ac7350a3922e60608e788c575af471883e507ce52ec31582591f2600cc7cf805507d63ecc2ec88b91ee209cc9918ec911ea4bd44be893b1f860c8c27b939a92770fa47d483eb1f6616f4013893b061e3d74184838f12b615042668fbd0a2e25ea47ac01d0b66253c12b896b06c60d6499048b9ad7a38c41f283e7297618ac1f48fa907d63ecc49d88f50d36516c7ae831506323e0c45c894f05e6256c2a087351f7922e61ab83e707d64bd41c0897d130a223c4bb88b8a8b70d5c2de8027060e0cec1c08277130a223c45c8605041e1f6247ac93b07d63ecc1f28f93002a3f0c27b831b06520cac4bd8f5d1f063b24a2d851a8c5700742d585b311ea097413382631e3e3efc7b8862b27f61bc47ae8fc3063624ea72bd8e31f8139467248e5108de395ac73c5d904696396758847120e9638e1f283e92dad63863ac87530df15a962f796a4b1bf16ac2dc8660a2eb0f941f58fba92e71bdc4b4c7590e7525064a084a3127d223e447896912df0f9c1f4965a92d325bc941888f92e6223c25f896892d763644b7928312d53b762ba94149da70f148ba49af9da63b724bfc34304a9256e1f483eb12b6489c4bf495587ce0fac0b3816912aa4bd44d758dd9ebe0c6c7e4541587d20faca0a58db9e6a0aac737496b911e63644b584b312e5636633983e707d2040c24f58d783f607dc0ef58d5a0f2415427b9084a55b0f941f597529357065c95649a7a47a269c4d584bb131542460819090a39b17548e652d7a5ae449ac69d43521d204d40af58d18d261392c67d0c125556336385978909d552c695594b105d9632e3af85513191205e395871f0ebd132640b84c8b1931a3c27558c786a663162fe86d526d9630e2578bf8b183158c2b8856d171d62fe2fe86c926d962f632383a1054962eea96845eb17354ecb9458b789523452c5ac8f911ee15b447e4bd186de0d745e858b38c7218ec3af58b188f2120474d55bfac5a56fac57c5d9267527ce25f84a513e5104620895d58daa5752c56cf0d06363b62c55cea10b8618fc17558a9ab5629c40a38aacb14f309c60e8a8529422c5ac52d2690432080408c80d3218d628e365931cb1431b2cc48589f8c7218fc8f8589da91e0e32c09d0d93025626e37a85e70ea61a648cc5899897e12945284853941e214c64f5895a5562594c4a4299853219b48f85897982612c46135895a1c20ba2692c77323dd2af655e8d2506c60d74673589389b205bc54758918ede1bf2c47c68b09d5619e07e9866b11b1aa435785c2a67700fc99d588b9a2a12f4513533ba6760fc2c44c21d023134965568359159d332e95590e0957b332c55e836f1a49621e75584f71d616216150829d0c8e0eaac41c5fd0d921082c40c47d00720fbac3fc4210b5e118ac3ec6cb06a961ee2a48520b0f3145ca8b58698c7e61a2c3bc0a10195570e1f384112b85407e23d901eb0eb03e4079845eb0e70f9c208816f0a7213842e15871a98603a2c37c46520653a962328ea4b0db035ca30586b85a202ac1644ea588fa3a92c34d44f053e02bc176586788b2126ac32d4c32ed54e6e2ec939ab0c71dbc0f5873ab0c303dc1764a8f8d9214e2158c63f0586524a157c3b1055e0ac24f2c2b7056a39fa4e2ca8f30c2279403e89c4b0c301ec03c8a72951f2e945018077151d56be36a95ae9ecb3d9418c8ed0b0bf102cbee5813b02642e27eec5091fb9502e230985b28156176322854d08c1616ea0491d108b961662d885a90c493f763458eeb8a9213aa769c31b0652) (ReplayFast.packedGroup 6 0x12944e7400b801605f2011c20f2f1a529a00ac5d507e1002e15398df002a1b6400582a7004616e4b8082a31f823d7415b83991f051ec615f97a483031b0c0c045bd8ade57c22d5d8392e1108b63ad873c804f1dccae8401d8d960d4a00ac22d003a262c00e85bd004e16ac00a86b70f6121ee34e8371230508b62d585b9045a395a3f3cfc721a23eaa3edc7590e791e7e0c5856b07866132315c20d2b651336304953487d71d8c30390ec87d3083cb6643e78ece0df4aac422d8fce19820c0c4cd2b59007600e822d030226ea116c22d003a229426389be845b00741f2822d13750f963b8857f23c508b600e83e707d2596c4d084a3133506062bf802707ca00541f5923d2d61015e2c28522803b007402b8015004e05541f283eb233a08b428e4057803a48f44a48057110e12f449f4057a47a25241f383e92cb6250200ec0570302231c013801d0046005445e84bd094621ec4b788be889f086406e971a830348f4b598057004e007401180150b0a15fc2bc88a7118e22f4461876502fa0f1497f4057804e00540be82a700ae16140aa95df233a060439a813f078a3b920c0c8dd089d015e315806d02fa0ddc1f283eb0a36147434d8057027a06043cf87db065a0efc447489f82d2529a3ffc37306fe28a23fdcf37055639c23a6c0f70e991f9e153817c8d4756dc3f345c188ca3db22d9d55d1ed111c607c849e889f161447043f3a6e65d8a1edc6cb0df10a162ec9438845f0304142405785e2015c117817d054e008c2dc87310e6a4b44151948885f33d0c1558e78845f015c1788027002a245c1178e4f0e6a0c64772422f80ae08b60be82a707ca0fa439895df1d3224fa02bc89f00161b642de85ab00ae13bc35b412789e23eca02bc3eb1f7a238c7d9803f0bb2246a005c22d0016015c0938a290d622512093c027002a13bc0ad83e507d622c495684f52eb1015e005822d004e0f9400a83eb0a361ffa005c22f02fa0fac00582b5006e227c2ec805709de45d4a8b903909ee410a02bc4710c5600741f2801507ce015c211809904e25b0a02bc3eb0b82015a005c3eb045e1704238822d02fa0a9c31580230b720f6c1f285b307ce0fa4227800b208e4124827905b024e175c3518857023a0bdc17c832f071e51c41518f2d1e9e17bca26400b88e208b431583e707d6176401f800b04b209c4ab583f30f6e419c9a8907a889f009c1f2801507d613bc8ba815703aa621c74d400b87d61704238822d02fa0a9c31580230b720f6c1f285b307ce0fa422790472092413c82d81270d46215c42e811d05ee0be4197838f28e20a8c796800b1e9d113e1f585c1089e015e1f887fb100a047402b45c18d0a1a0483e405788e208b40be82a70c56008c2dc83db0b660f9c1f483eb223241d483e906f024e0bdc17c832f071e51c41518f311ea6002e02b80a5001511c611685c107ca0fac80390192042176401f868509ee1a8c88c885d0f7e241c12c844e845f1cd411743f387e611c41f843f38c5616cc3fd8805023a1efc17b8907065e51c4b94422f82fa3e0c15b87311f8108b60be822d062a08bc18c831b123e0fcc39a8027002a244c78643f386320fcc458c3e507d20fac778851d1dfa3c04783854109e222c21f9c3eb11c63ecc1f28f9307ca0fa40be822d062a08bc18c831b123e0054013815503a639dc0ad84ef07e61fec40c94431f79247e01383e5002a0fa41f590292072410c8198ee502b613bc28b903d123711b48c99442922f145c0ad491383ae05522e0c30f0b8223d42e0825907ce0fa48e098d912d60de47d48f9f091e22fa483c5d92ad5170644f862b07ce0fac7d98f9f0bb24e74ab58fbf0f6a047417b832f06623c7c13785c091eb096c78f48438d960d3a408c425091e6204408884288e30f9c47a444f8c560054211801d013105f644f844f02fa108c315801d002a0f9c04a8099020e096447189070bb200fcc7387bd0f1e200c48984711d45244e1f583e720ce009c23283f309de13e49ac8ef8920f05f4212889e88e311c4c3b48f5884a10c483548e387d23ea244fc3e51f251dde2e98633261a08e2227c17d084618ac00e8015089e02522cdc5d92859113e083844f02fa108c3158027003a0f9400a83e907d6026412c87772092413c2a0889f116214740aa81a51356246c06e8e771d3638ec001859b0f16201c9e248b1a82a268a44fc3eb07ca413c013801509de13d40ad8ef08eef18ac00a8423003a026412c83e707d6176401f82350f7a200c23c83f309e21094833444f82fa0f941f39055084a41a20bec3e507d2113c3bb88b111c605f444dd05508ca41c20bec9ab0b7a16ac2dc85b302fa037448d923d0ac6247a0bec9ab02fa158c25e889a82fb05f491e889e82fb23d44d5862b00da0f941f483eb247a26d42b389a70a36147434d86b1027a26ec8ca88c704b22554106817d06ee1e8c43386e10b9a4cec8248541209d238e4588777089e238c47ac90701ba221c25e923d1291238e458877703aa113c1f283e911c60c9c4608ef11dfa11bc3988f0a91c722c43bb81d9129e113a458c44f07ca0fa473b8e991162113c3bb83e507d23a6473b873111ea0ca447148f587ca0fa4c72905a91c71cc42c28027002a1ffe3d889448eef009c1f2801507d61ffc471877691bb0f941f488d79d4a41242358e9a8eef1ffc2278027002a))) (q (ReplayFast.packedGroup 6 0x531a46ac4a11b5d232eb7297dc91570df4b1e41b9841e06e2447c643220d222eb2995ea91030df4a9b483b8d9e232a3bfc36f2c091d2613395e48c5f0df49c143938d9e455a1c8c5731bed01962fd806486670404b3e42d78412583a16ac36314b103363b380cc82c34744aaa40e191020584070897b12420b5491e80e085ab243c25d891c831f063c317416181c205844508893097648f444e416181c2058410a82130e910586110877f1e2a088c79c892701c2058416a87690ed61d2216ac0e112e21db44474161866a0b5441d839305ae0e443bf80e10666222c4b8895702c2223e91e89b69117038426384bf247a264a440c83b0efe0cd41119258907703841128223235a48f441d483d91de0ed4478477f8efe089411191ad107a1dfc2d685bb04461984a44483d921625f4486477f8efe25ec070483b92c2257425d895e8fab252c4a384bb12791e061548e6a8eff038491e8225044646b43bf888b12c2131c4af477f8efe0ecc4a38885098e252a3bfc0e1111a25c491e84c712d91d2691e896c81c31d243bf80e1124d1dfe3a4877f1d7d0386070831911a91d261128223235a038446c88d50766236a070c0e10e92223a3bfc025002605523a5c81723c51d26941874a866316d4ba3912281c303841128223235a00840098331110224bc41e43318e96490c198966f122a243c25289208663490c1128223235a263c4ac892b1251038648288e5020e00840098749107603843c08923066224240b388aa866324143ea81890e920cd4472820701da041c11280210442004c0708909121e030c7418e6906621dfa3eac1070042004c15380e112451d2648288e5040e041c1128223235a008411080132b5e223c07087d50e921e04491891902d222aa491c207066a03b411180c11cda4b3a3c0c225044646b43c047d5844a088c8d681890f0324a44854749866a03b411282210f0207cc3f687d52ec60f443a4876706ae0b6c42189630502248a49bc77124892416083888f120924ce4ba898b129924161128223235a2564010801301c2263c48648e5820e23941db83bd111e2432472c225044646b40838959111e24aa3a8c1f706a91d2e3a58225044646b43a888db126e256241dc107111d1d463a58225044646b43a888d9076623523a8c225044646b43a583b7078224ca3a5c74b0ea220ec4ab84bb12a120ee3a8899112ee26543a888e5124e0cd416a82d707220bcc41d833291cb085c10588da90771da44a547518e9626541128223235a0cd4110895f11ca254c0c4892712da26dc104876b0cce3c5416a83328e971d2c4ca8225044646b419a883b12da257c47289b70cce1dacc2b87f72d6a264c11282212b5e26b411191ad12be546c2af85730ad626944d9870b0ff226e435d87510726249a41dc83b132a26441c889269077265419a822110760b5478a483b932220ec4cf874b133a1db4b5380bb229520ee4ca883b133a085c19a82250ae2265c333816107263d5a41dc8db0ae2259a3a5c995044a088c8d683350442268448588cf123a0624105874b124e3c541c982d705aa20ec4848161121920ee17989048e97089411191ad0e95058611282210eda4b4c3fa87ed03e6058441d49a38aca44ea4d0c225044646b43a592431251266e4cf896c932b2654111899b12da23941db8f38933726544cd899f92e212ec4b34937877624da4cdc99b076e267647384bb11bd266e1118f38932b089411191ad12be26461128223235a257425d8960931f0ef4494477f8efe0f424c5c22504420e044214927844a3d5a0b0c6b902c1240ec0c96f6912b0974715483d81c224a23a5c74b107a242c1e288d8907b0ee41dd88ce8e97241449983bd11a90cd63a583352b96225441e84b1114120f6493899e866b240c3a589b72b962252199c39306660cd441e497d876624124b7c683079d2256481874b124e25bc44a889c92df240c3a58927098e12cc4ce492f911a222c1db887c912b12bc44a492d844a088ca6c492b9256233c1db890a92570ed41e188d8924f040c3399766924b582cc124821904246ba481c74b266e088411182e703f24caa3a5c9250e96240c2dd85ad0cc224b2492c74b120624ac49786530b7616b43308927044a490c0e98ecf1ec60c64492492d84463d42493c74b1206088c49394889253088c97049278e96234e2d685bb0cc122b63d387ef07a11d2e3a5897d11a5220e822831b1fb11d2e492896f11061d2c4934883844a088c1e491ac8e9724a449283c1041224bc3b588ad07aa1fd43d591b50e9624b44948925125e1dac45681892c661dc449580c323c2220a4c2c70b0e7922b6494836f115925f64be892f110612fc495497d879a25ee06e96a692ef088478a474b8ae224aa19bc74b066d25be09f88ac914b0684452496b801603e40ba86d52cda52a4b3380a9023125561e691a0929f1bec4a4c6cb070525160a08143167925066659500927f19cc4b249359bca372c2578df2923f17dc137918e9237002c35887592f0e523a48bc3ab074e244e323946e903f571c40f932691c7144c8e548e1a2160fba46ec5ed0b9a097c30848c79a1a131c50f48c3898e12ec50248bf8d8e180a458c045012d226eb9b889a914f428c7c541ab86364d220d3c1ab034d229611282230e2e0eba447d67f2d4d221e0bc8e308b73528c1e8417d897e) (q (ReplayFast.packedGroup 6 0x3c3e09c869727e53c1625293ca9def0c7486a4ef380864392777cef31dee3c1427e8eee9def13c42798ef69de73bcc7875011865640428b3cfcd04ce38e28abc45f08ba19142ac515185c2592a8a5c201137e43928a4c111021e4424100513b8eba17f48b8841c977b2ef4514836517813b1e1318ec6a25308241db97e523690b5e10483c1115a0b5a88cc9b50df144260dd90e4a20f406420e50eda216515a159c37d056537c602e826f2419224e4498df0a1a3131c60850c9a21200dc9b250c78b6216a431450bd8bde20da85dc7b70ef64eea851c4430bea189a850c5a90c4d052e2ea814aa0f719fc9c550758b621ada837c5152a2d41ae82581d72051419e15c84892ab9412e136941ca08f1bc41c65043803e0a8a814c00d254927264e483591395201e02194588b43201c40c85a0a03f0ab40d64ea98bea10826e7c35d1a452e065c0837306da2b125c0ca7b06de2f9a269c04302a9114e2fb86288013114c00484d28d4b175c18d86a4920f241c2ec92352b0926f601d924e90f3083c43c49b1896637a24ccc6c306b20bcc82583d4927b083c5734933b05e3604563837719b9025e00b80969243150427a8dce9207240c2b7963e92072e042b08b7c917b16dc2d48660916b178c33048b3865628a2451c00d27a9228610782d52d12059c11d86052b5218ba44ec57523c522660079120912f010494648938b124b9a448d53b256114de287944482df3aa40b78536910b199cafd45818b0222142c0894b097e24f2446c48b1f3122261bb835d06de24ca43fc8b506b222ca43ec6c90df121e60b494668b03006c1108013113a160443c88bd10fd21e643e889d11421604451876304422234444827700da0e1c1ab80e10762089411095af113248bc43c4889913a228443e835701c20ec42c088a3111a0f4c3f888630ec608941108605070e56bcae3889890fb22742c088a32086407c43c4581913a410c112822110f21604421888906ba26da2c0c89d2086006c009858110fe024c823825d124116061ab889d10f222844c58889111a059c3b585810c461bcc44891ef2bb621f22c0c89d114203841d8888d07a61fc43d08879041e262c4448167044209dc036817b028604fc44b887d0b02224a45ec0931205227644e88bd137a12fc4cc48bd913a410c1128221205222f44b8d5af070d22f682180e1044a009400988bd20ce411a45ec8bd208640a41ab80e1076201b483589712c2626c2835c763004a006c0108013097e60c407083b1245e2632814c9b706e20ddc45a501f86ee26da4abce6f06363a02490c225044240a244ec2210036004c821906b01260254311827506ae262c03680e1076222f444e895712e2059c490489d897e410c45e901f1a4a227280fc0250026055480f88de917b009400d80210026232425f88bca0d7411c0708225004a004c833cfc306360cac75d815503a6042c7375047844a40ca4dbc2251fa522464488983136e130c45050438b7e16b444e9043208b5e4435b504381c240e63b987350b1d26063b99328913b227445089b7097a265a44ec893098e5f82449c89d0976224a448c981113a13044484981898a131c4c05033a57e389a814cf1106363c9a80fc225027e62b2387c70f09c6430a80cc067295d3fae30e86170b853fa60d08717263e13a41d544db8d5a136c28d4fe792c607727ecc0b70c920a827a9d37b08c2191439f43db8ede0f6a7a7c10100513cc648d87f89e5b1cd43459573230d3be698e97890d621f5c4c994909de354ec86c97a89163017c4584edd8966552275bc0ab29053aa629a92b10d9a0c1a753c5e322613a96385873a9d4702a4b104ea18eba1d5c37b4e9b8a16462274ac14306de05a4ac683d09d070f340f14e6d809604bc287815a9cd71a2c28691848c2b17dc11085dd0c271bb487891df0c8e170a2ccc6150b32184a410c5f92ee9060641081808017002cc554e698016629272bc00b311928e60058a389c77002c9574df7801650ca6f2c00b304d372e00598029b5f002cbe04ccd80165f7a52cc00b2fa5067e005819e939f002cbb549bf801649a24ddc00b2f0d26e6005978a936b002cbc949b3801648aa4d6c00b2f6526ae00591d2934f002c93749a58016553a4d0c00b24d9267e0059640933b002ca4b49958016543a08ac00b0229264e00594b49323002c997498f801642ea4bec00b262d25ee005932c92ef002c894497580163a824b6c00b24e1258e005929092c3002c911495f80163aa23a1c00b0e852166005885892bb002c8b3495980163a9a4a9c00b22a1079600581e492a3002c8a4494d8016431a4a3c00b219124c600590bc8053002c01445c38016170a19bc7f10fda1f7c3f18336925f4384c2d97252f3524ae005808d30ca0462494c2212e51249e01d81ab8d0206aa491d1710841247619a82d3044a08842da8223123922be45788b306e624c2457c36706b622ba490c20f2e3d24761a695fd03f61d641d74919844a0884c3e48db8b52236a48ac21307b116f610585bc9023174440848ab8e163332447c76711550e7e1cf888e911702ac445483b8b7e20ea1c9c5bf0725243e01f98e68a6717f4299465b842e196a486c2132d99242e362977c8f6302ac3d849098cd6619a482c00b05a60cd48e240c9806a0322477c6cd2b8923962df963091b716c4b0e48d986be) (ReplayFast.packedGroup 6 0x3e824a4c9490de92f665418bf106c62f6297ccdd122e635da763d15d25f1377e4818ddf1ba215a45c14903b182240a611cc23161e15b45884c238ade589a568cc230ad62c523ffcec726110dee1be86de86eb1ffc1bd836d06ea2b421bdc37b14515b1e02297c486f70dfc1bd8a9e89c7138c0af462f82d218ba7a5ce8105563d2ab5ecf1b04b63db2b5acca917ee08f469456b39f52119c7de56b181c2395c39d56a78d621002934c84102661482927c03f0bda097c93448478b9a00c4423507f84c2493a423c267108d132623d84c922d90bde83f82f6ad1302b42a7845c90131194052c637014a123c4049456acff191c14f567d81c200a2b3dccff22e63372a91d71d15993a4615a8e90a20f0adc15c8e889e9b3d9c15b8f7697a72f4c7b84e25a832548c8834a8794ea29e41b88a86855f0abc7a64e17adaa3e626a4cf8704ce38aa214cd491c2e5b542148e24a5c317cc36b47c18f825a92698c2b71f812b166988add15660d9456242a985523cda3c0d2e1056a1e02b33cfbf08623e4a9d8cf67056a39c2739d6c1145127964f28e7305723e220bbc6c902ed4e2631b981a9a634ec41b1837d1a6138fe2e98e3ea70b0d141c34d37a71234dcb638ac69a6f34dc9c2561d82225872ac6d44d06a1448602091212b19594e0ff90e705d9563641a958cac9f0e6418285b72925590614b83992c7f51341aa563d8a5e1d7ab18d61104e514f6a3e98730a791c5638a87111fd558863b186e2ac3b043c4208930ac27177438e9772a2b70ebc388915aac2317dcbd6560fb1661982b02c5db0e5a1c84bb94ea3808e3a8a91ac5db246941ce2369072abcb0b8413955dfb0c257463ae87570df15716a48895cab6f17d4bd355b3a6aa5c02ad6c64b14b156a638883aeaa7f1d64a9f4a7b94f62ff458694a117f5568e4da86f4ab1f1b24a4743a18c8e0e82a9fc64b28991c5e38b953eab1b0104a92889693d358b407449c393d20d744e153c5802e4f121d0c3a1053d5616ad598a915ed55ae17d897caab3406420f5555a126093aaa7d15710d555269cb83068e5f1c8c397553783f256ec2d797acaa6b51343af551b85d20bac03094c6a4ab005c92a550f94fa2c3c09f8bc4a69303649a454e98ede5ec2a6ccf2b2225531e8c68254a96b0d0c3af416fa23e05baa57c4ff1ddd525e777850320bd373e6728dcf15994cee31d87110b854956006933a8da3495436885c2a9073d94c564a15942e271c1b18a149aab16dc1514d239a4635546cd54718422272aa2dce571d41456e38a85c29dff20848ad4e09949e12bc52a4ce999d2382277ac68f1ccf04cc8c2472f8e5e1d7a69bcd3728b5398677a8efe9cbf397c733846f1cc1516e1b58d1c883b208420e544d8da61b3c2e15443833e156aa0fd14f283d50e616983350ce219b4a19cdcb2a1150b63b782d3066a1ba4c008e56a84b19143af541f897a294aa0ed70520b1505637486ef0ebd4fb6c3482e8a79718fc2e153c5803e05da9dec2d3066a18fc9ddc2e1257d4e768a78a24a0631c84396875e9a37346c1ae8ac49aab0dac566479996d60ef46aa414d8f3205324d2c0e1134a0eb2722c7070b8539068188e411c8940c6720842d2061390621584371c814e2e4da86f6a7073fd42328ff6a6eb480ca745373a1c23a624bfc5ff12fd4d969bf8444a6a31dbc39d534984aa26fc4a68200a67700644e752e784de4b9a997c76d03714cb60fe932b83f2077a994c7590ea61bda991c1cf03860802990d291313e22d298ed58f19cd362607b80d9032a4b44975896d2126251c6c4531784da467a463c8c71a1d4c36365948ea5ff017cbd494b0a5f305dc10052e780ba5732967c2e10bee4b3a180c3010b854b3e31292bf936a2572957c76f0df14ab639291dea54b1f5c891529180920392938c04929e549be8ef85c2a4db09ac90752698b96507a92cc33b26fd493e02985ed27794916b03899291c32384a2b524188ca4ed291ad7cb0c4935ceb3d8d72a46758b4072522d825a00a2915c0592b452706915922d138e051c4e0522d8282050c4ed522b93a2287c09f89e2a44f1dbc911c9510e71474e17d829b005135466a88fcea397067c2ac51c590762aba661d74b06c20db42548cc29a77130469d51c1999a15526c4c13102ed34f66c483631a7934ee2548d3a9ecb0cac7b24d499a923e92864cf45055a3f1a676cf73035239c2670c5d700765092663d2f91eed2e2e9ba93c695534c7c9c7488999c22aa41b18cc690ff222443f48399b964462004cf9f1e3e17bc004478ba72260343c5481ba4a20c1a40ac4ab17151ece67687b3095662da3d9cced1a1213046834795806e06aa231c64508c519fe666855a8b433b2418c8f5c806b04940d480350b421e540a640099f823ecc7d48fbd00123f0a2e7c6330f65168e05090c88a8343a48fe915e8013173c31983e10a8219fc41c85a3102a206c0044ced99ea33b42578cf2a35f06740cc80289a6f0d8c1be8d369c97392c97851a1a8d6178cbf1519dadae3ebc2328f98a32b05b409d4c1380ee08341bc922d12193046bee975693ef304c4fb89ef17fa5f74c6149f7898212ac4fb97dd1821304e5ff8c2713f212a4bee8c12916f296445b519382860dbc3b683c12c21460e14a819d24820baa8bac5e30015454e1cc90e8a1ab1dc491950ad83fa454c856866b0939))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea43c78003034a055c9f38ec90dda1b9c27c98cb1f65644ea969447136564465778d8506f251dac87cf770cf23dd2c86c43d2fb9447688e89f117b612cc53f4de3a5ca4382545ca8b18920d9c5464dc79492371c2598de2b21750dc4935909a7ce4bdcbd357358cf25cd2c83cc8b11863222c82cc95098e325ac81d4092fee4e3ac80ce791f823efc7cf97290f8563a624e875d0eb61a644ce53a3a2164e8ab64cfd91ea14beeb648da6994331bc6508a970c5e3262850d2fb31d12fae2d890a097af13c483e4a7f94fe2f5c1b18beaa60308644b14815a6022ddc40a8b98b1ff00745ead11d17a963f63b984410dce62cc7f558fb9ba2291c2638dd2b1f33f0c7c984fd1f7963de3b797c4b12f5ca476e49b1898e26c2ba6d0310f01552e2ed86290b5e5c9a868d74d2e4d3b76aa598972a963b7486858f5933a1272c79c97505d963c69da8f7aae0b302c4f884c71811535652d94d52e0a18246e484b11bc563be5fb8dab0c1236a2c76cb8516f612bc5c1560fa1123dea7c6c5e10e4a583a052d0891f1a3e3c78b80a51e7563ae6ea8c050c12374ac74d0891f2d639e7c78ec11e760a1c7cd57cb8b4a5f2a404cf691e263dac79b88091ed9633602e933d01ee2afabf9c24d0b8500d67b78e711eda3dcc01a8ebcafcb42247b44891a1ea5a2c448519180224642b82ca4b0c122932b27d53b0c02058215ace79056a3e0a7edc4ef2e093ba64608f829db73ba419383151db53ba67ed83191dd145d6ae59174a3a7088c8e9522f86fa48bab00c7073199002eae5800a8f3b08143ce5537887a5f9259bcb372c0120262128808908f10bc4234b37877e2cda99bc2bf2c9d460e16f9536a03f174c80f4f2d8a123cb226dc57909b50cc619885809c774cdc71d49b9937626e246dc5b711b525eeae5897a92bf572c4af40fb81f6460a44ec771113946963b291a4a61700fc98548b1887622c2299c43d2fe5019e0338532ab97572c2c058e58a92141c2d38461003e16a427558e3811e0224048858100510fce10383f2b19b1d64c6658df8c7a612aa33c20f28cd45ee1e5917a8f3b05a43ce422f878608bac54c4ef3151104620892b0a7830ae49e053db842e4f6aba6c6392e99269e11289a6822b038408a50119d7a3da48088f78b1b34364a9d58c39d720aac72e54d5a9aa3022c60cbe914fa0dbc5e258b7ae163dc24dec5ed137962c60e781c3112d4e267cf8f431f52029478f446b9cf211ac7d444cf8656133a60fc375183d027e7388f691ed63cdc7b6809f271134c66988f82902339e47c98fc11f3e20447d458ad9d9e0ae472e53d580824f5404958aba1123e4ac52c47b08ca405a180c02903330664180588d9d820c647ac588788fe4152c40cf9311ea5572c3ecf931d9240447e158779f360cac76047c79f823e4c7a187c71cf1249e7cd8f59124e3b0204bc00f012d5f4e34697d2a93729f45f48c0d180e2c3c4478bc4a23b4474a4d586786f22a82ac6c3512bda2532a91d52330cd0d36ac68221069961ce1be8f70a95f0b2cc3482a4a0a713d4a579052a3cf61cc8f38e7eb0e7120c23e8f98b0df147c200586985960e641684c1f983e2fb41be8a80aa47548c1bc837f1b35619e5f88c2906fa2a0ac32c37530af2e045e1584d862a3fc2c1cd3ab01e6591a74dc55d1d3619fa4d9d5ed136560c67de8e7908ea3ea2c17c55d0a0e19fa49dc3c921d224eac13c3771b2560961b8836f15f12b761b78adcb037532413e4dcf85e6062419b4d458d1e14e2691d8af200d33266a28d229577373c6648aab06b22aea664c36306de3322559ccbf06b20dbc559501587920a92237c46f20290c06070830107595ad60dc8bcca9372b1c1b08ab491db23ac476835911e151a600f819d28d1354eb5a8d6899af3da423e8e7096d33dd42188f6896bb2d745b48ce50776354a5b4d49b0782335a5aecb6929362d72c06c19912c155c6bab83a8a6730c0c99c8304a4f31d9c8945081a4f206da7ebce4f1dca0c647eb4eadb1623ab423e9054a0d31d04752858686030a4c18083aa928f251c29c4e53a10241a4ab88e528b4711dc2d1580384222b1aa4bc0b305493c86719825d1e41417e0129872a0a3417ca4b90511ddd5ffe28e81332901541ea96972f199a1182638d50718e1506639980e0a43b5064a81921cafcb37c4ab797f2ab7b0df4ade46d18da21d7a7b2c13d1ec95f8e08c8e6913d15f86b388302afbf26d4bc44895912a3c52be9c68b02755f164da95a30e321d7a625cf9f084a3e4a11ecc4b18ce08f461857c1a126094abd9c0d301b200a2bd3d4371f255e6e12c838c987b30f46225793a1c20eb2bc6c39d295523d647a8f70af174274bc3cf6706423afa545c37906c22a2abbec38b1ee15dd610483d8aed7477c9ad57678eb61cfa813c50309f6409aad6c7592b59196623d84831d250fb62e883ed0cb1387e006842082af010cb9c8156973f2e8c5398363173d096e131825b1c3d5d8e8c682508eef16bc89c43e187c21dda448c8912b5d3a561078e94aeb33ce47bd8f151efa20247bf575785fa0e0a01ac4f500695d2e2b1857116255cde1de8b38ae3f0ed41e18b56ae3b034c06c96d4ae135efc210570589d23eea59bc3b507862cdab72c3ad0332206c1d456d5929a00a4100813506a902d60cf80b491f324a447c56279e423d147d58f951012) (q (ReplayFast.packedGroup 6 0x43d444c844100be1534248871b2829540ea84849c824f049c1c1838d0d96540c8ac55219f7e3b247e08f5d0cf256ac18c8aacaa0701142f29789080151ee2f296a6a2b30e349868382a29f34348b98cdea14361d473490a1216e35dc5708dd319f22df43b59462a143157c2c392f91ecb15247dd4551b1fa1a62093c383071a049cafb8919011a536c220805f08461b2c015914f2e5218048ac953b01ee39a42a898fd02b243d40b086491b96626a2a8c9190db23d948ac953b0aa202dcb5d8f5123a21f122a8c029281624fc09d855128293d967b2833b099e3404b9a90a0a29f57dc48c84410d9600ac31e992930ea415c8a7978902b1453e153914f016e0b1c399948ea29f18f4211940f081a2564c3e41278882017c01588990126010c093454d888261fc9f7854d1041133e26782289ecb4f9cc848f65315a08aa093c441317223842c08441071a0e0c36586d9312a24fcc2d860122b20d04c46914f28f60134389941508aa15446e598fb024e5d4aa3dc441312a18042c098cf3251453ec2e8549282a14e429090d28963453c52584b11b915126a2484bf094a2872a24ca27094e3422a10d7ed097a12ec4fc4c039806302c25989f09da30c841918ed0a5f7128497d540599ee34042578cfea73b5544bdc939ca77b549c53948dd91ba1734a024bc7979a2f1c2578bce998734542518d0885f354e466182f8a6033684876cdd10982374a869d8fb11c23eec27494829703615c5c0986719b517be68285ef28f51146a24845106a934166828d0d095e343a5fad42126da19bc8b84a87b002548417243758d4a3d52065c375150e56f4b0d8bf4805700ac94180ca97b753a41c1494f8e3a07aa235d7b1298d032e01580cb08d65b1cb2d9347290911ae06585e3008a4d1c23584012f121ac44a74bd99f523c7c7df8f9f0856515c86988dc90231ac437d42b5921625d4c7b40cb91ae032c15a8c4b21d91ff633388548c6f257481880e087df644440442b587de032c46b846b005657dc02f843d2e9e540c15a952d02ae176c2ee90d922e257441c18355295e58ac7a88c73091f32242608c8a87df032c46b846b0db23e4c73c8f1f1f7e599c01c85ed0b960fbc3fe877b2e521842228c0432602516217ccabd14fe12bc5ec42b58eba45c4c4140cb91ae11ac01581071f2639e47d480a1019637c42fb90d92a06312c7cf8811091e176c2288637277a3d0a065cf931cf200e402e8fbf2cce172c1f788050f22032c97b82f9056a1ccc0f586fb0ede2f6ac7ec12f09a55ae6357895ca8a724cc7b8446bb21600acb63965b268e3efc7cf8fa908d651dc49a848f0c123722915c12d2d7143b67c98f9f1f523c7c87694dca2ef23d4b82516d8932125c97281f903fe413288ec70d0549442ec348308805700ac9a3804522164474235959ea23b1dcc2c7984703d654248bb86faa21700ac022809300ba4d1c9159896899f097c2678f26809b0134c8382cb05a24f9cc7d852122a608aa882c6470c865052822d869286901369f38f5113ca62b447098fb1eca454c290402b809a026c015843d102100ae026809b0846110402f809300564bdc7e08f931f7e3ea48b691052719013646b809b08461604026910b0882176c88e82a728a641140a481f7325a63f437885b70d1a0d3448f9880b25b05240fc849911ae4f9cbc89905948e374c2598dc2a08b176c5f590453209514e8c8945325da134a88ec09b221611042ed804d3256052430b81f90932235c2c088bd2bc6504c005895129d2483c88e592bb03a5c9a885c04d11ae026c02f843d0126010c885590b91ae567ac82c423071a5c2c808510ba216636639897c8a2174f9c88596bdaa121dcc37d81eb22ef5ec41c1510b871a5b04bc88dd48bdf0db41b98aca86d30da454e4407b20a2822142d55d1f2508a6766832b1f99013646b970511c201341b9809f939a2ba42638ae6809b235cb82809b04526364220861732560a9c2119191013e45dc021945309a6024c277804d32163dacb5e8f691ce23c4c24785ef080e442c142590b8bb61bac37886f3070654aca6a95d310dd45de46b858122ee2024c969010a2ef176c36c86f10de64f9cc7d85210456447ca6a95d2813f026c220861711ae108c2c0805d22ee642c808809f325b18fc4ac590b8db21bc49fd93e704556366114992b11ae026c2c0843d2e0a5ca430098cea9ab1b2cc5948e19a02286c2638cfe8457520cc854229b2560a9c46b809b0846535422085db233e3e4c7cf8fa931563c7cb82822b04522382a6ac8d7013610f47df970529aa6364b94592b91ae026c2c088bd325611042ed97271326504c31d981d092e53a448f911da23a0e0c404592b91ae026c21e959f2e0a64a4b9486cb218164a63b78f8d0de9649e7e09925890639e2c91cde31fb1648673884831eed647e2d7989f241d626642988c3313164764ac86fab2371dbc9c559198ede1cf2c8bc76f2231645632482a52fee5022c67c90b14715fce416875eaf6f197cc7b471392ca117c22e871328295d26c6792e49bdb128c6f653afa30a3eea917c76b245d2f6e4bf97490ebd2e7ebdb8f5095170e8c9d7830a8f870a3cbf9478f95162e7a2e8c05b00ba0074ba08bda8b473ddc7388f750f863daa0abc5af0b4e18a2001cfc11f26174473c80390136041cb9c92f7047250dc2d187bd09de) (ReplayFast.packedGroup 6 0x39a448088ff115223ec91788f0aa4f4ddca87c0410376071c946542584364dda829d3d50005414637d8f649ddf4144777850120a53bb63b998329cc30e341c187730d961bd25e8c70d299529de53b835914f10da61bf836886e70dcc5e84e5f9cbe398423b84891dd94e46a129390aa0f5b0437d8f951451540e2bc84ec833b0d540ce9434a9a70e0c365978888b7428422d54b79082056aa3dc3070606206c1cd960707325512a31d4d30b6e3baaa19d8cd2a014e8e61b8a8906f22e729c8caa306f233727d3cec306563e9a92bd6712cb947ae398851d02661cccb3e51779d92420e1958fc29f2b3b4475e832b1ef11836514860d1786182467a460d8c1a5da2650d8ef2dc6302c3038c0c956342842304a7f9d7a3de418e8f5493871824680488da10639d44468f9491c70dcc1b68a8c91673d441cc89e48f67612c29085b708aa13b21adc37306da0d6c5584645b15e3dea2e8c5fb31ed168e1c68f64899326b4a84404d8bb61912015c76f0ded000e0019347009a132401585a313865b1c9a38a7f3221168e0228e710902120c7b98f772876238c75e86fb2d8222cc7bc402b8992000c02296c7268e0134015889901260174ba094210ba2168cbfe982a8993000cb639347009a132465089c30f6629febee952f0195270eba380ca8f67644465044c980060114b639347009a00ac44c809300ba5d0426499008ba3000c02696c7268e0114049805d2e82016402d80cb0ba254bc00e849d14fe4cfc25989c2899360acbfe970485f35744af44003a3d6000a046cad719de04fc5b940398eba1d5ca948ed680070234afb94db05f252a410c80392e72134c026802b0f663d942648f711702312cb8c974f0bba3b4400144c989923dc23d9c08d05f200e4b97804d00563d943d985db2dea5d3cbee47b38c7a54bc37d85e131ed1326b338b808073013404682f922ee1eccafb8423091a041c01c843d25ca5f746f896cf17aa4e8a01cc423091a54bc8bc803929d22f5201ccf691ce23ddc7ba80390cf213228bbc04d1ec91ece015863d011a0be40268f650f66434e2f087330d5203847f5899d31ed1ece37d95d1321915366b587b306de2b5217cc08d2bee01342a68ca101962e04ba38c4b05f25ea4c634ca1809a3dc22a6c08d08463284ba38107009a00acc88854c99430234083804d0056032c2a6cf691ce200e4a6e88050f22438479b87fb27210236026809b08460234246854d087a4b946f893a3019632840a481f731fd3286026809b011a153421e92e51be245da2a6c54d011a026c2119191009a00ac036844100be12442058093008650cc65091790ee65ec440d92f7208b2f548694ca181963dd492b8cc71eee404475e90d30cf20c9c8228ca0a8675c144708f71284b0dcc1b68ac68a9b0234026854ca7473da47b58f1321f74e8ca6e50d3ad5a5f927b2c0cb1ee11536015809b0846153421e913325ca0a9c6f898808c8b26d44ac92ae8a9b00ac31e809b0b021104206991d2b3d023644c802b011a049a22ed6ad06e60db44e58acf09662b22046d7fd08b90136015808d01360e3402696c7268e4da42d385e50c8a62ea046c38d07061b2c2a6808d009a4d1ca3d948e809b47ac0264dc7b0f614922a6c38d07061b2c01588990a9a1dcc85090d28a9b22641c6804d005643ec2a691eb2d8e4d1c02284010126179402c95028a9b1604015854d2d8e4d1c0228dc71ec9153601591e7232222642c0863d30561ac4c6f80430a9a024c7f597c2a3d739e423e8f92a1f74384a078f5105966262850c64128493d968f5849c9b8f19043379432980f0cac463482d93ce2f3c2638bcc89631ccc3c041278962371a026c38d009a049c04d974708a3425c60584c11811049e026838d07060d5c093417b9eca42da093c06d17d223dc6058a7d0ed6083c1ec87f10f42049cafb8087011a5d1ca3b80f92fe239a4603950f113d049e53e820f18161dac1ec87f10f422f14b8289f11a4a1dcc2c7950f161e157c0bd83c103da0fca026c383071a1b2c026809b2e5e54b4b9c94db2bee1144093974702ae1bc4015934730964f9c98044cf89823682026c38d024e0e0c015804d29b657dc48c9747011a021c21e843f0c3a1bc4365835700da133c07c97dd25ca39a4335899d1be20d54a2c88db2141133eba3808d010e10fc30b861d0de21bcc365882d099e1f5c00f80f30c825c947348feb09a64f9c89b970c809b049c1c68383005622648c8804c93a70a9cb64454d93a65764269404d8b0210f4958843f0c2e187437886f30d961b64267854d009a05240fc849d0cd6434ebfe84608a9b010c4e984d3005242b402c952b22ba12740e5866b2c3d013686998df0099133e4b297f2824f0e341c186cb024e026cb97952d2e72536cafb84512e8e1534022947b01360114a2396c7099e1916a8497dc899f133c3d9454d80560e34093952d22b21c4c04d83832bee536ca548219071a00aca9697472e720d5c03696bf28c61914b61854c8c8b1bbc3659719282a632c32290f508c2481487d8354a8c75ce4a96972f01360e0c1c686b30d562674a0a97dd0c8a541c230860121f64c42231c463296e5ec256ad71315aa2bc42548afe8a9b369c5698da919d62dbc3b49462824f0e3409396bd0ee6163c2a68fdd808a611a2a6c38d024e0e0cb5e87730b1e00acba391911fba))) (q (ReplayFast.packedGroup 6 0xc2a085bf05ee0da430b861d000610f421f81490bd2173c3789053010e233414c81332af6247c37386f10dda0fbc2f7d0a11cad0fbe24c85ee85330bdc21e8003010e36bc24c8041005202ac1b486f1029210fc1f782f70006021c020802906d2185c6f882991cad17be41e83ee8b9f000c2e78087119a17a417b8369029216fc21e843f0082225c79589e901d236bc055849911de05249f3876f137617bc68288092906434419e947b0e7523be6f890e72ba224aa44bd7b32ce204cc7dd948319f2343c25d8d0c8b9f000c2f482f706d205242df843f0082226404992c72242543c02d92eb27ce42cc7c58c071d7d16fe001854106d21ac417b8003087e01042df802101c203a49d995128b7f000c829810f010e0da42df82f7087a10fc0209269005236bcbd992fd093249a40a486170c3a444c29285210b9e225c2db9502912f19d495f45cf8a42126447786c925623fac88f876f290662cc8ce94048b7f0bdc21f80030082088402e8df10bd2024c9348029125602a497195d086d3000c1b4854182224f521b4c2f70a822fac9ad800327aa021c17b981d2e4e17a42a09819087a10fc21180410b7e23349f3889728de173c1c48f9519f20da44ad4897a5fa25044d5919d290633e22e7ce6901d202b42e745e983fa043c44b45bf85ee000cc0c804100ba247c6f8809301ee5f8c8738f648a83000c829810f0a820bdcc0c8beb303a10f421f85e90bba63ccc7a946f228616fa2f4c2f70006414c08780870a82606421e843f008249a40148daf015616fa2e7d19d271116fe1c680cb1011150617b8003303210fc020805d233e37c404985dd01ee49a4014892b01524b8c7b242f785ee1504ba385e90b7e5b1c4bb952f2fba173a4bbc0030a82021c46685bf2d8e0bdc2a08003021e044404385e900820e0c365897701aa26f4b6a497792ee26f611289290b4223aa4bbc3830db239a4a6b8bd88b7f150404380030b7e2336087811112ed16fe2df82f70bd21b642118ec91e3e3efc7b88321137916fe0018541021e044404385e905ee0e0c36585bf1de65c740e980e08b7f0bdc1c186cb0a825d1c001810f0222021c2f480410b7e037406a96d5123207ecbc4822312524c4c46645bf85ee1504ba38003021e044404385e90082534c1c186cb0b7e0e0c365992913d20cf4a9045bfae3a16d42dd85ad004a16fc07088f92baa46140ec9753125262d2496c6791d9d150617b85412a5e000c020809300be016444c85e901c662c498a849d312d240672797868a83000c2a088f191320104a8780e28a830e0c001804101260bdc02d85e90d960d5400180410126016402d889901c662c445482f700060104829809300be110402d977b232217a436c854126864a542d482c906120e8c7f488f08a830bdc00188990082038c049805f0882016cbbd8059232217a436c8541286a39ac0ca931f11e3150c5ec45418a3e54240f5854121d212748569792915307340e0820090bf467482245e98006010402e80930222043c11085e912c20bdc42f957b267a633486092e505864384a42485f870601744bf80030082024c11085e912c20bdc088810f026603541a092a32816217c46588a9241e1694bc49342915322a417582c3290922a622094392a1217949a1485fb02654ea41ed413233a2f54c10970c8c5f3a848f845e985ee01742f4952f22f21dbc23545e98006010402e8093021e0444478838287c33e547394393ace24ae217bc0030c5e043c04382f72d8e0104036838d07260f84c0b80d513661d543ae91e1093a173eba0947687c3605cba083e10b9e02b424c94848b9f26cc07487591cd222a4496883d11d10f8694a8ea709325e44a3b4393871a000c317810f0222021c11085cf054e258442081332ce20e4c42f933d319a463c75e8f6f1eaa5d2416190e10bd21a14b568f771eda00ec1f04393800618bc088810f0442021c4b0967101aa0bdcb63804107262534ac692a30da6502c465920f22ea52122e7c221071a000c317810f0222021c17b80411386217c99e98cd231e3dd4ba48901015616bc2f485cd00524c841519143026659c47bb838f1eda3dbc7aa96ad0b9d270e001862f021e0bdcb638221010e010473494d7093252142f1991f0cc12476b5993888c5f000c020809300ba0e34ba09377000662c4acf94c128410fc63ae953e86d328a41b48bbc85ef032c17b977c87db0c24b0394aa85ef18bc1978423000624740438111021e037477980dd071a032c7ba8f691d7a172c01e83ed01c23d9c4b081332ce260847b78f5507e20c5c17b43ed9ed20a9c15f82c51e6e3ddc4ad86350cf262a41f6491d884618bc001804101260a9c1c680cb1ed24ddc001804101260174a8798b11d7a3dcc27f9741315d18be1c6842320a6021c001810f008201b4317822101c22474ba083b111520f3a317c00301963dd40878111008239a47798ebd0c5e3d9c1938a29138647a47b649c39ed2119492097e50c124c72317c003021e04440208e691de6032c1d8862f1d7a000c7b48f75008247a439b873330a2226c7bc8f95239e270c9cd497790823bcc0e980e12f652406087811112ee50ca47fc4a3192123eec0f8fc08f332d7c3cc97108c5f000c020806d1e5627a49218daf02ea4674317970b321d18be6f38d7f15d218bc6ed48f184420d04bf148a9aade) (q (ReplayFast.packedGroup 6 0x88c3b989770e3a3242744c0511cd63d94ba396df170238a44ad96969cd739ac0288f650df61ffc7768e891fd20dcc6634fe9ae8e4dac98a80e69d1339ac224437386e64cfa735cd311cd63d446638f650c3a0144ba381492eee07e4744843923b6648c4438eaf09323f8e5748e91939a12cc56f4e89829207dc30b861d0886479c5ea86cb003a4c64a9d82e10c2539ae7b280512e8e039ca8593149cd339a406380c513c539a65be80c1148d395691e80e69c7b177c2004de98ee2371639b858e9aeb4634be045fdaf5217f26b1d671060d354e2ed863f136a1dbc37c8cbd8e323246a658e568c27088c3094c4ba8425c124e1d09d13860c8c7c54c118ebe532c33a4c07a3be4b32443cf71110e3b225ecd4cb0b852f1e2ef919e8bfb55bc20c94bd0bfa0d4a177c67302060bba5d3d2470b85098e1318e32953f00441fe4a9da89a0d3a53bc5dd0c4d29ce7f589778c86191c87846a7a20e3a444bb46a1aa76110a2cec6a70b3a1a82475c3231f8523a60e994d880a33d9402891792a5e0d844748c111ee123a602891792a5e0d847b894e906e5096e18f8ee480a30d8412d861d0c2e3dc402888eb11d21b9c4ae89ad178d23a6c7095d1182101467b8805104b6185c30e836106e61b2caf68a730d52257472b899311d129ce1b08f7107b60dce1b98a7691d3190cb804367861e0c8c7f8405191c60d845d68a7304b62ebc30b861d084638f402886e711d225744d68ba680a32e748108ba30656175c1948769098e519c028911686c32f647b8435b86b60d9c54f836115390d9e1bc836719792f661318e3097a726748b84a79a1264832306c6e712b9096e4e78f650c1a301c6258c0704b6157c53c8bd31ee25744c708bd8980f18341139305155613045564bd39ee23244a9791790ffe30447b88c910ffe096c2af8c0714f32a0c5e98a789a0f039c4f24c9184b6177476b871b21e12f4e1df919a8c1b2e047b8425b9eca3dc43068bd304b6098c1328e550bba114a5e9cb8117a6312e5e684c1179d3046a74933e97a718345e9952f22f2301ca748a76980f45e4a978bd9a9d20dca5e9c5dd0dda1b9c76b875f0e32238c38e8d308c1b3dc430680ca977b17d4314460db1c2574437d860d2f0a176c31485f3206126f607b95ba8c1b2ef44de89c30c5a183480e4bbd937a032a5afd671061126f64de89cf9ee2238e9d188e32779270e84e8f66937b1bec0ab97271a6126aeb93874092ef3a2415c8ffe9283032c4a093091ff640841948b9c9283032c9d8492b8eba4b0a22fd0a108be154c24a8200923f12fc25d8a2491eb267424b48f19722363c1db8d6291df5b341ec96591c0111f623e902c91db369c8b98d68919b191c88e48159ad60f0440a48b7a08219e481f48af9e160c647f7419d833a5b5244bd7f709cd217e25f9698907b28cc2598d7487230e445c8478f894a37a2043c653010d17a62578dc48b9f12ec2528d068b8333642dfc4bb16b915060a3814314d5067600f819d040112a6c6785f931ed117619483151fc50fbe32e97b687c31c9438c9534871319ccb3042bda8124362043c0c70579000e00180212b9a016c04d80412292021a17bc4b52e450a6625a8d148457327c2548c90810f008404d80872e8e000c01095cd00be08ac9a382988457021c010809b2e8e0bdc04380030042573402f809b021e0104a23972f0456431c1c485dd0de263d447a94768713008400195cd00be312c1b442f780060084ae6808700b6017c020944718960bdc00e8bd285ef000c01095cd00be016c043977b013604448ae810f05ee1bc49f392f1038642b42e7889b26010bde00180212b9a017c14cc041288e08aa043c0210136000c31695cd00b6017c0888041288e021c99882990b2e1d54c20838b07c10a66316822b9f7e3e7cb94842b212d021e010809b000618b408895cd22ba017c02094472e7254b4b619865010e165c2c887550eae30444e79689071a3da4c8985c11aa5021e31696c30c5a5ca484b40218006021c00d8581119a021c17b80030042038416285bf054e10fc2119819044a08842da822b227e210c822895b115e23b2115c6d9044a16ec2a093e73096467411540878042000c04383890222043c42082988713021c4788002810f0bdc0018041087a00842df845d0222043c14c9671010e0fbc153843f08460e2430b86ed0de21b9cabd90450bd2256447d45e9b166428442f43898bba0a9cc0e8beb0c4e467c35b91eb31ea17ccb6a845f0712217a22ec0030082024c02c805d00b6464417b83ef0bba008421e85e90dda1bc400e965d0f1e50940fa883d0b6e477c22e92e511165a3c86982c8907b63d422e478f85ee0fbc2f486f100060104049805d2322016c00e965d087a01640a4928d08ba1264856937688bb4e7422e8edc8bd3000c020809300b2464417b83ef0bba00842df843d087e60745f588b731ea17a435b9377039e117cada94808bd30bdc0018beb0082024c02c85dd087e4a3435b93770b9f070c0cb97fe87df000c02085cf0222024c1f781c726ed173e00180210b7e01042f483ef10820a64a9380288b7f035444c43ef88460bdc21f802106d30a9cc3e4299810e2582010c2f7000610fc02083690b7e0a641118221004203841f785410de21b9c4d987331ee25c043c74541844a4f9ca41894287df03840e997d48533) (ReplayFast.packedGroup 6 0x235c398871f0e5602dca049915293246342bc833b147e095c84f817a856b4ec426d863f0446197c15a53b1aaf20e3297dc27707024dfa95ccf9704ce38b26d8cbb717da30748b789f4912f197c1608223112e4c7246ac8d525f612ec6d84883b15e3e4a387c33b2731136e26d888301ba1c3c13b96f718951c3e06e80df01ae0b1407085d1071a0e1c8538249048e28e44df80290e1e465434584df25711c3e0ea812f02a21c3c9bd96c4a74733ac67a8e4f897633ca441d3a309b611249d882c501c2174485391ad11c2220c0ac8e4f2767334466d83b71675174632e865f0ba14ec613b96f7212d17462e898ce9207481487a937e9107197432f82c501c25f7c1c3838d289a09dc12390a70492258451c8e6b09be4c721c8c90311060e429d1c4db058a3e0a9c4c3b316114d7e66f8d4f07762d9a9a1c343070d4cfe24c849702025c1a99ed55d1f35257eb27933c90bf4744bd4895f2eb60b9a093c127283e217a99ec95f0b620582990c3832c9e0d5298eca3912a21a62984d3eb20c54c161208276a603069c7568b6e91c32d7466c84bb11c13a0e2c28e82a5c7095c1c08252a3930b1c390865d0cbe0e341c38277289a092419d91c8a31f4f9c774918ea59b58fc1c352c783fa07e40ed52c384ee0e04bd652b9a7ce520c463518584ee0e32799d439120a0baa72dcfc504ce38ca494c0b1281d23e6900815b129a04b41aa48f3a1d25104437945889b7197432f82c70e661cb41e684db11e624a41c2948f1216568c3648013004a23e48c2815d1f7523ce26d82c7079a1cb4390873306ae396c4798277214e05649f39483231d23ce79982c689b70b1c39687330cba197c26d88f3125309dc11095a3070d23ce1c295a31252112447944db858e1cdc39985250a3604bc1e682a71e66096413b82210492055451c800f09b660ac73b82849e671ccc390872d071a396ea8497b0874b0cf419f83a50ebd388e71183291cb609747994e238652099c12f8e22a54748bca5d4a53a162447c28e4a51a182570c85c4415882a4ac242fc85f14a2129452951eba3d61d7a7a7c0fd1e9d358619d869890ab018424e45c18b82358442a928d99ba2d8c1dd8d4aa1331244a114b5587662d526ecd4ad213236a24eec4bb19b123864708b5d19b2131c4ee8a328bd3376c2f48dd8845b1d5c1165279ace2614a568d74b15a149a66b483c116dd1176c57845c8fb71d543ed5253a31a28e250cca19098e33ca925c4a9070d1a7e00a85d50d3d48be2ed8bbca41f33d450c84bf19d528864e38a170dbe2882900c00f26bd47ae8c68674a28311248a084429fe717cc40b454ba32e152cb1e8ff2a3b728d44f183b7146128fe6db8da1097e28fa8e7c9f32de1472634c8a38a323532c891518f97ae453a8c4c0e10cbe254439e43a584020e945af51499726278c2598b88a0c725341aa4555968233e42b58d0a833f1c2c8e4815f0aaa25340cf8333281d416e38598d0a09f17642eb85cd20c506062b38180a07f00649fd4ff38d1e46225cbcb9731a9377ec8c8859291d2f5e6868b410ae233e25cbcb9709fa40fa5cbcbd720b50e4648183911bbd2b5e56b8bfb00ee28fa349c755209d0ea6925968b075115b6349856d0ade2cf2349cb470ae633fa1d4c3a9074e1a4cab948839bbe159c2b98b9683473fcc4414137826e068a890d68b298a43a288eccf9143e12fc6875107a20e0c14b0397a2a20f0eb4b7281fd2c0e358a861c6ad0e32419e4108a388a43148488f89ae9fe70ca418a8ff2a0a7229c194984ca09f1d643ae86d0a08b36dc820cdb50976368281fc4f3209d40967ed89aea04720842e15021923e238280ed509103626ba48fc91f3115405e0e39232a01b073c0e195be9a832efc58383b717810d960eb8bdc86bf0d7c1b2837106b235021afc3651a420d7c6c94e1188f611a48124c5fae3e317c5b14ba7802e513a524ca4901822e0a1b2ca2919be0d9466249cfa4a6273c5d3403d9eee3da48338e70806700f40198e10a013254439d47d98d3a1f6272ccc3b191a28146428c6310f6320a68dcd691b4228f46d58da310f633aa5d3d253174d32fe09694aa95f32be45658371154d27264e48a1484f709ec026410580320414b384ab3997e2acc68d4d7394c20d8c58f406b82e601aa56ecd732c762b745144d459c2a140c72c406b820201aa555caab20123514566500986ee0dbc6cd4fff8e1a0f3a672cb2301862802555ca2919ca0df45554d4586e22c02237cfff1a8a1214237500582a206ec80c80289fff4034811846d202d3fbe26e90c29d131cdc9004e6b8d5a1ad42e14d5381be035c4d94d45a01211cc802484390860d6a648cb7d1aee0edc6ae4a59ab6e170c52c8d4497ab33e45be8ae11baa35dc6ae813f24f1273e14985c286e7177cbed435b86b60dca32bc657046912c6c52973d201901468668886809b273c7b280510ee62f5437e86fb192201342f197471caa16044da863f09612f5664880511eca5d1c72a858117aa5dda026cc9100a23d9402686fb0bc23954a0984b0809b3244026954a97ab354c735404d80a23d946488e552e8e160430b85db0ee60134899941329aa1e043fd87371cee2f52735c7370f013956ba38e5499233d947358c910df63a2499892f69fd314541fc4c919cd601447b28e890bbe53244f28f5119224c6436386289923)))) (q (q (ReplayFast.packedGroup 6 0x2c20883310e9626ec3788771054e0b1cc8c8575281250e23a5c38d0823002c3a8821d02921d44208817b0016176c31296370be61dc43a54751882205ec3a886f120a91d46208800b2f2205648b7441180161dc48f0817b0c36104416280e11472188c136800b0ee22f54398868d0d0e1d441c34bd5882205ec16285db0c3603844a8800b0ee21cf415393d12d424d64c3e499f897e2e4c6b283b71b21104608b817b0c36160451c862304da002c3b8865d0bb60d5c1c3944d08221cc43468751ad460d52208c7711b8a1604bc881590ee219742ed861b12a2513451c8623058e1a7c39e8dd90abe267c20885971fb61d424cfc8d717a9257e0e39004814b0294aae9876902b4e3c8b64715b1f2545c9f3467d8e2a0eaa29ec4910ce90c06070938f016e0c02005c67d0016148606e81168017002c4af82c501c20b0c290867d02f614f437886f30dd664648c48ddf0e1617d49bd95f92c4e59541c8903d12c114f6891862d0bea110a005c52102f61c7c773895f0cfa14840bd82c501c2036c06a82c30cba176c00588150eba17c433a89930a7a0e0cafc8443081e267c99048158e561c7ca6592a480171cac38f82c501c2036c06a82c30cba176c07b91f12996002c3ae8db28a4319f4290895f07920b0c2e0cd1722f9148633e8521079a113c06e98388a4305ec13682590cfa1704290895f058a03848229637279e17d468b95f92fba59549d2896123ca415481e8814a0ab176c38c87252ee540f6b418524902b0e4481e907120aa205492050458de21bcc30c91888a4317040bd867d0bb61cdc398871f0e56038408b80db2ee6532c375838127461484822815927cd1486290850b28b24c722e0c5c102f6186c4af82c501c228e4136867d0c4619742ed95f925d239ac28d87db0d2e50aa974c4431a2e0b140708a3912a20b0ca8080db01aa096432e82a7288e4e9433a855b255a0e443ed853d0842006427392e8a88f57e468b82c501c20ccc4b084e326570e447de52e9972e62bc82a51018bae21d22e0c72b02f6186c4af82c501c2176c4a886230cba18143268357112a198c7c18a6f0b81257e08b867c912b54d41c3467d8cba05ec2c0867d079a257c38692e925a20b0c44a91010fae5bd4bab8feaa2034b442ed9101224657a45f585f3102e078c8579841217d22564af867d0b0205ec520826d079a19742ed862311294916922881692bf257c52050ad893a42b4995495f92be19f41e6858102f60a9c1c686f113766464a2381d530f90b9687382e514f1511e33e83cd02f616044af838d13761bc4c8c86f3054e0b1ca4c9439888650e4a9d806905c211aaa1cd6fb2d954f5695582c727563764a1c495f8cfa257c06f80d702f6176c32e85810c3628e4311826d08864d762c08387289a25341aa82ff0052103c0934db3888614f40b0495f82f619f41368259079a0a9c1638dd92d9519f60bd867d0e1a257c6d98ee78c5a5bd43eb4db38cfa257c0bd8db30b0219747f5904d0792176c163828b088654ec773504d8e1a0f2416195709dcf1a7c1c14db3871a257e0bd895f0c4629024afca4102f6176c32e85810cfa0f2413688958c362252470c49b024d225651c83870d3f513417e9593230d19f65208db30b0219740bd86050c9a0d5c1c686d90de226ec7f5867d112a0b141c194e914de5a4433185c127ce3dec7c580330d3d22560bd8db3071a110c2c0865d1fd619f44dd86f10bb618143268357112a0b0439b98f91d5a0e0c470953b2df6312a470d1d112be5704c82489588861b6444a94e914de198c2e093d51ef63e2c01f869e912b43044708895189536ce6d98a409bb3332c9c74db382f6160432e85db054e186c4a88a391b660b1439987370e5a40849ae95351bb23b9c291869729053b9e153817b0b02186c51c95c120520964221966109225b2a6ecc25902b26144c5798769b6716040bd861b147219748108db32d22376473588db135d37668108db32d2205ec15386230bb661f496585a09b674d7410f902102f6186c2c0865d1dce39ac6ec94471b6626ba6ecd35d0b0205ec30d90211dce1974735821f1bb240a42c0861b1472570432e8e6b058e176ca26850b102e4c7419e904d0712110a773c2c7043e160430d862304da19742ed835702b2511c470812725564e3ca4b867f20560e445ea85411dcd511e16385810cba176ca26826d0e62205c4d7833d209a4aac093535da6ba05eaa1cc0af093d50ceb7b833b29052f5ebd682768adb15b45eb5425920a0b9a6ecc51b21d2414a521c243005129066ec8a43097e12ec520541fa1c20b1aa07c4e51f7536ce874852296eb2dd45b78da10ad236925bacb751b6615ac5b94b758ace15cc5ba4b199632030c4fd454b8d1e152aa05cf9f1f7e4fdc71853fb9f363f24243955ca7d71a2c34686ab2cc54f562778159251d47e617581f9029139868fc8596947f19cca9a417b947e05ec3b88e610e62163a1c5c3e107154ef63b5877e947f05ec3b88dc502f6038413b85d108925e44070923d0ee20e1c0ac82491472478451f916f0e621a2c9ddd75309e33ecc2788f92a763163c398916fa7ce28fa84fd7df0719136e1118245277505ee0bd84db056b0b0c08b417b89b609fc1ab8449056a427c8b7817b2ded45be5f38bff13de45bc5da509f88920ad426d827702f70b0c1608dd91d5a) (q (ReplayFast.packedGroup 6 0x3ba48425099a0423ba47648e9d079a2702842ce311d3a3cbcb2850799c163b342178ec294833efc71882671481419e852802890c31aec0b488610a593f1677490209e630cac75a43ef87de2d0e058979120423ba4a4183c90e6e43a428f4a419f863b2493d8f5c924300bc93d48978ee22544b50453da95a29021f7c38d07de002c2f18401008a09dc0079295070e0cec12083cd25a24eaa1f7c00b0bc610040228277070e090412483870686429c00580b129060fbc39687370a791b7e5a18a630dbe2ce229ecfbd0b1e15b21f7d4830bc616044a8865d0802004400783f9252a0b1c9d59915112e461c0fe91fb23d61dc481042e59f663ea47de8ec93062248205acf07210a13ec83c40b18b02002ca1d804b016202d4172838d0bc60ff41e68f3085cb002c058804b287614f41f786f30dd65ddc10f838302aa5164094812b06aa216417243ef8a7a1604a8483ee8a7b02c41c6419f8a7a3f1205ad445001502c6005804b0bc6100405883fd0c46186c13682710b020e1c0cf872d079a28e405a815528b258620cfc04b0bc60ff421c804b0bc60ff429b84012876160432e822d2f22417c51c869f033e5164833937b20e3125c0935067858e42a46ec88e09f43090c4c7417baf52436448140b18162002c29b804b0bc610042c0817a8e870c6c7b0453d9c664fdc7d0417b85820b1432e872d079a5f7c05a815523921d7429e40b18b02002c02585e308021974bef943b045a14dc1fe838720ce05eca2c923d04ee002c21d80b1024d124e0a8874282f71f6c2c0835502f607ec0fb81ff092607848725067870e429c124905f8fb64c720bdc22d0fb6180c98e400b801605ec82bc271000541364d383ab0eb24c22822c1c9037a4572759c0112ad1172e2f685ca8a7b04a40a8853c914337545708d77114234ca2e5c5cb1d653f7ec7e851a873b0cfc1ce875e9d0b3d3c24e4dc589de220a5fad8af1f2d28965128a2709863452512c4c509822892510c08f31c625561469424912b05d48a544938b025a4406b895e883b0cac764417b892605ec211800b2d861d7432e865f0bf25cb445f841d0ce649b45104493892605ec00596c308462fd229ec38728b259b2249c53d09261dc432e91e30e6e038432f871f1129124e0bd96c302f646ec24987190e4a4ab483344938016197c32e817b0846124c001853d01162554292903d12fa415c26949558016197c32e817b0846124c001853d04d6022c1ab8387318a23e48188955231d22fe2fc936c8a7b002c001826b02f6108c2c0865d0cbe52b43b8853d0eb65b0c02f8821083e5754925453d82f6002ca56865d0cbe108c29e96c282f73f7c6e28e8502f61dbcb3a950882f737147ef8e850016000c135817b117e1dbcc6791e30e6e0382742c00b000637141358e8502f65b9c822865f1216267446a5045adce22fcc675005897625e27efce851b8a002c32e865f1fbe16043b797df2b4648f40ac87330e624f4c9804fdf9d0a29020edd80f03b53a160bd84409b8b05ec0058003054e09641358387065e3e7c7c98f1f2d4a4f944874db39e9e36bc24c40b58cba197c39088948163022404780910b0236cc32e865f092e12746e280b503f202c47a793d126f643142be8df703bd371613582c727aa1c3414898e30332180c3698386871316049e88dae82f7002c0bd838917eb62fc20ec65d0cbe523ca0c84a887131dbc32e865f0122242c2c0973b2f8905ee005817b0712000c6e2821d00161074b96971917ea25ac1c34dc580161dc402f809500865e449d84c9191ae3ab42ba982a8a7b1dc4249858e8713002c001838902f6002c32e865f04d614f4b8c85f917ea2886aea83868a7b0e24005808b04b205ec32e865f0a7a0b1406a8111021e038474289308a7b197432f82a709263ab414244938e6e03845104389948205ee00582a7012216040bd8771247a5e44bfe858f0b2e1cc40fb81f900060964135808f092642641c480e330da61f21c4c2a72d950246048800282f7002c153817b058a1cdc756800304b20a120bdcc910016000c32f865d0b025cec2fc800b00be0a9c12c826b011e0e24161817b0a7a0a147c984651f510e262fc82a7058e0e2429e96ca87131d741c4828d20be51f2648c581192236ce32e865f0e421cb444a4c918016000c00586d100be023c6d98dc5024d1b461358002883b1dc402f86d1058a1c84b37841c8da31dc432e865f01c228848f144938e6e017c32e865f0da23244249849a9d0b04cc510805f1d0a44ec4a38bf49d0b4dec05a815e9bbf1c948614dc5801602442c0808f04d6197432f840d2f7e4d7451c4db38b02197c64881268da31c7c39586d110424fba648c2c7081a4aac4a88301093603f47a781992755288638f872b0da220849b6400badbe002a4cfc41126fd217ec3b90bf1fc11d46a1b8ec08e9709b4229441b8a3640f42764411a3a2104207fd76f01fe040c20d441190be5ea42d295528717288450f417b85d250940b0875d20bd002e005923d02f50cc647c838682f705ec00585db08220cc431496f50be61dc440b858e8663002c3b891e102f6002c32e84110e960cc42ed86f1306e0e2a3a5c75127a20b140bd800b08220cc43b8865d0e963fac4dd904d2d423e0c84693e723b6267c6484bd59e4e097471c4751801637a43a844759d0a11d47ef475182f6) (ReplayFast.packedGroup 6 0x1aa42e8929508024cfc0f1800f008a09fc13b96f71b62434c25487130706300c9589591033e069c2b38b1285cb4c8400590cd0e6217842c0838726ba4a5499f86b72596640c2d8868b23820b929aec65d0b024c842f083e11cd619bcbc88126862f3d547b383171d79066600f819905494d2630d824504e94cfe94a82c6a677450ca0f51f3842647cc08646938d2614e2990c0210162160432e865f322d29b60d38a6ca6133aa422153018cba4afa96dc9b50dfa185c41c4c8f991e49447ea52cf881a63d2964c5cd0f2d419e17d90668c231734b3b8610a14b188c37d4aed95da2bdc25989d09c971ab438c872524a534f672588a2940f281c69e48d5a5b65e2a250c4a111a90e269bb8388a12342448524a8b81662a2a943c7712d413fbeae598f29c131d4c70444e382024a1a0cdc19b09c515ee2bd8feea30707f48c140b98c8602e2916c2252459476611193ca9d3708649a44e258bea3892666cccd1d35473e11092ce9b13034c6c451cd8eba56b28e4cccd305d44263949612a06b088cb204f5383ea44224ccc3b313313cc60568f529c131d6cbc64a578ede5ac23c1c4330f0526c652b89b11c113c9e2ed8eb78c36170a68fd78b28b23f52647d78b217e3f52503c37d1a3d103e2078e8490a7214c5038a0d0966323a755c3bb17412d4e1e28b3707722d4a0a9c15302a200a2749c781199f311c4fe84c71889317e5148aab13ae131c8e44c5598be3152665c56b165d31060618a0890db18fc81a923e8b073e0cb598c5e85df09b41358448857b0af4177445d8b06641a1c5d68710d900868e78c4132560e2c01080e723b21172620c38b00420564bc8902107160084620880720a53106010838b1882012ca2c90529883473c010838b02b213bc12c80e7084631042ed94130f02220a620c9c304ee429c8294b9d960e2e741de8bbe8dbf1b7c7dd928f223e461c4c2438ba39e0e2cc958c4114520e34b604c4187160e34bc54c359e623c9a44bc307060a04d48be438b8716225655783871ee10e2e8e788bd112a178c44b84010022008407394131dd240844b684eb114e1dc4514866131661b5461a835707163aaa61acf7118671e046384897a39e178cbe58581112e40848e797cb0b02178c44b83f70cc218f4af188bd135e5e2c1c3833f102e147c09c886e912b096401091cf08463ba444a93e70dbd261659b8ccf2e6e30da4b6c7710aea261236fc0e7168230fc66f8e6907864e6c749438b8dbe0e2c0618941818230ea453cb41187e343c67c8cdf1a161dac3cf4895ab323f12171c0c513b503966658fd881730b8cadd4021a39e02e401081c7008e4f8c0ad8865117a550c2c080e50bc621be872812681cb02e401091cf01ca071c02393e302b6219481040e58172008402391cf117a3adcaa19263287e3f540e3804727c6056c07280a72b6a228c2c08387112a13b44374021a39e229c01088c3871a0132453d23d0172473c45389af2041229e9f188bd060e0c2493192d51d6e504c0478c348b07160c46184bd141d160e50684bf193d02e68e780b93256000c22ec38d128102e68e7896d0b064c2421180b9034748f481040b984b24b443ed90af215216047ea81a3070e0d541208247247e255c4538781017251148598fe109fa4fea05cc4ef02a6054401480b90c7a19842f1845c92db160c85491cf261222f4a1f9263259225b41c6930092db473ca0985db117a42fca1f822d12da003c02193050f9925b64708fd9016e25b4c4a4583a39e4c2445e8581287606fc0e5857d232e16142c19201305630cc62090532041310645e943f025a42fc931896328261f3461ac5db260930ce1c680cb1eda270c7b48f6f1ef247347384181986a310461d8c3f18860604619531d848255ba984c1e30b063f12482c90512ea0baa8f5c0cb23d62aba980c9c320414ba655592a593ae12f4499526d8ffe467c2d550a3a1461122199c089048e05c419951cfa39e02c44e1524ba6760eb28e7c0b11ee224cc8e789d6a3d747ac94d95a725421d643ae863f0c4254d2920d1d1024d290e1468a428a970c1c0cc83048a17142c2a551eba5360904146827306a6023c4a651db8c36092413c51cf945212fc8e4d4ff19cd3aae7318eb109f63aaa29ad57d0a693a462b49128907b20f46bf417d82fa3a428c7c5e3224a3a0a0c9c40d0cde125a05cc1930171462667e8304a1bf18ec86f96e519fb0cfcc594b45968a33f258ccb1918192d162b1857116892d0e24d84990cde107a50cca25143233d2058c0b10016178c5a183f88d3f188c21d92fa81631a7c1f787372eee1a7c39b83c907de1dbc32e82c10162160400585e32042049c8e891891896520c874870f0a3e100402296faa313188cad1469f8d3e0fbcbbb91c88d3f002c1f785810bc619743b789b5239215fc91e8575252a10041fc9357058e0034a0495a30292205c7f584390c4607e48c7838309321a7c8c48f82a39302c47e2518f85c248328c4d6fb239e300a8b7cec91f8614047de514ba1b254ec99f4a27944e5d94ab250e59e9e267424d50c3aa620772513ca1d0956289a852c49709320184b1743ef871a002c2f183ef21330fe4842d7910a792036406945687df0fbc30d800b0162197484297912042178ca418ee92ba6506a842c00b07de10e4211826d04b24d1c05882a7252a42643b8858f0e6e))) (q (ReplayFast.packedGroup 6 0x4eae410841e9b5b36dc6d68da096c356bc988842096ab4ecc5b083c116a90aee30b82bb0fad37ce07085e72011224ec2c935a88a3224c6f942f785ee1142934d26919d54e8619d93a127e54e6e905800a8dc3181c370534bac6209f29a4d4830b9d492e7c08f851ef643e47bf5065878230fa720c81b291239025fccbf917fe12945fb4dad894a36b22ecc5d920c93aae4d7924a973b0884034802887732e741dc8eab1609492e8d68984a2c7038492546378cea18da632c96f074d315e6328b29076e315a83ac5a520e945660708951323102ce05983a31aaa2d7a720c3a7135e26147208c38a12f53ec3af5073acae2e62812cb7916ee12ec5b7501d9c563c54029901c96c359cc5b0501d9ef638acc1f8f869fbf3b3421a8e0a9dff3bfc59283c118c13c16a5d934f2ddd3bfe1df83c516c13a5e242859a9cab12148394e5384ee4aacc0a946e98a331441dd8b229a73246c9a84ccbaf1220063aa875924ba145c39d45d58baa2002661d16309412d4e5a989849937311c62284c118711d267df87491c61322632d8e528b9f50142e78cc2968b326c6658c888cb72d1432d4d13895634e217bc2f7212d3246c3493c9295d23fe5bb8d6f0f3e36e23e2c7c51e0a23fc64f4a8b840259c45454b478bca4da232dcb471a2615ac67f411392c2044a10ac65b042911f632d847d041a28da5cbd39b1f3124e60ff813b1e9d23ce49c83d090bf0a4c16446a183a65a4232ccdf10d4111f632d8215159904360f8810c888311e47cc439f873e3d42199c65908fa3a5a18ac2e522b20bbc138826b062a23cc22083330d9264a2199c5e10665110618a915905de09c422086c92f11110618a915905de09c42208c5f10bd23ce18a915905de09c4ac7915905de008418a8271088237a442fc40b024d1b7e9a58b968b9717642e68f9689b3007c26c894682df4ac40b74315a2b20bbc047826b04e20964172842311e60c5436c838108823bfc72a877302925ddc6928de903ea056436f890b0e62217c812901d0b96007c64846df9bd21cc436f4eff8b023bfc485876f1fbe1784374871920453bfe48f8db1a76a3e4a2e5cc350b9608a218ac31518bf1dc42c787158e62317a18ac2ef11e64564047825908463e4c38a85e10e661cc49658f831f7a3d7423c831527691c560108fdf0e2a231a479d15905de0224135827105ca1604bc888f30702242c3b7978912361ac4220882b0eba620c6d893ab0b024084a41934908ba377c39b851b083637dcc7e84572b69377e436878091e713bc8ac82ef011e022412c82e508464fbc47987330d5a220c2f085812f96504c21097cd0f024f8c87248f3a2b20bbc277808f04b2108c6ef80210e6e3bfc1e588f324f647aa9f7d15905de09c422053e58dd23e327efcfc324f60cac9428ec89dff3f7c6ef42efa2b20bbc2c1c62308910cce965897085df0b9417785e11dfe4564224861b05de160435697cd0e62108c392858f132639ac39985e123b2437c8c484ef04b20e1c8108883024e160c7eb83331212054a9eac5e11dfd4f2ea09866119fa456a9d8c24125554eb6705832b1c710bbe010873722b20bbc12c842331f25c0c7188f1f1f863e4c8f58053065649ec9d68ec922223a7277dd4831df54eae915881aa74b405c996538ba14e520a9aec40b11e94d262c080e711465c240a94215842a51c2990d3e30e254ba67af831d1f9149ee7e1831b1eb947ae9cd8f92a3834e6c716501781ce011c80b4efba7363b0477d8f58a2b3456417290d0a2b3000c1c6915912161c6437486ef0bc216042229023b166408a88ed0b31c3930de61b91731889434e0de81549dff22f435b4ddf98be14926d8ceff05d90c5e18b8f9a98bf1cdc0104b098da660021dcc3c507722c2218bcec124f63d62172c581033e0c5c399865d0cbe1cb41728c5f0c464e2a62fc19f05ca1cb439b858f16334ba47b84b13801a2b2600c840e956f528c53349e7956e2b222f5c5eb0c21201e12c82a70acf108c4414551900e154218bc19f0b020c5c2b385db0e6619743968721223246422b3c003033e0f3418b819f0ffe0b142c087330cba197c396938b01965b0458c8e70862f067c172c7330161067e2c093210bc2197438c8725033e0b942e8856713ce1adc9568317267e1004170804504e50c5e2c082e52642178432e87190e4a067c2e8856713ce1adc9568673062e056454ed23d024d0c5e2c082e52642178432e87190e4a067c2e8856723d6279c35b868d0d160c5cc10911c93cf19749a48e6a8acf160499085e10cba1c64392819f0ace174672b89b53001159e00182e5033e4c8439287190cba17842c091910ace17441f086b70ce61a3454e910305c242e499f84448e27011c0ad45d185ca605a2b3d3210b0212a66ef844685cb4c8438c819f0cba50b439287310bc216041c383e10ce6163c093419fa64219742f08581033e0b9472b89b50c2e6242172c5812642067c17287250cba1cc42f084a90ace3c9c346834d03ee164c7b88f83063e317a2b3c5e10cba51347f287250e321cc413e8275011e392c35b868b0d1a20ec8e5834d240207dcc6b8593265512a60cf954c85cb067c99085e1000649b417290cd01963d9c75e832713ce2f3c25f8bc485cb1c643929191000611220cfd3210e32197439885e1054e16041ab800b219a0b9436c86f10d62) (q (ReplayFast.packedGroup 6 0x3ba42e740a581c2036c00582c308724a54a808d172bf2458cb2a896114720e5c89b813b30de232c348924480d74a0c00080330c36188405d829901c209b412c806b0e82433c80483870abe61843b087551a2e57e469e835503e21d24a44946f26aa3f648e980d901491d2621187c530be3f6c441441981f24aac52041f1884610e46988b58814b45c48ce85cf1b0a2bbc0dc98ec80d70004019826d054e108c0838fc31c62440478f40338e92157c000981529920a641368357014a01acb938d172bf2128407c92ab1ca652a49919489040630dcc3b890b006607c2035c0a50e92157c000981529920a64136835701b6002c16483871a2e10649559395230e269c0358fdb1dd2433c8b88dc7229d106625080a580026054a64829904da0964083821d12421e2cb9385d9070e0294a3780f7083202cc4d787b2814b6054b93892122860874a649489243a52ec05247b3a7ce52ec54a478b843a0004c0a829901c209b406d800b05920e1c68b811b228a03d482693948e930a6400098151356000414c94c900161d0222cd3e71d923f0c19591ea86d34f9cbd34299822e000414c861b0c42188c1b4826d04b24a0c68b84590432036406983cb03b237049a490e922ae61bc2918eef11365c3222cd5f91a2e4a0c1c3835724860f3c3a4833f05fa170c3c593cb079e0e6417e92431e56236cb468bd30cd6116422a87b30e5e4caa46dc5d90846041c2e787c52dfe385c9f3950d18691e2e1e7839924863cac68b804929ae10e40b7840121ca47248af851f0e6e5c043e24749879e490c3a4915b06aa0124a09903517ba3f642af9483233a59ea14cc00106d21e2c68b95f9129a00041ab826d06d21e2c14c86190c3e1bac68b94c9248625444ae95e327ce5b7cbc2855f094203e49558a41133a25bc46d92f91b6a12ec6db429980020da43c58d172bf20a644a6c2192952128214cc369000209b43c583cf05320e64729934885330da400096050f1653241d897012dbe0a64592478ba99208744908e252b321e2a1b4c94d08462f5c1b4494d879200044a686eb0702187c30c928317ae0b141d883572bf2315c112911f12760c0cae28fbb0a7200642af8f051b6a422c6b64c57a9065b7c9d1494d8792035406d8001189e0e1c4a6985925062f5c1538c57067e43a4184853900323c14c3e4c57a90603fc9d14c2fa2e65afa5ebc001058a0a9ca648423087209645acc10715b33e7c71880551c7e445a54ad1c11e5e4452052d19d0149248610e92169223177c1fe478ba7ce52ec6d6447388e64122240c6610c7a2f4a0f8c1f1090212eca2b940489032cbc6368a95193e1e2c09f876b09025a14a33478b98da2a549de8c9e83e3041c5938c6312222a446178c8b07a21dac33387f10fea1fb4aed87a10f561f3c0f8816502c654443c582da92272b6c25d8ad889bf2e142608b8285330d5ca168c6081ff03fc25b829881ff33fc2608d008003000408b4065894222ac4654001800248f406e821904ee345cafc94f92952137c48983810ede4b0c07f80652f96498ca4497a3290630f2489c2772716173a26fd23d07961c3c9a440ff92264b549a840019a2e09dc26f876f070203fc00092f11e5624842c18b59043a45945eb811b00ca4dfcbe591831c812d6613b876f18ae345c13b82451be622f41839187254e1282490cf2b25e257e468b827701c2012407489e912fa02ac10e917d060626bc490937f2c5e5f742e7492180920914c3890cf117a45d226fc0ff0002137a485d6bf07820efc247902489bf09dc68b90a7070e461c4d78985124103fe00084df079e1c343b7838104ee463407f93371216542418391f1272d03fe26f8001079e1c343b78d170d0602ac13b96e10ebe1b241c0918d17ae2d643a480490b0603fcbee93488e9354743a44a4181564a223a4c0e901561a0a26fc2771a2e00041c3833b04820d0c1e7896f0e1a02acb708fd90ebe45c43b89348800309dc1108749000207ac3b7890b24a64d42000d28304ee429c0004397872e1d04161933f09be28e23a4c27707921d24853890b28d91d2615f8277250600041c0950923e24dfc223841fafba1282000c2770442345c91882a7070e0cbc1238343049225848ca94831d7e107c2118107148200043a4465b8cb63ef220fc10707f6137428384d9083e520c6444f578b4a16a4aa443978a0e509494a85a7072d3afeb7784492745248619782591eae38ac75f89211f1551f66b783c316ed501625d9404a8f731fc25d8c7ca8e363c47bd84791f09515e2b88b3097af08748b28bd6a89f17e48fe5439a342002a247d439091d511e2f1800a98c331f48458c608bf317e4b6d5439896a12dc64f542d98e615c463e542b88d23eaaa12c50708010606a418180a83f58bc12b85ff20611b4e19d8d6288330e1ca12941f0da61062a12c387283e02cca5e835481670cf4059541fab5e05d4059c0b3040135365988573192d315e0f5962296cb1d6c3d891f096b30f3c978870d2c450ed662b8d4d16b20ed45b24d4d877a0f0c6a64c518ae22d125a9cb3716a631444c2448b9f7a39e42458fc09fbf3f7c7604dc79b8e5022a0dc1eb2f094f2e39697cb279550665f5935a97af345c5eb5405a2e631ba6f5cdeb094637ea9fdc1fd2cd65ed29f7c5e72b4547fe2e991ff278d08f611e8ba8a7931c349d9c7710e75) (ReplayFast.packedGroup 6 0x2cc43b58339160a0de41f487f110c65d1cae78b3286732c8c1078b27165a05a462795d730c20904592823b163e35cc36183390fc220943d1840503062ca4036892099935d1c4ec4b279662313c6648b2519fe2ca42528b2699ff102c97992750939332e25c8b2699932cc425b8b26991305647644c4f99122cbe6278b2e99131d5c5988c89198312fc5934c89a3c22762630c40b18c131f61b78b1c98c31d5c7304c57a14a0132627cc4f164d3156001804c989f12ec5984c359b7a45cc6b84c118c7a613a5ebc3c724252f46042800295ab48a4562c003022d26de001811a93674c24224415b8cb61d7a012c013004a056a4cdcf511166410c181498b86060c1400f8d54928f4284608493da7226302421c843019510663f8912a803b000c048808b0832187c1fe801c842f085c49e8d7c842f085cc0149259afa2b9c1b78cfe920f2b546b58363120e34ec695490795aa0d8c6a18d131a59007600e887f81224a0c25046ed81221282101c503120d007600184190c3e022c07c801d0222080c37386ed003e009409989470a661aa4c7a46ed8832080c00e80030dda24c44d697be8ddb007407086ff000610644c58225250609c43ea887f2d59080e001827108320244ae897dd317e4aba00ec0f90006106413894db2bee046410c801d040657440018419003a009404897dd317e187c30c895c8407009430f86e70dda080c8b891df21423792101c02527d6267200ec00304e24a0c20c86190c3e09bcafb801d0c0a03e408c8203124a000c4988909257e395cae8494baba24c02492c99b01c22494326859b0e6626cc4a54925a3ce24924d9c87f136d166e07083b1110a0cd220fc59b200d1066048928308324f3cb1b85f5083d106620c89ab00051066941800304de022c138841901f22b14b2d849d0eba2e5c4d98353015a57da5cbccc91a6e12ec6a34ac58832000c13792ab01224a0c1389537158a33242608d46883310649a38091189e000c1378271000602145e882cb021e04445cb82ca97a32f449b9893297a3000c042810f02222e5e4b08393155d10660489283000609bc20c92ab0941106604898152e4e4d1c941800304de02141388b5909425c0407c8fd908322d0c74c8cc72ade34da5acc09125060a6227ecf691ee63de427e859a95b30d8c1b78cc0952b556cc304a3da3ce24ca4e7c08b12fa24c40559888935709c47b8497f8c5a197c31485f30ede1d7c38c86f8929b1d5cbb3450b8122485a27bc09b00990e6e2ed92bf279d05760ae897f0da25ca4b33828482bb415c4a68f9304b25bec4d58fc302ba0e6ca1b908909ee108ca5d8fb3252e142c379862c87373f0c194927b20d63e0a0aecfc31f2663e4a1b832924f63e0c825833b1e1e04b41cd800d2126146c0e4815c935717dc89f43dd9f7e38c488687bd10063e4c1ee84ef2dde5bb42d489ab1f8663e427b8fb3025e3bac9ac96ca9357178447d897fadda5bbc142494dadbe0a12494c75f067e5e8a491c0370469020601880809217170c5e8949290ab4dfc42a8256920736a451e84b31b3d239663f8a03098e31f22aec1350ab9236e7b082671c4d09461a182509003424c4bf478ba83a2e5a34fc343212d019695586732969000608b8001006601943c583810d3e086406e81d503764514be591592f5a187c13b469f808e517c07482c32872002c31184472bc247c434f478b822e1d2616288e880d74cfc0054065806600043c586230de6045c68b95f92e8e01944a680470c3e1864136945f02b240a4074945905921d240354065822e5d1c0e986ff02b240a4c49934f00c91e2e000878b10021d040ea8116900320043c5c03300021e2c08b81591996517c02380e902b21124ba38381057e09dc4cf876f00c91e2e019878b0001078610c920303c1200601980010f67075ca0d478b82b207ac28a97848e9303dcc3088e51fdd121e0b382050ec6568223ac04b122100ce019811688db11d4243846d1d0d196e32382a08a6f15fc3a04489a2a20cc21cbce8109123e6a198c75f0686588a019c001008e00cc070839704da345cafc865b0a6e536469e80d303aa054c3ed83308a6f176c070804701ba002ca1c945926e214dc30d905e8cb70004019865b072e09b40008033008e0374a2c81592bf20e1c4008354872f00cc0708001008e0e5c3a494d91d46086406981d51a3257e4a7c8277023634f4a5492d5214e24a44be8153074e56d409792950b9e637462d924a8e930e5c01980e10002011c06e9447001650e413b9459287614dc223860120bd0e5e0198001072e196ea6c81d50e810e5e0198001008e0374889902928b204bc1cb84471a2e09dc1648601070e4c1487a888b3206248a1cbc0010066011c06e945905920e5c68b8387260a222cc81848fa2e212821cbc3e502b10a66247947b18e507c662a879909763172019c00103a6536416282a7222604a40ac84ef2052444412c838707ca00cc13683552b5e1d745ee85150ace4d3c20f403383a644440ac9113025653641f28387058a0a9c097825904ee4c1401984490a2a057c93d865a8067041c4818e4d15b1000600080330c46187c37586f303e262cca1c866083e3000401986f30c3e186414c80a581c24022035c6f301c2222c3eb89cf0c8e4e52019c1170532000413680330c42186c941806b014a038489988bd17a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b241669499116e3a64c148ad915460ecc5604ac9957a2aec06e84bb30522b64521c4c71399079629089bf155e1abc1e6957f032603840f29890937f064cc50923d1556150c06e92a48a871484a00453995f214e4c1298268a7328a41be8cde8a4348f40f084a12fae14f20f0c2e5012214841724115879a14e40f082e501ba150ca1d81148a8714e40f082e501ba0f349638e8326ae591a29cca4328024dac29c8193247a3ef47e08fbf08fe5fba29cc3cd2802290c2f290ef19fe4dac9968cc90a1a4314c6b925d0a721ac406f80dd0d362534070923d024e2b2424d89bf0a86408452d838b1f7a3f047c193db08fe0ecc6af4d1392ea592a67fd0cd14870f3416883cd14861d020cdc3872695064e1e6819f03261d040cd8a4383aa03744bfd23d1f89258e070876f0c32187c80441df9a6e3dc20c9c19303370f340cf82d083270f34070819312c6188c0cf80df01ae25fc92e819b03be290c831838697b3049c205916c9487064c4b18623079a067c4bf925d0336354caa6430b871635f20efc3cd01c217740c989630c361a342e1819f12fe253406e923d0592217c8cc944103be50d20cdc5dd079a03840c989630c36067c4bf894d01ae037c06e923d0592066c34685c32332217ca20830b03bf06440ef81f911c10c2e01482470615066e0c983cd033e0b2413689630c3625fc4a6925d01ae037c06e923d2b1a066c9bf82573206018424f81268337064c1e6819f12fe037c16485dd01c2258c30d894d01ba48f41478a4305be170c0cd940911c125fe0c9858512c6188c94083cd033e0b240c981c301ba258c30d85dd01c248f42e18bd90d1a222c339812692c7067c0c983cd01c2258c4bf89770591258e1e68ccb12c616144494ccba47a14f24bfc6a91bc9258e06e801d2152591a0cfc19f01ba233600e8116833f0f3491e819f0a79078667f920a83270f3466581e101ba064c32f800b033e25fa0c9c1e101ae037466583cd01c248f446685dd032607540e381bb129a344c3168d2b12c6428a695c1512831064e1e681e101ba23342ee80e1247a064c3548d13135a25d4983972a9a27038468990f083270f340f088cd0bba0384c0e862d2bd2189c5ec85f501ba0f3491e8d2b0326049a695d0ad228525a63aa8968919b23341e682c8919b078489a80dd247a502446690d9024d344e4dd853c919b07841e6874103aa44d4aa080d719960a9c68988cd26a1344ec0e862d272a108c968968b1f76307c1c6901083c30f340f085db05a132f617282d083c30f341688cbd0c4e17cc31695e9079a067c40b801d03c125fe76b897e997b0f3407094010cba26d4665800b0ede1be43b780e11979332e1e6923d1996161468980dd01ae53240cf84392a82253428686b1218a607423090709a2716142ef83cd1d06146402593470e820ff468982e49997332c8d14bd98e4e1c6c8ef8bd89a2704549b8937499ff51ac8c74ccba68e177c1e68cc919960b94a2293749997177ca008cc981be1002660d595281d3286029825d0101195e2e98656989f313c63ed3e3061131863869560989f430c0f14c419ba63684609c4c5148d2cce51984c51afd2cc613b8ca0965f177c2294b2d8b5e169c9409222965735dc6ae83b319f12ca685b8efa964f1ce458287090e0e3792592d48323a22c8e61f8a1f1946342c590cd0f031e335258fcc7109f92c7613a800296370a8c2d7864312b92c16994873894c31d741168f8d12992966bd280b90ebd276612c80030ffd266662384bb187506d625e8c3a821307bc08481b49293310464149158f021b0a486c00112920e32468c3830d9664a21a5c34b24f1233e6388f708fc3228c20b43a5874a358a3bcc5a90b4a40fc9f9474f84fa0132361c1e3034e009a202d11f263e4af2177c3e320f5079e7fb8ff91ffa43e47fa41778ce64364a0482ea829b318467f412184425ae2068d7b102ed028e364875f14b2079a013c02714c101ce34081230299009e0138b2e80df0de41ec4027964603444ec8405164631f406889d90fc22c9c59682ef0d362c8c37a8b33004e31f406889d9041e05a43f887a110464824296806d00ee100c5828623088d009e63e802716362c9c59680d113b203b4107816911a21d1c3a786c10d8624543f887f50fda1e840f987cf22fe0b6c051820f02d2529c904812100de01dc039877925891bd610786bb06fa4f72068cb3107ca2c9c5968169163a03441b7802285df0bbc59586f516660564a998b1c8deb332417786f506ae2c9c596816916622c8c0688022904b000c71846f5880a429462a440599962c92177c3e513b233045984027964e2cb40b48b23041e209401382ef0ece2cc41f487f10f42208c4318183264e571c03683398806181422342ef804e2094202833913b22c8c5938b2d119e2ccc3b98623121a0e0458f8b1d16522cc41f487f10fbe4aa417889992c5207ac37a8b2105de0ec474a979116550bbe8d593b3136a178c1774999880a2ccc5918b310ed62c9c596890d07022c7c58e820f189e505438089990e1a2c82594c26b25562cc42598b28921b10144128b33004e429435880d12be5009e412840516460d5c1be8d7316661b2c0134825964631f45938b2d164a0ce44ec8b2302d24b043d087f10fc324345984405867227645828b23164e2cb40b48c1316610ce65918b27165a) (q (ReplayFast.packedGroup 6 0x40c47b98f6716ae1c348c887710e4a07840ac978b0ad90e6e0cf860505ca197c32e864d0ede5d1c10b839b132e166c4b3439b8c2e26d44ac86f8833f067c743839a833f067c3268d69001604545b7820906ae19943fe8ceb0cbe0ff4008912507f225e432e82290e661c643928e6b13223b6c584881a8ccb002c67597210cbe44944bc86050cca02c40008bf728660e0a332c6052e42197c1fc86b11c962cc21cdcd69019e2dbc1048da90ed619341eb87f3109e19dc33d86650736367a33bcda912f2197c32e82a70c0a32a4399991b19d619dc6d58f950c1244942d94ca99ece19de6288d68873736a44bc865d0cc6199c33b8ca90c6647441cd82c11f0d3a1e743800b019e49a2743c11524d1067e7518d69033e2dbc10486051b521934743888519513a8e0cf92689d0f35a40cf8b6f041218146d489790cba193493495fb0cc619941cd8d9f0bee4aaa3fecd691b521ff46544e83917a44cc4c991709d03178c7538bd29cc30a9c37680f9012204643c096bf04323f64812917111ae0f0c5308da70abe466a115d0ab0455394e07b897a9c8b517c9164e4186de33aa712d46b0015386e21b8e309be713bc9d74af985a2405416547b7adee09dc5d24633a55618049724577808a2be223bd2ed0aee49f4200442f8c6611dc8ff4409886e18aa040c26700aa00c40408235222e4fdc217820d0f6a1d8c9d384088f0f1f5c026462b8b9a19e424190dd278110d612c8002847f09842f68053006251443da90cb047e1edc3bd87bd0f0e173421a944b00fe183c65087630c5537962ed96371fe618926e3c41727a6016402d932299cb339406183b713fd36d687f827698a333ac1b78ad2968b009c5a28c51228d35f62788fbc9ad7108c7824d63a4ba25344ae4703a52a0c5217ace7b05723f1a0c6c70305ea06326b0d06306aa036c896416f82de13a26afc0f7136d296618c8e6e89ff3b2427f8fbc815f02bc52c4c5d815e02e432d87d6951b125c05c8498825704ac8694a51a2e226ca51fc73d15a922060488448905720ac04881e10a7520ae4158d5e90b3178c224482b83c202443a9c72d12191cf60f0809103e21cb448681f103c20b14440453b800209f2233c7491f29104e000838c83e302440f8800102c21f6c0f0989c85f3221c57741f183e2078444041f183c22764048827d02c2197c07097911a2e07c451c841328ed07c6116913726f645c4a3b41e182c2176c0f88ad5058a07843b7882b22b107860b081f115aa035406d82c50a760b0c11691f101c2078432e80912f22345c98982f90c363c9c1399137107621545cb94231aa6404c233901a85f302442ed82f924da5f74a3b453b81c219742ed8091000214ec31bcfeb071914ee2d8915917d5104e07c92ce83e318dc39680e10ea6058445e913315aa07c421c903d0a4a3a8c2ad841b08265ecca6c41f182c218dc3aa87530ede1cb43b885db28261cf456a809108860fdca76803322665c9cbe580e1313e345cafc855b0a7634f4139825706a2457c28f812d2f6607c47c146378c6e1cf40488623006609ca39ec09121a2013231bc8bd02c2216439e85f70442176c04885c30c6e627c08b8d172bf234f4a0f46378bb608842fb85c30c7a2f4c42c89930ebe058439e809108461b541a190b9022e1d2499243b595de36141be845082c318dc51f81610e3e1cac8c6873701c209b48c890d10dd628e400583830a0e35820b0ca3f0bb61cdc07085850afe058445e84810bb6504c0488d1722fa0ed47c141618e6e1cac51f85db0c6e1c7c8c680e10af215fc048865d14724b6c8cf9231022e345cafc82c301aa45f441d88d502c2232c2e74161a6fe135c0b04a3f8c6e1cdc070872b0e3e02445468c5d0cba197c223827d14a254ec51f90c098bb2a34440c0910e9d18de0488d630c6d1e665778d85110211421dacc5d0f3212bc1da46378c6e357c8688637151a357e048804c8c6f357c39b80e10e561c7c048865d0cbe35ac31b92db2322111a31bcd6b1abe1cac2bc871f012218dc6b949dd93ba2d5a31bc65f0cba045c46582c32322532ca8086eb0c6d35ce395890c9ad702446b1c0011ad5357e6af8d631ad70244139445188a224d26b1cd5f0e6e038417c881109de024421180cb1ac650ec0268e1b054e348a6b1c7371abe03846b182f98122176c2fa82f922464c040264d638e6e357c2c2857f012220446b1840b1c3651da6b1c0cb1e52526cbc58bcd09762f3a6afc09100021cac6af8091001610e44864d5fa1a22a36395809112190e9692883a491bb08141048a8c869708041d6834b0ebd097e12f88dc9aab50d4bc54999933231126a9cb571ff52f268d7917c960f2f24adc8b06979304fc5e44d43a38616f269dc6b10b0a147a128c7590eaa46341284cd3a4e6462a134c07d041e1dac305826900dd2d5e9468cd316ae0ecc59e4cd3876e0f046694d37a40a4b9442a4d2b8c7639125c5cfa90ba62e2a67fc9d90bee16aa664c175133d2be602f843b01292b261378002885f1734133910d085e42ea4dfc5cd04ce10bc02a8080909b1b2c0154835a05201640068f53038e457204bc0412a4a025c41a91d483cb43a497a9338819f07947b840a181424f7c42680ce83cb14840c983cd137e2abc3b78973079a26fc55786a90d5e07942d787090a964b443b785210e7e48f455e81150326) (ReplayFast.packedGroup 6 0x1fc1398c5d000218142db85a7053a07f448b86b707625e44394875f0d721e6203fc063054e5c044de81ff230603dc07c810f017203cc32d82b704da01fcc089815084603d48818ea906a21d5412c8107057638a47bb8f6b0ba6015488a87832d5a3f4c4758f68857703dc07c810f054e5c044de80f30cb6018c15b826d03fe460c03f83510eaa604407c91e1076901fe07b82a72e0226f407991831fb20a7407a839923a601248ce807e856f169c2d781570c4e0aec026407f81ee07f4b8082a701e6621403181f914f2460c13683491e9a056c3b7893280c70a9cb8089bd0b5e043c07c807f0846018c726407f8caa03cc07b810f01ea0a9cb808785137a18c47ec807f1c6e38d471782b70cf211a4715869f1c32183ca3988448cab174c2e68fca80ff0a9cb8089bd0b5e043c07b80f303f207f432a878900fe014c7928bc90d3e09f44e590a7310901fe03f86548f13043c15b8031054e26f42d780f701e607e40fe81070cf241fc4238789310a3df478a8bc924b209f23c4c0f301ee03d415387851fb21a7c13b8d891e351a7e4de85af01ee03cc32d80f903f22f248c1869f04f9195607980f7021e03d415397010f0a26f42d7865b053a03e40fc8fcb056e3e1c1cc865500aa014c7d18f2308422f248c191030d3f14ec394869e8f0b0964a0696f68cab3d8408391150f063fb418d8f9703a6056428c8fcc80ff00c41539701137a18c407b8fd9020e099c03f87850f12212c4028e9b00923f0415389bd0c6203dc7ec80f3056e19e432a847f08d203a47d581d91efd3a6e8ce94dd1f3219e432a4af3b08a112255bc447266129d613e827724b225ba0adc0b902b5281e0a38a7493cf4a2ca5349df940e279c57942c18582277c55b413b8a1a04ea743c71b0e4e46325aec76b2ee905e6269920103ae146a0a5c17902951b964ee8b5c8d033d3c24c44338a1a1b9200ac4330d0200bc00a4e6188663682725c68122d137ae813902e9b6702d428084f520f9024e04880928bab387480e40158baa00526d5d2a32ddd367e07c821d136d36262348c0a87bf0f7c85e4d73894248f45b842dd8cce0b726a9c5c312a262cc39f4d37b1ca141c200800f0022518a689c0e330d6039a654c5850afa5a2a603c1fb03ee07fcb38833d22fa0c0a41ac83525752fe628a81589037086440d4bc99abe475a5c6c0e1179121662ed88589663012c9db41618e62058226cc2231a2501be107806e881f004426c401b8036103a51dc2211c9513863b884e088fb0e04001421588fa162410a4a27803a52ca4e5d2c304f9117e3ae845e932f088474d48efa25623ba306c5dd0c19259e12c926c8c7318e486f495f808236ca47cc04712bd009601288f8920b4bec13e48eb8bca301a427d74d1ea1206e1108d88881f003420747fdab9624123f9c423144d19f6070867c8f8716dc8c446138bba184a1f0c2230f850c962f083e082970c940a5478f8702628a349ce572f0918ce35897848b370b4415482c682f748f40bd44e18e1628ea0bdc0dd079a05ea251c9a1240505ee168817b058d123eb1282a088cf0a7c15196532c490d366f584bb0f1d0c0683984bb09462e32161c6211d6d0b0610282070412272a15ad30507190aa6941817a83e300041c1417b856a00740489721055250e40f880032462017400e82c32bee0b04048863f0446197c23382492b4e0d344a881990602574c376897d02f61262233c0032462017404886ed01f2119cb17937f2fb9119e111863312f60b844c78d3709c21a4a154c2b50122007415487f3000609ac0728467070e542424744678c7e0ad43f9859b2b764b54001826b01ca02140489721003a0e0437682991686119cb338e608fe70ad40489721003a0aa437d8f710cf7599c56e42b58c7e0ad4b9394130bc65bbc42c82a91a2e045cafc853b0e9e4b541588d3d0e1a0e3433d876f2a1211aa3a9c6f9003a000233dd2ab2dee2fe22cdc6ed0da24aaa233d5b112e10aa62338003010a022c04887330bc218fc11187310e321c9415485c31cd61a3434591a92396166c8ef82e110da0c04b62459b88ce02442f082230c7e0aa473591a9003a07c4a0942a98e4a1c642338091003a4634154972103e1119e2f082b528250e6e07b8fee85531784a0941f180162c720f0c5db03c207c439982a904b236c44758f7085534d1c21c97eb264907c60f881e10c46067c9ea802083e302440f08623033e22f42ed941304b2045c49992951ed216cc9da82a91ece4d6c23341e1833e3154868819f8cba067c17280910736002c0f881e1252a045a0f0c1e10e661bc435680e11e4e0e320f8c39b033e166c0f882e50122197c32e867b0e661d4a33dc0e1213d07c617280910cee0b140f880e11c9609da33bcad505c9166e1cd800b033e0b9432f84012462067c172859b01225bb22cdc39b0016197cbf5819f180a0b942908b0f14fa02449418c0929421cc46b9439b833e0b940489225033e0b9404882b5033e0b941cd859b0c4624cc048960904b2148432f82a70cee036c139867b080216ca33dc2e51c96078233bc09124064c4c6a9459b833e0b94048827d0737067c1cd82e5127a148404881070b363d9c5ab8677056a45f233bc2e50ccb024468b459b9eea1ccc16282c11ef227647388f370b921e321cdc19f05ca148432f893d0736189caf485f3102e))) (q (ReplayFast.packedGroup 6 0x3dcc3082e70eba1d5c14a81db003a0b54a8f86f70519076e000827283530ec425190b303520ec407dc0fb043203dc40d92d129c659c449841a983520f0c83241a9804e0efc5a04185805e05ec19a8185076206a40ed839305fe128c12088d516820edc66a44a381ee618417382a9219d0bfe1d88c430a720e4c15382590b36036c17f98452b0e224c2118d2287270ec40ed81a901ee128c6219281070e4ec4120839330c20b9c4aa875d0eae1d6c154873f0b36450c2c380db20c644842ae943489470ec40d480f70002166c048801d010a1b445aa94b124725b0a227d45b257d0bfe1d881a903b633640488b55096e2caa0edc0f70432113c06e84a303b50ade1b783631989061601782b7048a061419a82ff0da2007404880f7188600ac362897b1472340c2f342ff805e0adc0c282ff188603dc30f897b0d8a09b495742ff830a00bc621853a856f061401782ff04ee6184237862307020adc0f8456b93962df217fc01d30c2310ca844185805e4844017818504820e1c146c5391ee1061619a817b005e61844aa875d0ad60e1c0c28091260a35840008621259506161c392ab051a0bfc0c286ed2b0d06162ee818485ff61843ae895501ee25ecaf39587011624c417f90628ad711bc017428d87260a32237c0f730c2334c1734393abae087407b8393048261844aa875d0ce20b5498297fb00010b56042808b2da90a3610e8c5d01ee5f841c395d702b214e4450828d0552627c90591d12a0208ec237859b0e6629fc5538a2905aa3312237c2c522864e0a146d5d701ee228410e8c5d2fc20e1c0ac85392d760a34175950105920b2c49f923908de08ec39a857514fe33446878aa7145221c4662428dabae08741478cd3051a00441fd856b057e24dc89c969e8ad759bcbd08e8a80ab015465b402f805e121e0c19747196d060e65c8055897632c2017c56b090e108c54d817b19760df465c876b041e09640838cb1101e32dc25283d910161fc40b487a11046529c0c19327005e0152407c4bb197115ae65c8cb10ad612ec65b456b9962121c65d82590ad5163657980008ad72a6c0bd837d19721dac10783d90fe2218cae384a51015121e6558cb9096e32c20f2d093298d061600e80010c5905ee6538c0f02f62d9c0ac949f1b22364c3b18539159635dc2b58d6d03ca181c34d8893090e06147718d2100da0ad22b5c56b18ce14e46c88cdf1596163462e95d71a9e363c1dd96448b1b14e41c68ebc83cb2b2c102856b18ce36446c987630a7235b430390eb090e362c690984903ca2fb41c6800314f1079607b8c5d27624c740f292ff000105ee607856b02f6319a2b5cd91101e48f429c8d9119be2d9c0ac949f078a3b942c68d770ca622746c6856b1d9e1cdc765458d95962d9c6c88d930ec6363cb1c858c981f5d1c6c8880f901e363a226c44d1df9203e25d8d769017202c0a68c0f2bae32ca405cc172bae32d202ac80b00aa203a5c9c091172624845c44b93972612945be4db38ba64ff2123c249048e2544198442f9f8239e42178fa8907f1d047ff8738872b091475f437583120e5211bce291ef200c42eb93f1046e3dbc3dd911f107e0dd2678d127072a06245c74cdb804e08241038a0099a32b745148cef167633c46688cdb15421d9c0a08e90816b36cc05a8f0d09e63c02651d6252f4931ee03988da812b495404a4b7b911a526474c4a7393c22dec2598b848d1f0b94a354223844629ca1f6d6070d1d04161f6801f02092c866518b21143d10a62148cee810341e47618ecd1c1619540404c79878a051c7724c7798ee31e4a4e8c7a9daf225c8d64ebfaf323fba75bd1d3248d3aa613794ba9d47083c9334e9baa765c1cbee4e6992ea47c25ded6ef177a52ea71ac2052b1538be38e98349c3309b48684e0f842208145c14955801e25526c4c9cb2bdd334e33994fb2bca007413a4c5d879206a2621c6af0d52394a61cc209158d2f1604881f0835303dcae581a8851b0a34ae589312e36579406d8bc4872703dcae5929b04820e4c1469861126257925e4caa306b22ad256ccad9305120e637e861f1071255600f8954948b13142558a44978b3e8471d4baf83722f12546c6730cda3fac2504a7980fa383a1f0c6a90d5e0f841c149cb834a272c57085411545272e09f814119f126f609f95db2ef207b4036905d2c6525264b58920922f05a43b695da8ea71dbc35886c90ea64ffa361c9e50d85211e61f8c450ade158401390c5188512162429436908b38e4819832b197e382a20dc6330d621c2c383841a900b1784110868d0b861c64392918c8f4751ac17292908f374dfc87a90b8884b3df42128f7a8f334b947ec8a8c8813102492693c68e2311ec33c924e833303842e182a50e2206623c9c2ad27ad1e46a2a87b48f13177c2fa84390c511e16472956d141d16e6048843b06290aee77f8c3919b60f0c59d4243809651620d4c28b05d60b9c121875b057660341d6410d80f21e8c3c9810d258103260d2836f027e42042dc400583520cac3cd87910f7e0324002807719c11e0e58b80c1175d1a7e4c98ea08c1f0f249e445039cd2252401343a785160e9c0fe8cd285770a2c16342b78de2592205cd86b2d3a0b4203fc34d2e190056281801480c70a9c07b80f32e020a7403183991a61018e03182a72e0226f407b810f01f202e4079865b056e) (q (ReplayFast.packedGroup 6 0x520c08c923d039a0704a49955523a24e7212ad23d023215742e283cb06da1ce43af81d1038a18242ff909304a91826b948c4a86db5e8c390903129060db4b94882c86db5d8c2ff8255174e546a0bdc1b5290606d42e283cb0762157408c923d05e243a486286e306da13bc7dd8ed11f2a05ec19d821500061b041e887ed0fc65bec30446c198da12f4631436d8b8a0f2c87486c10aba0db469d8c6686db48f408c855d0b8a0ec41e582f121d2431437186c1036a084c1b687ed0fc634ec35f436d87a24b4c1b68bac8dc7280450689ff14164b5c96946c1836a0e347ca46bf879631641d882f121d2449c8628c928c132eac5d041b58aba04644fe923d0369179ea6a97268b8b04644bf41b5836a31122aec3cd0326033c2909863071914ee56b8e308a5b16b41128401290642dc4a1450b809a188c3a74487821e09da08cc219247a0464239c47301f226dc08d8dc12dd2121a251d0051305121e25181c103b2021407c80d301b20864498895302662d0c0af84868947021407c80d301b20864070961d1342254cbdd8b430afa121e89c88cb0b5e4db2239d23d0432046406c80dd08de1bb43e294f90236018c23993a901c225f42e780dd117a48f43e28aef0dda08641df836f1ece089ca3b80010bc21c64398941524be1ada239d23d043204641e583cd034a1ccc39b88bd08e61d241469483216e43a45af852301f201fa08cc117023203e437644738b9e03fc3ea80f91d0204644db8b5f2e061d2412c8b2888df5afc2858d8486bf0f341e5923d024e4a9c91f853d08ba22f4390872d0e6616041af83151d4e178cb8784e311ea0cc421c972925be312a1afcf95287e074c7e983231e950a0e14187e6869b177493743398e660ce407089928673415438c90f085ff4aec13e42d585ca304214ac77310f90a3694a873d28d50a0e72a847320b109363948e2e82f70c0c9c3830482971d6cc2e849a824b4e4c165412185ca4e6a07dc00b05a10336847844480e332e400a8a13097e32c202ac05f1d09005607d8cb9002a3294038974700a901c60bd80fb00e22a6c1bc8cb907d21fc44318cbb0c12033200ac0fb024232ec00a80fb024a54ec0bd807115360de465c83e90fe2218c3b586092b8e4ac465a412582f6005407d807115360de465c83e90fe2218c3b5812119760e3430495c72ade32d2090c48701f700bc00a80fb01ee19cc90c91d100062484b238ac521b25d2415f94090e1653a460f838d1ece277447840fb802a000c8b2807e80e300545db80fb0242306a017c015005e01c460d80fb983a12ec602407182f6005401780fb183a1dac91e8c0516221e7c44e8c18805f01c409284bb002a0a0c017814b01220cd44dd8787250632c4339970c824b03ec941824c805f03ec941824d005e04940bd807109762df45708dcd0307245c67c402f85060cd400a814b25060244364948f005e060c65b412584320a0c3b78335002a052c03892830122045c069829519625c3409280f70ce64b94589828c852b034c10c8015066a12ec1a68cb701f219cc9728b132f060a362068ef5132e431415e4283802a052c04888c2824b32c4bc1970c80eb018c08d4071829603ec0bd80712e8e37f43b3923d113a374c5c9879f1bf101c665c817b029603ec19a8af706f201c469f81252f0601d2092cdfb22561fc44118df52442100c972807480e32bdc1bc8dfb22561fc443188230eda024403886b90d961b546fe8df50dc60ce4993407195ee0de46fd912b0fda1f8c3f888230f4201c403ac34d1ba501c657b8379041e26a4339978325ca37d4201840d02d2227c99392090a5a14a46fe807100ea1afc360812512ba53a42e2870d0e1635946fc90b3050648520a5c14b051a37ec6db84b51ba50a360a59041029603ec260824d844e34320a5c015024232e46558003124212ac65940fb802a30c407d8121843a357a07dcc95192e12ec641402f8d521abc4ba804d0de21ba4a0a838312ba253c386824d223900560bd8335005e0054146814b01f60484336826d048a395cac34121848a55dc3748120851b03ec0a598610cda09dc2ee86f1259657e496641a98ad63b120c2c6710cda395a0a5c0fb01ee1b44042809129624aac0a5809126a60074b61414b812236b207dcf7106ae0adc120846e802b0614017833506be005446680fb06ae0bfc14640fb822e128c46681170da23dd437691d10552331c7bb8679192d005619a817b005e061416a80fb06be14ec1208001002a052cbd489071c523dac21696fc8297474415482b721b2535c714895b1cc23da200ac0fb27d206a41af80fb002a01fc21180012f06474486c92a709d2535c1cc8ee51ece3e2c7bd8f811c5604940a5401586be000407d853b048201fc86c94d7052a3d547bc8ebd1c5229fc00a8f688a77000423742d5866a05ec017818506be0b54251d2ab0dd90b5608882d501ee03ec04594cd01220d7c36884a3126259c415b8a7f1a1a343c2608cee8947530c33986ec86bf03dcaeb988922ca00741af8a950da25cfcc2192ff2472400c6d642d581ee0904c3092fd0eba0b521afc0fb06ae4594045801d01ee62247959871139e3a8494d835e856f0adc55c8359154d0e4e1b78cf885ff0904aef8538852b42941af40fb81f60244a7c40fb81f606949538d72851b1bec1af40fb851a0f2c07d428d8432) (ReplayFast.packedGroup 6 0x408204bc179079606048748151012e07641e680af023248f40c68057036907162118458836b43a405a88c71362101cc3b810326aa432423c98fa831b029c948418182a2029c0bc83cd02324a44057948302f2076404b800504b2046491e81a5144a06020a8c09702f20f2c1e68151015e48f44548387067a0d0491b948326aa5c044cc41818bb22ca20bcc0af0b89025e0a880af023248f40bc80970e5a3ba40108a1882f3054408c923d0e6e008429e409782a204641f780af247a025c3ed98b31dd222d418a8a18812f054408c83ef247a1c840e680970ebe05e494893852c59025e0a8811907de5c3c04b4179862a14f20a8c151015e046491e81790e6e3f120bcc11902f2523c002923d015e1dbca8483810fb60f2cbd19483204105e600281510a4204642c0861f0c321bacaf1895c82a302bc0028259023216040a882710c3e188c30c86eb2b8a16141fc96df08b1054600283810ede02bca84948f12d22f7436483cd079607642be85852f464bdc0c040af815e05441e690d705a1054605790d7023248f40e88119000a02bc0c681dd04d6010c0da8581247a075c822838729224aec012815102f210ec0e2417983ae524402181b5004a054471d81190b0241140a983cb21ae48f40bc81a322a6349c14f95af2b6a16dca1341dd84e2523c0dac36512d106360578005023216040c681b530c604642c08005015e06343d981b592c6187c30c86eb03ae57120c6c0af036a06320e8c9e508b907167428126836b00140da826d015e075ca488bdd03920f2c86b8119247a0e1c0d18d2708ce16dca1f835503fe23820dad23d0232001405790d70796072413b83872b0e0d04c1d81a39ea21172057c0970bc6012c08a81190b0248f4a228151117a3a9c437409782320c546654005800a025c1c1838d0d961574868948e800b157400290d7012e068c0e481d7292206d47a88383071a53a43b78ca3068202ba0dac0050346075ca4880970006435c2ae81190b0206d4277815107060e34a7486d9123638244e28e391c4e1e5470241b5836a068c1d880030aba046491e81c5175232546338a0925a61fb43f186bf206601dc54941c5836a00140d181d729220f2c2ae8119247a071450681d10ede5e1465f870b31ba158450541d194221a747e141c5800a025c00181a303ae38c40da83cb21ae0e34a48876f197e042c4ab41a38aba00140c6d0d713ca05ee08c8123a47a117204bc55d18a901ce08c81a2800b157462a855d00e6048c70c800502f60e0c2ae80730246063c1a0838d0dd61dbc2e281190b02079439189bb19462cbc2928096800b05ec1c1855d00e6048c0c7833b0bee0e343b786d9065e000c2e283cb023216040d281d1039a45bc7018e1905ea3d446a898ad2446349c2ce8e4b0bbe21747378e2708da0012091c073071a1bac1c1855d02f617141e58119247a06341aa90e91a7607740fc81d1039a45bc11b8123062a10e475381c4846f1dbca488739015e3d420eec073071a0e0c2e283cb0dd606341aa90e91a761dbc2ae817b03ba0794651970083cb1ce43af81d9073d0776039855d0b8a046491e873702461c0c8b7831503ba10e475381fd038b12644d8418d80e60e343b783830aba179c2ae817b0b8a0f2c0ff970129a2053e05592f6812f3d440ec8097115242dcc03842882471c847734073aa0e01cc3b7838c80e701cc08c923d189501ce0918073065e05ec2e283cb0aba0694b94818f029e53847a88f4b31861cdc0018e031cb6140472587ff0676236a0a7c0732e52053c1a189d8829f15742e283cb02f601cc0919729029e063c08c81a50e5e40c43af884f1c7e0bd46a898ad0e120a8c28088991c0631ea0a7c34929561d7c427801f24fd048e039817b0b8a0f2c2ae8119247a07340ec81c1029e048c0e2818d24a2313a0e2d0930eba1d6cb838a8713b1063691e81190aba17141e5817b00e607340ec814f0382063439082b1248235d20c6d23d023205ec2e281d900e615741e581cd029e063c8b783b10e721c2c3d8818d164a5d420c6d5070a4a0d04b169290824705ec039855d247a04642e283cb039a07640a7818f065e0ec40d28bc1179a2efc96987ed0fc607140c6916f02463c3476686a510ae217408e87bf21b6446a091c12303ca4b247e641e58076392a0c6cff11d763d7c2eb850119c21e5c3dd818d0ef907161e58bbf07620bc48749127218a2f2a0c7d48306763e520a7c3b12e520714a4887390e021c2c3d882e903ca520c76882f1029e27b45ef8bf317de063c5d9414f829e30946138be523da2eea0a7c3d30fda1f8c0a78be3098e27aa0a7c14f224e2ee20f2cbc1177e2f3c0a78bb0838b5ca441694831f2a43a419e80b52c5a4a4418a852317f627d42618c1a80e7171408c923d04aa1d6c03981cd03820794b94882d07063e52039c55d038a171439b82550eb605ec1e581a5055608dc43b94c729c2380c00c8f4b2016630c18185c90a02520c03998da846f5ca41c1800306b63e5411b8f790a023af2155c1a51d963f2473d885b05563ed47a290e929c20e0c4218f72838b09543ad85c5023248f4a4881d1038a0794304425582f617141e5855d023248f4bd1836d04aa1c2c38486c12e5202bc174948317822f345df8bcb23da2ec2057c759074202bc17646c182f61b041c1835b198d1b062ae85c50796)))) (q (q (ReplayFast.packedGroup 6 0x1c6c3af87350b0a157c0158119247a073c0ea81c311464f8c05780d70082105cc71923329e6029c06894890696015206bc27d04ee50549a140b582f2037c00285dd005604642c08673133a1a34968961701ae1cd405a82af02f5035e00281190b02037c2ee899d0d1a1a2c2f8866b1cd626b4af3894d0246074c0e080d70092471c21c89390931048e339802b000a04642c080df0bba2674346812281bf00ac00281190b0248f40bc866f0ce619ac73580df02e6480415081a282f700ac0bd417381be05e40b981190ce600ac0c68123a5a2585c7a88122831b32a4ab190e882e7037c08c8581000a05e44d68673005609640b9868d133a17940cd90a704fa06345bd96172dc222cc87f8c71084616ca0cdc005023216040bc81730d1a26742f280df0cde19ac73589ad0ce600ac12c827704ea0e1c0c68b7b2c2e22cc87a8e58831b0014346811924c63d441848eb30846479c142417381be05e4339802b247a4b44b0b8f510b42266206fc179000a037c2d485e5031a02d40b981d301ad05ce0c680b5039a070408c8581000a19bc3358e6b135a19cc0da88a92abe04cc73395b502ea05cc6d7819a836b001408c85810cde19ac735802b092a56d49f1988e831b00ac33995eb24c6046463e40d7a18a04642c08005005619ccaf592630cde19ac73580b5076207649dd80d681bf04642c08005005619ccaf592630cde19ac735899d0d161a3486280b5076207640e980df28ea4eea080cb1d04f5037e34680d78b422c8a05ac1190b02001401586732bd626b491e894d2912157c0ea805598e20152057d0f12ed501567eb8c368057064c1e6800502321484067802b05a20b2406f94992812253438596af282a43842c0838d070e4ec49c7990320ce0bec853805504ed01ce03984411f8d01ce23d9886805701cc0678005005602bc1c3838d0a420f34a1e82d104824b4424982c925024e52057c521079a001435895b500564d0408a82d103aa5b12015c0cf0a420f34002854301ae0b24057876f0d5202d408091bd25a23184a78802a8203001488286a90d5e13649ca941505da1c6c99640b5800a04642c080cf220a395c357876f0a423a1c8c68c612492136c1f040af819e01cc3688521079a0b242a18193022a0a9c002838d214e0964ac392d1272a4a0427796ef1105025e8ce828480e748f408c82a7022a064c2909729233a52b4142402b819e150c00281190b0248f438d9323282a00ac4d6900c80af4a0489c402b8202049a002c18d0056015c0ea81d7023248f4002943b03a10016002802b00ae075c04b89c2800b00ac02b81d503ae06d408c923d00e602bc05a85b7000a333c14f8780800b16dc02b812d005606fc0e581b5012e001493182fd091e58549a540b583aa075c2c2943f24c6526405a89e51d3230ea05ad26324021f32057c119247a333c6ef89e480e701cc0158057037e072c0ea81d70b0a06d404b8005023248f405780b525a2440c9a5980f03fe60ec74940fd9d1a2a2205ad0f5217d02be039802b00ae16140da85b70e0e1b3434c80af24c6480415040afa1ea4aca039c02b00ae06fc0e581d503ae16142be81b5012e001408c8581247a465c0978ca909ce16dc9689103053e1e049a58c3d00863d3cc07405780e6025c7ca402b8056025c08c8f95000a48f402b8a1908464b74a83843f2649015e0158097023206d47ca80b5015e42dc07e90e9218a015c61f8d0b21662c8207ec02b02325c0c04b8f95000a096491e81a5144a2ca205ac02b036a025c91e874117ba0f2c7ca80fd016a43a41a889992b6652e205ac097005604640da87411f2a0f2c1d890c5016a147c59140fd82321604002809703ca5532057d26307964b540f1402b82f200ac3a090d702321604002809703ca52445ee825903ba010c8228255015e03f411b8577093909560ee802b0e820f2c86b81190b02001404b81e529222f740da8259256608dc9a396c104ea28a49be8fd3109e2a620eec02b0e8207240de90d702321604002809703ca06d40ee80fd0402003c12c934b04e609f41a39201046e143c48892dd0bbe63a211bc88d1266331c27e41dd80561d040e481bd21ae2f740da8097000a0774025888d046e4d2a0eec1c9037a0774057934a846f001404b81b500561d045ee81dd0796435c08c858103ca524412c829d015e213c0258b1e815f48b4ac6402b815e00aa0eec1c9037a41147f2934a8057025c00281190fb600ac11681b502f2025c0028119046e07742ed85f522b248d20eec23703ba005c17f4237893a125c85480472a8507762c0827504fa4dfc90280691bee43d20dac1b50ce605e20dac097019e07740da8097000a4a741208bdd0fb60f2c9f641dd83ba48f408c853c83cb1dbc59341dd836a025c00281dd03ca1dbc3118b0483cb2abc04b8f7083bb07741e58097019e001481893ed048a079445e86d7023248f4bc1812683cb025c852800483bb025c06781b5000a04643a087db2f960774015c0210c4600aa0eec1b50fb6025c0028119247a07748ac861f005507765578f67213a28620dac1b521b205e20dac57d29324744497418d812e033a0bcc1191539025e08c923d02f20f341e58097254e049a0a8c1f92aee0bb204bc11902f20f340a883cb012e48f422e8b9f024d06063c288e50986131464f415182f202be08c923d06be) (q (ReplayFast.packedGroup 6 0x1a3411286ed133a1ad42f28f7109d24a149dd85388337442413e91092cbd06360a887290e6a478c884875d0d1a54c4399871d044a208445f95592c8648140fb8219133a12441a986b50bca5bbc8f2828306ae2dd447641518e6a1ca4399871d0d1a089436a90f52562035c09c90e92c9220840a88b2d09d647f424897190bfa0ad433a4151a1ea43a41e4868d0e521c7495888210daa035c11296490e6606348a995310d6a26444ce94e70bfa29d41c640a1a77606a201ac86b02a224cc75e8f691ce23ddc7b68035027e02820c0c8b3111a06046318a9106de30ea0c0c2f1111a22cc0bc417b858205e60138a911876318c09f88f30659053e54c802718c6321c61d82d7190504a69dd823c820b1cd4394858f0d1a04a418281050e521c74bd889291631041639a85e50d1a04a4112899d12ea1ca40828005029d05464998a6b19da3af20a7c58f043d04a60948011029d04a63468307079204341cc8f510bca1a340a887350e521c7411281792f6254d40948b2c82f326744b28eaf140a322c2598c8082a3003c0a7c3c9073204347a8984502535e4422e41238c464d6a086c005021a0f24073411faaba3e640188db282331ca438e8225231a0d248508e6a821b1a34002967880571ca438e97b1135a118a012c2d3066a25d2002c0250056000c026838d000a0434386811f28290436012802b000601341c6876f00aa043489e8119000a160435786b10dd20e0c91e811f0ebe257438d8129254e1054b3f905b2912048a094c04d0de2160484a8edd088e26e485c9728823f00940158003009a0e3400281190b0248f44d68126821b009408c802b000601341c680050de2160435486af0dd20e0c91e83cb01ae26b44ba96170fa2425476e84472c9e5ca206fc31f1ee5015601280030056013401280050bc21c940158383071a53543304025800a009401581190b02043408f805524c604a406f90cd038e06ec0239441040252dc3588151070e0d0418a834520c641546da4129823e001401287330e6200ac08c81ff2749047e00280250e661cc4854811f02521d741758119000a0094398873303c604a4086802b247a053a0b9c27504fa0174b11414f8d0e1d742f087190e4a053c0a880af0d6e4e7c13a97b12c45054635888ce829f1d7439286e911d60c540c04129800a00943998731023e498c086802b247a04a434586ad0d12048a094c02b000a009438c87250ebe62cc399873103c6047c9319441215e04342f081190b0248f42e189930bf609d413b9311070e4d3435890c50245047e00280250e661cc485781e30bc21c64392802b0232160408f410d800a00942f087330e321c94398802b0232160408681e3215e1e0408fc63f023e1a34858812d23b20c94a268b310be217ec584962b06a60c546da411f804a18fc00287330e321c9401581190b024b4443682a3023e1d7c4c89200823f18fc2f0875d0d0e0e548ec410d800a037c0128119005648f40239543202e3e340ff875d11c1037e00280250bc21ccc398802b023248f499695e31822238205ac68d1fad015600280250bc21c64392802b0232160496a82b10c7e1744968868d23b2242c1228b092b2d009691e80050232085401286b102f602d406f8d99146e043402a92f6821b366c5668aab0d3635bc97b86e10176043443340df816a037a02ac423005600940bd84ef00aa096408c970101a234c493883cb23d6147487485a081bf04641c540b581be001401286b1023202d44eb8dbf098e0df41b88aac816b0014012817b0d6202d408c923d042a1a6c6df93dd0d72035c69840df800a0094358923d0232085455580b50d36037c06b86b927ba36fa06fcd3102f5035e394871d0ebd023e7eb9020804b05ec0128055016a023c0a7800f000a046491e8f51291243240e680ad014e1ca4c2295b5307a385c9dd8e5531f5023e05a802b000a04640478f5129121ca438e80af0ebe53ac06b408f811e009402a80b504b200ac00281190b0206941518d270b5e169c2db870925024414ada895d0ede1834bd88d6304fa09d436497a3216a139406f92f703823b1c08f81511d7a5ab47bb8f731ede13d40948d0e82a3096455e8fb31d9216847e08fbd09ea04a6328879681bf073497b408f80aa02d4015800525a2498c1e58c6122f622cc055876f25020a840a892a1155e3d32012c055016a00ac002920101be0094047928102520a8c150815122f504a67a881d32911023e0158005023216043b786af0dd250546308b1b0e3a5222012c02b023248f40c080df000a0094136826b011e17941ee408f823200ac00280df004a09b4135923d016a023cac38387287a4b4402a85810d6e091c34586890e52048e7de8f8318b6211a047c26b04da1b643579415294a502a012c42301be48049cf802b000a015405a82590232160491e802504ee023c6fb98e3250a04a409186af0dd22574301840d10a5048e2c09281070e58fc2f28d7d1105009602a80b5000a04642c085dd0c36183435b92cb25025dac1c386870e5258fc0128047215d037e00280b50232048c06f817a82474e7c2c092bb04fa09cc2fb860d2ff5037e015811901be4c844f240dfa40200ac00280b507961ca438e81d303921d7c0578f5101ae09d485a884131c5034669881d325ed015691e81190056001402a873503a1015605a80050e4e) (ReplayFast.packedGroup 6 0x535cb4040f5816600ac39f8151029e1bc4080948901e905460598063043a00ac048811113ca166c14c414f80c608743468225022e04a49b59415089206ea094d0a72309040634682250de260d49ad94cb070e048c73586430ebd03d634686b709de00ac1c6825901661cfcbb985130acd02ce03181f500561a3411287250e320aa444b83ad067e0ceca2089292046264cb9482a90e62087400280f3022203d2031c02b000a1a34112815100c61cc43928719055204a48838c07067e0cec67e90230ebe5cacb9480b304020eb4a20859501e6043c07ac277071a111c358946b177a29ea079c59b122902ce19d82a9044a07f409a8b5f01e6480cb1a89610cc1018e346802b00c6495c5af833d0e1a08041d180b301e7269400140b38236018e031814f0d1a0544015822501ea03e405980f3021e258416490e102020e1c853838d006a09642438631302a108c082ce31233a047a080c6f12e8e112425040f3816600ac2cd40b383fa018c0a7800500561a34059889722fa0ceca20815b01e61ac437883812b925ca41dc8ee481e71a348748005004e237407c80f303fa0d5c178869b0d6e0404aa785790209056e34681fd005602cc8be8309002200140ff89e8816703e407981ff00c61a340a8802b091e196c88286b702321f12031c68d02a200ac1539489016607fc03188b3307502ce0599256829f1a340a8802b029e0a9ca4489e50092018c0bc925682a30e6c07b86d2829f00ac3468151029e53bc9b1838715165894386876f0dd25cc40ad414f800a090c015814f2662423c43286b1071a37040c0818d860263b20c0c46f0b9e2bbc0bdc13f2d5105e619e8225307655ac059414f82a20cf4b12833f000a090c015859b004e02cc0ad876f029d05460158c07000a0b240a8804913d105ce1158c7482df001435881b482a3001401582c9004e1a3444b833b0486053c35886f108fa0e04ae4972924063b945d1917d166d053e015868d0d6e144c0d34129844a267407c83a482331dc4b4a4105867e1c9c5588e9882032d5c0bc4035803e0bec152402b806a00ac34687350e6600140809363060e294c1e4801f020a545408b4101800a00d401586b10d6a1cd439487330202046402683c9033643a4c69810521ea478c065896729362b4480d411980560436358838c820300ac35a810108461a3439a87290e3a089408683c921d20c24c6990f5003e006408c833f067624a4558899d0346598448e4119805604340cd83c928821ca439a8733020a478c01a802b020209cc96e81192cb60be2086c005006a00ac35a81010d1a1cd439487330e3a0ec4112942f0252043409191e31cd2035c888899d05f2478c537812305e21a6c1ab833b04ee251c0a7889b2e0205e20a7c42325be2472094c0350e6604a408b8104825300ac3998005079e0e3ca1784ef0f8d048e19f834904e500d639981010122043439a802b020a5a040cd800507621a6c04888b319b60602015c68d0246089439a87290e662cb49ad80350056040434d800502520244086888d02a210144cd814e82a32234211815113b2000cad395b11ea20a120a8c09106ae22341d882f1079e22cc0bd41298d1a048c9ad803508920402091c0350056040439a87290e661c7434682250d5e048c0a897b101ae50548589363060e447c20289b50732007c00c864b0892024408688b30252616c0b94129af62546c235812882a3040401580350246112434695310e6a1ccc35782250e3a04040158035000a048c4ba815102be54bc1ab81a307620bc434d809108fa04349b194691166533c435817a82471a3409186f10006142a01ac02b02021a3439a87290e661c742f28105000a00d41838011308900d60ac809123c61a3401a804d306a0cecb7b98a71f7e19e47e040358d6e1b2c1c08123312100ae34683c906120044c22868d07920c2400f873531a60c148749441079a1ca4399871d044a00acbd880d712522cb41a48035021a05bc89c9170806b0a9c57c92ab125e00d2015c68d07920c2400f90e90e6a634ca2083cd02021ccc01585dd0892024408694cf10d60282015c68d07920c2400f873531a60c148749441079a54c439982250d6e2674015816f2a9e02820b7c68d0612006418290e921ea040408680911365054609c90e902de513c27541018d1a1c74394873502021abc0a897b1031a478c11281bb933a12820c6c1010d5e1ca438e81512f62068c399810d1ea21ccc39a810d02021abc394871d02a25ec40d180050c6606320dad5c91d91068e346839927ea007c26c418d85965724644415182021abc00287350e3a1ccc319868d0e5242c4a779363060e447c2028a8f07920e64008801927560ffc0a8810d1d663d4401395c92bba31da0a8d701004e572463b95dd003a109a080c895020217740a880d706920cfc0d1410182a2035c1a4833f0d1a06348848101079206a654f830883472c7413c8f64831b054434686b701ae0d2419f819b221204020a8c733031a041408681510d1a54c439a87290e3a068c2ee86b509d2057c0d48309003e0064a6793ab10d65b0c68d41a987320e3c2748fbd09e21f1a0d1c733031a041408687350d1a1adc2779681071e0e643e3419b8792510449d418d8b460634884832f0e6609640cd833b1f3e3f0478f8fbf0f824efa0cdc19b01161ca40a8873523c6))) (q (ReplayFast.packedGroup 6 0x22c074811113d2071c23e87532789071e0028003011604444f491e9021e04e40488085070e05d45a184a082733dc40508003003a09d409c80912e4219ea09cd7cb0552000c042801d05021ac4317825681435f2c1548003010a0074050827502720a0412b81c723e10a063658f8d109904e6050800502b200749ea95068143001405082fb0722161c7de40a1855222f40489721000a11f4050830527ca0f3c368950102b202444d78eab19363ce4947807105023352050c00502b20244b9082a9117a000c042808b1dae1c34a3487330e6e03a429691af1262319409c84053056235c05042fb85521b44a80870b000a5f2c001808501164f541c38395034222941d683af05f61cdc396893128860e7422b80ea872b05641e78ee906e326147c1436d9262043cb38436b8602049a19cc3390d526162192c325279d09862f682610b8e48ec9c6436592c244b21afc5dd0c510d2e34593b90a1213b42e186410cfd0d1e6638f692db23a3c8444345999248121a0d0e71ee106f60de81c904010cfe5578fd0867b56acaf743358c462042196c76f11550c96bb8862c863b2ccc6b441ab9c7206ac713430185ca3a9cb87849685ff480c2ac42fd8ab2155c3ad80ad2fba455a17cc33b23290bd6bc6875e85db4da42d2936c856b4c7c9c793fb0aad0ace9e3924d0c550ac6002815885574b8c19887250e5a0082151cbdb07190a7ebe4928305ca0aac18a8ea70bc6160414f82a30e6e111c39887152f965c3c69592872f8e260470f840085570a7cc6c86fb2506317a151d79126ad0a7e3b8858f0ee24784172923d01ce44cc14f84230e2a1cc42bf86eb18ae078421f88d6853f62cc8f082e52e4d0a7649982838ff6107a134d0b90a5e1e6a12ac62304f9090e2ed827c847b012407380e30d1e61aa0becfe302fa2bc425389d4846f4b9440a422ba40a09ca10ac70b2811080e02082d083cb50dc7cd41e39d32008a0eec4310e210756392875e837f2554c4a41bb84ce10220c2c6e9030a035a085d4c930d100b60dd81bf14d1001e08585d31246445c3de800700590746365835a839f05a4ace41cd8ede1ac448d873d0e71014610283772b49008e0288b7f00462d8c0e68b83170a0acc53541cd96c629ac0118767039a01445bf820f06f605a437a83d916fa279c34d87f1027a208c98784cb0afe147a0e6c02314d60ddc59e405180a22dbc26f805116de07345a78b85098a27845b8821d1292008c0288b6f170a2d8c535837d039a2d3c36a81750db22c3c134823b308107360288a6b16de008c1b58b850d7a181cb1088690fee0fa45b1405180a227840e681d5170507360e8805180a21d5cc2f9283031901460118b850ec629ac8f08b831c1e06345b197810fe22cf446c968d169d008e53581dd13c201441ab8b85039a16245c38b6307d213043f88b6f031a208c0488023161e0e043118b4f088e100c20581ce804707744f08051039a2e142608b6f01222e1c01186f12dd9008e0e6858900a206345c284c116de07744f0802316fe5a345e2402383ba27840e6858900a20d5c5b1818d01f22e141f487f110461e842608b6f22e6157c46f8169113e04f4011851f0a4a132c1fa8529080663d434b94831679008e5b18b8500462df20eec1cd03ab131c5c241cfa4422dfa011c16906f22514011405196c62e1c5358b85039a162426384df204a27840288b0f06f23dc2028c0910c4642940288448839b2e1c5c18a6b170a2d8c3b5820f039a0de403787f10f425d1c4f08077039e2dbc539814d24122dfa0e7c9e1098a2e120e6cb8717065d1c5878b85170e2e0c5b18a6b13c213145b781cd06ae0e041f48b4f0fe21f7c0e792a916fe07460a68a72839f2e1c5c18a6b170a07345878381169e059c59e835716c629ac0118945063a2df43588fc2839b2e1c5878b8513c213145b7862314d62d8c7768b4f06c629ac4088b7d02b2251477041cb8ece60b20e3c66d0ce20b4c19a945a83870aa48f841c1825a505a0dfc141028e2a820ddc14102862cea0dacabf2e51069e3ab875d31665c9a0a7d37700b6053a0d1d8050d1656520cecb0714be281c54040cd888a1794066419b89fe3e4a0c0c059093d05e616886c2813b027497b4173800a039a0b7c0311c25056e928910a82a33e547b48f7904063af20a7c0591151041687a9153220503466669426813b0a9c068809d2e01040697b828481ef331c20f40f58d5e1aa44ba94e881e75a2c79640b39a8202cc58583bb17bd02ce1e0938880c700ac112800500c6169c2ee86af0d6a17841c390a7071a0564094833f067a021404580b3033a04444f2859b036902ce0458159044a03dc243897d006a279416681b480c700ac05980f50d1a1c34a36839b0612007c924948928820894384871b00c608740fc82c902de0e3407982c32fb205ca079c129022203ca07ac02b01ea1dbc1c687270166018c002810101160444a2c859b0d85040603181f9022e00ac07a876f02521a34853839b070e02cc10e81f702026054bec86250bea59546988173044a61ac16480db20ce0a92080c02b01ea1dbc094806303ea001408b9693071a096434690a707361adc39387570166087411282c302024a4c1649681271e4b7c23885cf15de36140bd818c820318c421181170e4e1d5c0158005020202ac7ec95151a620412080c3ad0c96) (q (ReplayFast.packedGroup 6 0x1ddc9b64097800626ac7df860502b6599c050800302b6039c153969d21fe0b9412c80968143056c001825903be08540508f6908ca04e6121955c81430244001825901423e648ce81392ab908560ef8003042a09ac7b642158006024430282751f5e028671280a083bf02440ad86792dae36a20adcfa902b6077c10a809108d25b4a10ac1df1f52056c001825900da02ec073969d054e029c2bb849908d219e49c68a4b1b922124077883d0ef647cc3b3859883bf010421193790006077c2158f9e83bf021421190ef0b5a01041fd82ed2276103c4b0808a82b7056c30280030aee10ec17690ef0b5a1694a73811122e23dc44b583f5070d056e0ad965b10fd056e7d48f712d3a039c34782a70b9a000c12c826b047a43fc35084231d9e3c947d2880d03d1047e169920c82030c8412d4039b0522b645e440138072004cbcd8039008e056c16882a70096047c080951706c1047e009838d007104060098101023e00e4023815b054e010c0258011001a09b4c2c910b03be25c478241df89de012c441411f80960a9c021800502b213bcb7796ed1105004e01c804b0016011c165800d001e012c02181010072077c08f828f0ede004c9f782151d3210c401c4215801e24fc10a87d6823f0b441e4876f05960a9c57c98bd271e592c31881051d320cc4b7782772e52047c4228bc283bf00e4153804b008e056c168987906c1056e01c804b001500e60ad8043007209cc02384210022003cc3483032216090420f415b808600e413e82730bee011c21082cb05a2004c00781df0eba1d5c32195e517ae056441c815a83bf010c01c8273008e1084025834704820d7c8f381de86bf010c01c8273008e10841658347051e09f4080861f239d0d1e021803904fa09cc2fb804708420b2c080800d04ae056cc0886150d9644b421493191431056e0808043007209f400682730bee095c881934f008e108402597fb08520d1c6b58adc8073010c01c87ff008e1084080801102b6431c885415b808e1084025804300721ffc2d585f7001a04041af84292f2e440c9a7834717020034021804b1ad500e601c804300965bbc023804b020210845c0803c8073040401c804708420404021804b0022003431682cb05a21dbc0ad843f178610a437380d6887f3c14a5d887d0bea184a210c101084210fc31696f30d8e114c233c3392631114e21f804b00861084080922f2976176c22985ab17fe5bd45fe84c713ed10fe210804304e617dc08085db2ebe004c19c894a8843012c02196ef00861ffc13e81010086011c5fb811713de12fc5ff4101800a04021b0c88d02b9040602382a7009619dc8f3815d0201041632186470fad040602581590202011c33b91e70a2e108c1538011020a10fcc348360820b012c02181590202110c22485f5008e19dc8f382cb0a2e109c21182a700220034c558429221661a418185b7020a1084231c0470022003c8859869295e2fac9d892b286c3628c18141018096011c75680470cee108c15380430096011c0ae83610201088e3558222889f454c28d443f885262aa218c04b054e0572214c3671fa5109e2cd8cbc883f16dca5744158ede1c7435785d088130a3c26d44078d96187c4ae440584da000437897fb070e018c98841e583ca1d4420294371f311016a1b88511f1e1e4473a43ffacb6160434043f5aa1219ac3378dcb26a50fbe378862c87db362401143e187da13aa1eec25908b10ee64818a451b9212b452543a5843a42dc03f43a3800a008a06fc0df1f090e869768400873f4e743cc8e92873b062495a4139854e04e216dc5e505b50e6e00e809a83033b941908ede80bf017c0c042db81224da2121c2a7011502663d687d305b5024e049809883ab1c640ea40c58186031401340219ee2008439b80e10e561cc455782430cba197c88c42439ee2008455787310e6e038445e869f06e22af4559872b191e131450a402186e23dc439b8731000a0e6c2ed865f0486213407395a7004243fc3e68c3287373dc400283710e6e1cac1cd865d0c7e53540738c3287370dc433082e5073615fc29e439b8e6e038438f872b2a6a0dc43308f71000a1cc40ac95d105ca482c9f38538872b188c42643718e3e0234395873107363dc41ca95d12f621be436282a90e6e3b5c44b8ab3157a001439b873106e215fc2608aba86e305644d78370873702347b882bba5060aea1cac08d0e6e038439587310cba197c88c8de52d82270c514408d8e6e03843958731072a197432f9119072a197404881610e6e3dc4070808d089245041619231119a03548e2439581223dc43988c5710b2578c0488859053e1cdc0708817172e1b3c24083b4811b0aa499f402d805a0232171c02305c6009a1c8c1592d5505deae495f281174a0c04896bf01164a0c0bb809105772aac49984b515b905de09c8f708117001415d8139014200740458f67116e628455e408b96b204e494180a1079e1c343b78003003a4c0c0458091163a4634250839101f2113c2db890917a603a44e9845502ed0e4635786fa85772d649418091077e001407f82ba85f7001401342819a5234bc25d8d2c838f244c569413996b21b4494180a10122128407c92ab25ee2904b8040a1a50602441548139038e000c04897210272536c15480a1000a022c4b794591d11071e3c08298827304e405080050006) (ReplayFast.packedGroup 6 0x3f6405b8649127e105406b8aeb12661ae49ee409f95d22b9c04f814509822b4a04fcaa3013e0e1c5738ac70d362bac9ed8ae30daa05d457484c115a643dc577409f92662b1c551808315220efc0028f6700561cccb5694d9198d020e041809f071a033a155c09101f2617cbc1840b23f61d74a48866b0a6a34dc22140cf810662dc04fc08311761dbc49e809f0a42197c32e831305de26d498d409f810624f4551876f158e0aac067802307820bbc358887d013e2b8c1e48ac131460d7a177c02302b20bba155c08314fa2ba40a28ad30c160aac00286b10de2008c0ac89cb1e110aae041893d15d205145698ac70ed6027c1e683c900462b0415594910abe13048948ae70afe272a155cac715d224f41d883d30fda1f8c1c186cb15461dbc3b597b10e5e1c04385837515ca0bc4155856506d90aae9749128813f020c49e8aa315d20514569876f158e4d443a090cf1d4a1c342af8ae515820ecc1e987f50fd6151c255844b15be13148b889cc8107020c04f837b12660aac06780231546020c4e683bd033e2bac61c8ac715d23ddc33c97910fb22b821dec4c515d10dee5748083139a05142628ad286c31304573408395d2020c0a28ad309825d1c573408392664a0c5738107055609641538ae909822b4c0cf80911eee020c71443138142002a155cae905561dc4189814515a613148f089cc86272b1c57482ab15d64a0c4e6817d098a2b4cbc8814d15c22b8c43d8aa285570d5c5638ae911762b9c89587f10fea218c419809f09822bbc5698005028a02440118aeb0066469434d8ae1290e1ab435a8ae308160aaa0a2c00500460c4cba38ae7028a1ac45518ae1158e0f048db414586265d1c0a28ac111760dec211819f07920d821bdc3132e8e02440a28ac10e1a1dbc45d8aef01f2315c00081f1121a0a8c30e81171a2e01944ce8a412eae56a2189c14515821c34011876f15d22734189809f053e138439c860f15ca157c5638a9103161dac117431380461ac4551815913960c4c77283c1158d0c4e01186b113960564570814515821cd41e4837a828b0c4c0a2437b939a008c54880e7018239942b7836daeee2b9a0a2c00515d22b9c3b48023028a1ac45518d4315c105165738023041622ec0a28ae10ade0db41b083b1154657c43d387ef25a62b1a1b6c023028a108c0cf8a91077a0fb40508ae10e6e61420a2c31315ce0e3c45d891b028a0db43fc8423033e0f3a1b6cae902c2290a0a2c8bb06260d841968ae5158e2a8c1d8802306262b9c105838f15d2131c8fb83cf0fda0a9c3f18145256e2ad2189c76f11760a7c1b683130afe246c39c4313853e0db42708ae500465d1cbca8aa315c2008c2a087e902b23c3418982d7158d0db601186b1154605644e583bb20723b921b0c76f1a7241a20a2c3a31522108c0cf8aa307664b4c3fa87ab06c21fac3658ae9117616f457086b12f12246c19686050fae2b9425786630e0a522c4d1948d2bf6051487943619546033c01185bd31462b821afcab5158e2ba455180392c521f741e94347820e2a442628679013e2b4c1a3802301ce030414f8e7e868f041c91e809e85db09d4a2942ab933a5f7213ac27504861bec15580911fba5ddc04f82ed1ee10bbe4e58ee085db00e47769021124a0dbc1c542ab84ea1bec866888704ea09f44ec8a7c84eb090c311893d1ee1096e12d84a08487090c48891a3001a09d4bbb97470292141c28981f92c0657449a7849d077109d612194c9119a14f212dd7dd0a79090e37d85e526d23dc413e893c844b00e47b840a18142041c2f180050046426408382e5000a039c14f88b908b9077e6468c851906077c6314215916201320efc37b1521044634d82171b0a4f7449a410f81225c82050c111021e028408841dda2965ca2088c1110bc6504c7538133000a281407389f10f021cdc396858f024e14f48a583010f125ca2088c5e30222504c0028133140a039c0ef81dd2109077ea228a470f021cdc399916e83bb044409985e30cc218ec2dd94132bc65e440938b130602474421c843b25ba5f2c0adc2ab04ed04ce2f186610b76504c45e91a101223a0408b8d17051a423c14f85190e661c9457785cf1fae221c8be87c282230284087d1a10846067a050c5e305ca4262042c005079d00a601480d5011500a604b80910142000c04b8357003a4c0c02080850052044408780912af653f456e84b71265028655e8039096e2aca04bc0030082025c0568389003a0244087808502223dc40ad81331de60282099c0ad01d250e409989610b6a16ec2d6846126de0ff42a982010a6201ccb61897882b70444112836c8143025c1c480ad0006010407482a71ee209acc4a80912872007412c815b0caa08540508eb91e923cd47a0803b03d219e4a0387b53152077c79e40a18caa01040ee8f251d6a3c4478e86790c6a00ec0f48319280e1ed49e18f19103211ec05097bd1e2d077632a85ed1d9207a412187b51eb63d8c17781dd1fe24cc47ac42438bda02b40f487b51032090c7dc83e30d0a20dc31884610a7e4f8427784f91a063e62121c1e90f6a206401d85ed280e18d40ee82431f220f8c9c0424380820fec7cf8fb309de028210ac6551fda3f2c7a38f231ec23edc76693350c6a1a143da83df10323e8c05084ef1a065d520efc8190141056e15f9902814313449f085270a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x50541548063000a43341c38b6125e22452017c06b0e6600bc14688cc805f00bc04880010167002c868406b81c200bc03586f10166018c1c382a9235a09b400285db012257e408b84150b6e197431e848116a64bc45b0813306d901ae01780910002176c059861722b20584868802f055201aa059c38d005f02cc0468d19005e23348998111045a1cf48b88181000a0a34154815916a65e2c1d48eef1a09060605988cd226600bc0468111051a1cf4211902b03c10446059802f011a1c9438c811114c202ba088c7250e32532c017808d1a32001405988cd226603842ed8091055207343568d5317a61ae479592f129b204442e08b52822306045c683f7205624cc0884181a86a06042e7402f919a067c0468d19079629bc059873305fe08741d8860501220aa43269133051a47f468b86832d163bbc0178f951a1e221466f419f810a02ce0489225011a19740cf82ab0165067e04892250552233468b917d01aa036c0468d190846067c32e819301c21d5c11685f1132639ac4ac984514ee1a2c41d815902be0cfc5578f3103ce16fcac240b38122489415488cd1a2e45f406a80db011a346432e819301c20a9c21181c303aa1cf41468d1f02b215b4059861b0586076c41d8855074a5842059cf852022098c05942ab81c21d542f9834d0fb5087646687330e7a46fa0dec1bd205106962f993ce818b031464c8a9705f6069410e8c6f188e0efc74a421d992e5e440d0c2e3193d031654b8005188e031464f802718de0dbcaff40c5af22009c64b80c5189a0d7463782d72ffa3272062d4f5067a05d436a8159192e1dc4013813f18de0f3c1b7870d05ae1d7c64e85750342562498f821d141e009c64580e7018a3534732421d843a46c415542e3952e311c637836f05c60014afa802685c7311c8458005077d031606280c11915051617197ab028905fe53f832302fd1086708903708ca40b2162c005040b157c21084310ae610ac5688c1b28422a0c1028c2717e20b145d6971723ee031c3fa87ab0866061c8b581ae8867309c8fb87f110462a0c385815f0866033c19687f905fe0bda162ca83040a1c2c47e84370cbe197421f87f9136a0b140019203226e3be221fc2a9184e2fc43b58a83019e548c21f866505ed10fe5f8815f262610ccb759518886f2a0c10282f701220cb4a9180cf17e22a0c38588ef0fe2208c2198d170ab110ce26584d5261e3082218c421162a10ae3b8855f0b1d10960ac8e14884315c425d8b16883f17cc2f880d68833596c2e741b584b206d220ac26d0c4258fa207caa928110fd622384a087c761241c343dfad82033a1e9d077234e21ca0e9c2c903a60b2a1dfc3c1077e009a1dec57f053e18ca117c801045d0e761dd839c872b0e041ca40f38a1203ca1d1c5d30f2506c62d281b0865b1ac4196416f8d1e039a0a7cbd1029d00fe01f816e86f7081461c43758bca10ca037c76b00dd006e00c801a81471dbc0514317acd20c5a1b6c4252eb10d860d28ce486bf2f6429e434789de3302189c04908ed0bfe399882a858f0b1c48a42ab8eae117a117ca871ae9085e1ab88428213081c08441b18b624b3a0cbc63f0c7100be7778523005d05fe7868ff1062229fa08dc5890236065c0e390250ae25afc72081b10b12157c0bf8217032e046c81285712d7e071c385858b1b522d743fa87ab0fe21e8467592692ef204fc43c951100da368c05d84d505fd065e2c496bf023612d401184c115d2085c0bf81971a6a0d8c20c81b1096a13040bf82170236008c0cb8d3515d2162c2c487a11046218ca5f82f71d462ba421b842d2b0248846f387531bb5065e25a84c1032e4a646ed4197896a13045748589122e03fa08dc1b1068e085c2c484a101f205fc2af819704320aac22b83132fba1d6c2bd822f17a2046a1a3c5892376128a189c17f0b1212842af81b101f20aac22b81972b36086410b90190e1643142bd85310b6a08ba155c49b0eb6481a117d7b30555085e2c4817f0362085c0cb822e855708647f397e6845f1284acd97d7011657e210bc589042e15c425a9024842f008cac1856f099d07b68ef97cc8363162429e417f82fe12d426081b11bc105fe0bf8da5036315941d1417f8976158c6dd41459282286a067cc2b019e30a40a28c01098a12ac4fd8d9f1829051660680cf185230ac25f84a513f630540488920819f30ac25d8c0c813f20c441787a10f4e05fc0f681b0810740a40098e4480eb01d408b403395d200cc5698083013e13141f289cc813f00cc569836115d1020e0418a91158e2b8404f80cf15cd027e04f855f1a322ba4019814515a5027e574803315a6027c0a2c4c51399027e91e8023043a027c0c590d515c9027e0418a91158e2ba491e802327f21fd43d58c3915c23b4c551403380664a0c0418a91158e2ba4019923d00464fe43fa87ab0fe2218c41183c318720514575876b139a03047f1814d2f222b8c57086bb068e1b7404f822f036e07b427d852a813f140427981af03da14aa019cae915ce290c0a28ae70106024410b809f286224cc0198ae30556617c42c95e28067020c5488ac715d2001401183c301220514575809f0d76133453e80331ee1033e8dc83a2813f027cbc88ac715d2020c5488aa3077e027c91e802323ee1fd43d58c390d3622ec570815913964a7c7728ae50e6a00ac1e791fd0e2e) (q (ReplayFast.packedGroup 6 0x1d401e809b00e2013cb5b8b2a809f026c038804f00b200140558d33276202240778dc2815702acaba808c815702ac04683571aee013c10983d119f201d402c8381006634cc0b380050792008c6e78d5c815700141f6409b800a013c076808881270f248c34089811a0d5c6bb804f042633e401183c107a21fd43d5806d1b4201d401e805904b22624019856b02b20fb476783c91aba06240f981af02ca058c05e80bf0eea1ed49e3404f811a0d5c0368da100ea00f41538059148e0054048800105a61a6c002804f0c4615ac0ac89050101013e02c8075148e0014046806d1b42024400080631aee0d5c0198dd307d21fb43e7869b002a00f415382591baa1bd46e680890ad605641c38ecf2b5e174c88b823b009e0b72046c0331aee0e4c7b8407599f2374c03a8a47190601b46d084b331f6370c0a68dcd011a008c28183c51aee026c0498dd481375ddc019855f0191024e011888f0065023603a923d31f501d66418dd3006602346ea80750046024c05d8d772a7a0df49fc87f10fea1e843d5951119f1024e0368ad51b4101d60368da1005e0244641821900e902360368da101220164311974700fe0234bf380d90b1a01b46d0809101260162046c05900da3684ba3807f0c46024464189872a7a0234049c2750b05023600083ed0dd2132406b406d9ba6304c876923d1aee00cc1078dd30ed602341ab83d90fe21e8402c80230ad601b41c08e351a6501b66bb8033041e374c3b5808d06ae0f643f8886300b2375437081cb0d3601b4000408d9aee00cc8768cf906de48f4177407d87d600ca02cc00300b2001404440599aee016403e8c05006601dc52397471ba201b403f95f91a2e5fc4acd8dcd0306008a03ecc051b42209403e803280b337546028dd30ec60164c7d807f000657e468b80332b360dfc0118d77137a33e202cd8eb011a30140018dd500660dfc6e987631aee01643f888632b8e37340498dc312420534620409389664784523408db1d61d5c3b08dd5180a1dc46e98dd131f601fc26097dd1b4200cc201840b06fe207c6e640898ad6109203dcad7011201f403d89d0811327d403c8a8080df09b41f790b68083010419c405b8a6608aa020c05b0c4600bc1728041000a1c9439985810e62186c2ee825900de4ab40f6976b23b213bc0738e7705061e04a82406f805e0b940d3405b8c4600bc17298d9219a00140b781811d4e1ccc2c0839f20e202d44c940418c0a067a01ec02f05c900e600e93470b02049401c843d007a010400182710c46022491e969d27a20e244af805b00de16442c781f724c20442037c01d268e00e421e803d024a010400182710042188c91e80e72d3a0e2402d858101124f444af8a2101721dc42ba857f0e6a51841f08fbb0a71017e8e683f125c1016e05588088083010402e826f012501660378032807b000c01c8021268e09c43118259084628f401e4039824a017c01c802101364b9c020801d1b8e105c9e9808d00b601640a7821b262a4bac16498152729026e02f8125003a1d5c6e391dd27a5017e01c82a7004200749a38a27159243fc02f82cb05a21234955809515f260544bb864927ce3e5474c81e480bf07c41654039803a1f84513803900424d1c00e90ff23ce017c33983b880bf58ac04d403980424d1c00e90ff29d600e40f8805e81373d440994039803a049401093470072017e7a891e7026500e656492ab003a026c12c90ff268e0394150865b00be3a64c0a897725761dccbd8803902a104ce0628a05098a31ca010c125026609c414f87710042163a099c125053e04ca0ccc7151bc904ce9a3820d0016552a092c01d024e14f421e8199024a04cc9a391e683331604172821d2e4d049600e81270a7a10f40998581268e000c04486210c36257c9f193d105ca01cc00f92e503b2049411b885f033104ce00e81270a7a10f49728df1091a52b49a3803300060964311827114b604cc1bb8db0826704cc789420d8c5a5bcc19c876f0d8e1be20a9d8f92b9a1604106853b008e40f40a98154841b42dc292853a819f2a1413d8c1d000a2c5c0a080cf13f20564106878301ce3972106c28d079209a45428bf3179e0dbc106428d97e6001458b8a8504f62f3c1e0833c841b2fcc542827b183a001458b8141019e27e41068be52de222b48da427baf22312c067cbf3019e30741f28005162e2a14613876d0519033e1558c27247a2a1413d80cf0ece2c5c146cc0b058a1dfc5e7427b851a09ea155ca85179e464c0028b16851b551c542427bae8e309c8b98269858a302a131c6c50d3108762d385b70c7a23d20f8d3730771079ea7e84bb1555078625f89d683ab2d5cb07419f833e058419c8fbe833f3efc19c86f1030200bc14f836a830310e4c114161805e0c52099cf6b1ed2403c87d4111945e351c25989de812b3acc95d904509a5017e7ec962b00bd0236c30809480d7174c710406785ce24ac174402f811a04cc033802f01220aa491280e100d5019e033808d051a19da046c02f1101019e51f88d300ce023445e802f0122216422386612bc61204224863d03860a342009203002209ec8f284eb0f35019e088802f00ce0244000930d0719044604881f100cf00bc04882a90e660384033800b00d712a499f4067805e02442248ea7088e1cc43998a6122e21ccc7c680670e6229840e182690e32) (ReplayFast.packedGroup 6 0x177402f8d3103424c5c03390572df63f041428e311e3e193c8f392ef10e901be47d828480cf017c00b800b1a620014c2a89991fae018c22e405f8036005c07080050016109cc35904704e209b402f8049219a038c03184392bf2345cb2a93670276258202fc01b208e09b41388259002e0a9c21180e10de2177402f80631b8a57e494092cc80bf006c823825900be108c1538dc480bf005c00286f10bba4b2c0ac808e80830a9c6834035a0ae110a00dc6f10bba189483a97910a7a289c1f795f90809005e37885dd002e107c31240178e521cd42c78017000a006c073800b25ee117200dc24d04da007400b86f10056001408b924300360b0c08b92f11a2e0e1c1e7896f2b5e0a6c07286432a2a294200dc6f1000a005c00e824d2bf2045c921802b0b6e10541c340178de20e1c2ee802b071a09b400d82bf00ce442430d95af20ae001400b835503f607dc0ff817102da00d408980d70e520d2c02087350b26057c995404190ca39ac3358126806b1bc488485bb0b023704b9580d6802f001400d803500561cd400b85811a3216843ea40178de21d543ae87350eb202bc34385dd000a415c1c6910900360afc005805f008210e4be883751a2e0bf400b404189de201a01ac2a700164d840ac851900e6057200dc00b0de20e3413682cb00360f246ec8eae80371bc41c6825900161bc439a82cb2212108c153955d1f2610e446687290792163c11b8126802f232c8aa4015a302005c00a83db233d005e11085f7002a25440c9800b04da54ec9069181001a005c030833b00360ff48cf9351244e1f5c5fc83c922a20b2c8479377284a0ef419698e92e4a520c20c401b802a1d2c1368658802b00542ed80cb04da483400c91810ef2006c2ef85a903260e3481486d901f61f446f98040802b032c13685a90b4e088431b80150222092c065826d006a177c2ed85a904420b2c316812101f601bc54687d68243176c07d85db09c2032c088826d006a0054165862d0db2104412583430ef2177c2d485a70bee088403787d70d262654a8b8347008101be3ad872316ca530c0a94015819604441a182d3006a0afc170872f019609b43bc85df0bb6064c153862d0736381c090801500dd04860ac801302aa624c20d406f84da18b436c806f0a4a01ec0d54111819609b41c1410980c206f2065cf710bb603ec08480cb0c3a2e02065c0cb0213188430f8adc806b006c2ed85a7006a187c16882c9272a0904557803504da3dc201ac5db0592169c00d82d1272a0b7cc35803501f6064c15381090b4e4e5401c85df0bb6044490f89af03aa46748108937281104462ed8741219e459420982a30c3a052c25041098b4e006c2ed82d105924e5401a896901f6177c0c982a71faa0754084974926760d6c25841098b52169c110835106822e047f580ca806b176c07d801b0bbe16a415394df287e00d40659010806b176c4b492ae8037176cb5b82210b4e16a401a82c3241a00341e485f70e1a295c867860f0326006c1c68d1f0b9d00d62ed96b7079217dc38685a714ae433c307862d006a096a07dc5f70846088407d85df165e1894137896329920f2408b82cb08124e3c8928109080e43f48a84109a6fe42449cc8e0d0fe503ee21180fb04da0424088824108220a3c8e7861f2a9904460848423240a03ec136937f006a0f243f2403584da48149bf910300d25ea4110806d05a20b24c0a9395006a183c4d3896108c65e2c50c41099d5203ee01c84230c5a1dbc0c994bb240a4304a9d980700d24a5c77886c902ea11ac38680fb0e5e5ddc08481750c5a087c1008137151d04265b2912e81f7055c316874102122a3c9b780fa821318b43b7887c81df443c11c40c986820d42061c3332272108205fc9ad01ad02f6999804e816b081c1e887f50f56030c08491f2816712f402740b1800a0564ac28ec88137030c027405383120dbc10483c102ce0bcc19b83d50e8a1d1c351839c80830a9c493948324ed00be12292aa801701040b0802f05ca3a9c2f185810016014c09397cb2e1e34ac18084e321b210e42dc815a8083002c29e802f80a6026c0008041005e02c4a358e25055209640028d170e6645f4398806316a65934a3894d91fad02c608b809b805e50e4045400baf22002c2f08de912da511c91e85e302b24f9c77488a68017002c330923d0ee237a40cb8b531f05002e6f4803d1c4a166c058833900a637a401e8e250016166c905972104ee28ec058405380a6026c058805301360434090409b871a026caa588d08157099c766409b853e014c04d82e521a2026c0b085e300a60b94898812703ba312a04dc53d00a700bc0298e251589014e04d802f00060aa43268ac51a2e02eca358005016636ac029875b075a314c6a480cf17ce2e945f087c9176a45948e896f880a700bc0018ac528d636ac05985cb000a026c08380ab2dee1edcb8a8b0d1c56175478a8053222a13bc0ac8c788157070c0018ac52bf2345cbe58d3d04a5026e5628737005e51ac04d80031a321cb439090310156345c0178003045e02cc6d595f92dee52a4b7c40ab805e51ac00182a903f202cc17582512dee0bda00ac525216e005204dc0050006345c39b8757005e478c1e796f50eb60aa41d7838306765ca417b40899dee236a03ac5df08725d72036c76f12c625ca02cc15913823b82027c06d1b42))) (q (ReplayFast.packedGroup 6 0x36140c68aef027e395ca48855f115a06da032c065003a57e400d8383123200dc06980d90036002c3b780db054645c4bdf870b30ba3cc206dc9ad219d019600e801b070600dc06983cf0e1a1dbc97880d900ca3a6cb7d40d9a5061f1411385ce81a700dc94180cf05ee057c069855f058a302461181cd071a006a069c0cf006e02ec0698769097600cc0118baf17d1034e9418037019e02ec5f88a83162a1dacb5a40a9803a3522043c01d08925bbc014c029016d01be25b8029a506128400e811701f20074a7b96bf0052369c3b480bb0066046c0d18022805302ec00d800b06ae12ec48996d107d21dac3fa87ab00de00a402480db01b251ec8128653088205c2037c0bb0152035405680d32f7e51ec812947d11fe1d6c2ad855f0af200b40db402980365b441ab891307d21fb43e787f50f5612ec01497d7010e32b433390251226083c05d806e810f5f5c81280bb0036002c09b91d11ab23c0c15f83b708fe3e22037c06f1ab20edc0c4812080df0f2400e801b00160b2413f82d90476058c17b9729071a1c340039350805303a400e977e80374a0c037801d094203e4a7b80e100364a0c537806f2d7e00a414c84a101ba007425d84b70ca61daca3e8b7707ae031c3fa87ed0fde1eac3e787cb010e09fc8e88cad0cce57ec302827904760b740f78121aff206ba070cf712506006c03780b7096a2bfc0b696be80df01bc00d928303ce3dc2037c0dd003a0952036d0a117a5006e1128f7101ba00a400e81172c1209f4090824100da03e45208e8300365c04a82401b803a037400d827d07624a0c13a862300de04c2036c0dd250606541da401b80da08947b8893301ba038494186cb072a1abc0d3801b025d069e06e801d23b501b61128f712506153415d86cb3122038406e861f0c32257400d822d06e201b20cac6230941023e04789c282bf23f425d88f68263057cb5f40dd98aa00a67b880dd005212dc94184b515fe108cb5f801d06f201bc17b981b022d00a601480dd0846090c0374029a506037421196bf026200a4c39803280534a0c06e84b700523dc2098c42314ba12dc6f7412f8b9e2bbc1b78d8481bb03747b89283025e2aaca7e84bb126504be00e82550ede4a0c1ad99110d9657b409880f90362452c2f786f881bb4a0c05b8037017603740e390252d7e1dac0ca812f1b4e046c0d1c1b919d504be94180b70ed6037481281c7017612ec67997f92c6606e4770818b0312157c8898db91ab204bc98f4195ad7e071c05b836f1c9e31420b8c1b919e5052e0a5804e826357b400e834f06a605c409883648323398c2418f0a82b700749e9413baf9e613a09cc01d257504462ee975e821f2f549d6832b2299041e0ac802d1dc902de05897910a7a35c400e905d15b6041c05b8b792f225d0c6de932f19e902de00e97911b7a041c6dd82190942330c46580d901a6037463f80b7032206545ce8d5b057a47b465740b7af22007410c89831986034c08384a1119623e408797bb076202da087c58516f25e446de855f1ae22b6c3b6877f19e9041ebc88dbd0af21c2c08383b10ff22b7408d8c34820f35c405bc15b1b79024600e83f481170adc5658d2106ba337a037c01d2dbd00de00e8116805312d409d401d803a002c045800300de0074005800304b200a42178003011600a400e800b2c16044405b893104d6166cafb80911bb206fca048d0321c261a426e82b520de602200ec029006e043c00e992105d9007604881a3003a041c37d8add096e53f2083c2ed006f0074b33801d01160a9c014800304b2069c01b91e706e23ab201bc01d0346413c00182590052022c1538107267a04e47cb8e750db60c8c01b878d0c221ee479d859f10960aa4a018f988273000c12c8138834f3da466b8b692ab9068e0d180298052022a0d1c1a30dda5d1c16d8091003a599c56e81a6834759bc048801d05b6599c0d181c72d7e069c56e83632a5e45e4a748280834f3dc40d1c091168e022c005800300df09ac00e9729054e599c03741a18f72212c3de88030cf253941d18f3a833f355448041978a0e4d9a0c9c209076e0f5a0c1c5b1049242fa01bc90f046208cc01b8e9e8143060c29e81830bc6002c01e8ea70326049c050866112120c043d1843910221c54c184193807a060c2f1800b024e10041808045087209f410a4183853e5e449054181ae665422035c5d700d505be64882cb05224f320b6c36f01fd059e6f58ee482cb35147244163824209da0b0c00b064901a60488d172bf2035406d8151088e09dc5ce80690c025f4c17c8e5304ad057e6d3815b8236466a0abc35b0eba57f42fd821682a719cc3a64151800e00020a7c00b13b1052e4a2803282773664700837d15fd04de339921a826700cc09f8022824b1b240d1406980ba01a42234105820a19f4152402981ba00a2090c01d03b6001c139411383c253f2064c0c9069d044600582ca81f7002c13e40e58ebe17e42ad40cb800a444a047cf95222210a2033c0671672298c1b18b3480cf019c533835914c9019e1b7835d1699017e49f85f8806b378c207401b935a257200bc6a9004a2572003c017001634c400d85dd0de2001c02f86270bea00d202fc0070036108c005825900dd001e00d842300164d1c82382591f8238c40038e7900be005c002936b1a3208f202fc01b0846005c00286f10016) (q (ReplayFast.packedGroup 6 0x6f40738163022e04c405080bf043a04340448e0b229a029c055410da2ce2f54053c1970219022605382a710a21ed408e8089032e5bec086c5df0092483482594c30ffa1d6c1318bc681135ca40da832f0676022205fc13101ce0a9c0de8003014238c40058267017e23ec1b440a1800e5bb2018c003037a039c153816302620284087816d00620434a3a4031801600c408f825d035a081476741ad88fe50aa08fd2d91c6d00c60058e3f006238cc71b8e0b275a00ec0d64031801638fc133803104ba02fc08f8ecf035a3b2a08fce3f040a06b47a28e5b1e423eac08f8fc8840b3f3c7a4906d1f5e3c9408fc11f050d06b611c87b91096438c0d68f3e821f066c005810f2572001c2928073009d043e7de819b00163f04b7696fb090a001c0c79796817f043c114904b290502860de80e7054e058c0058fbd040a3f047648f430c6a00ec6d940018002028200ac015017d089e0009566802f005400b41138002044a020c0010081089600089c884430054c8e421f8002344a10ec0013015086e000830a84330004a754173800205ca0ccc001033101660008058812b000404a421780020c7210ac00104790516000814484270004576421180021c52107c0011069061600a818481a3005406840f5802a03d204ec001013908360008cda82fb00040be420b80020b5205cc001017101ee000807a840f00041604201802a4d720fdc0152c7d07ce00a91ae83e300041b041ef802a358a0f6c00106bd028e00a80a283cf000427b41e5800211720f0c001071507760008eb283b7000441e41d580020e220e6c0012291072e000853c838f000490741c3800240820dfc001123d06f60009690836f000452441b18002300a0d7c001289106ae0008c4a834f000450a41a3800227020cac0151235063600089f282e3005451c416d80025f420b1c0012f3d057e00093e282a700544dd4151802a26d209bc00113ad04c60009376824f00544ce4121800252b208dc0151325045e00093d0820b000452d40ff802a2542071c00101c5039e00080e681f3000410f40ef80022742074c001143d03860008a1681bb00044e340db8002280206cc0150b8503560008a0281a7000452740bb8002278a054c0011459027e0008a3481270004518409180022932043c001143901be0008a5480db000450d40698002276a031c001145500de0008a3280530004502401d8002288a00dc001024d00562c08001a506007408b8001043211ca000c01b003a00540a88001006e00a499880868053034c034801500de054c00d801d02a20004941800b01de024468b802900c61ad435680930dca22dc394816304422674123402981b601b401492831bfe38045cc8d99111e3452048c01b002a034c00e8001013e1ad4048409f802a006c00e86ad0001024600a80d300d2006c00e8151006e490c5e994d7010d01be06d8387003501a69418d850036005401b818d00da02ec1ab8069070211442e7965928c901a600e95f9003600540a8803725060244250800100de42e49bf844900921794866850d09ae01a4012987080df00740b1801480db006c00e801502a2000401b80a900524a0c577801500662bfc037801d00360544223840d118a00040368b01250600a4577803315fe01bc00e801b002a0544223840b15f61aec5668a6f00021a6c1ab93dc80db01b400d4029803a006c00a80010d360544941835701a603540148033097612d448988c914e2111c20680ef041615c45678afd0eda0f4c0368b028053035400a80d901ba03bc0148d7909763652014c02901aa034c00d801d002a054400080dd088e103404f80ef01b203842b886b11bb9038600d835722e50376941801b06ae037206cd28300360d5c06c80dd823630ba06cc02901aa034c00d801d002a0544223840d013e037406d80d91b01037601480d50036007400a8151088e103404f84bb01ba367406cc9171451027e06a80d3003a006c00a8001004612ec4738b9b00db372c37486ef0d661aac036402981aa007400d801500021a6c0a88357013e008c25d84b50052111c077840301b22e5204fc7650422007400d801500021a6c01b80bb06ae038443983d3013e04fc07440ef803600740a8978e81d30354069801d00360054000928306ae1ad435687d501fe2674014985f2cf612ec68840e181aa034c00e801b002a000434d815106ae15c408d8565088e1034205840301b2375c4c686b50d5a170c22a8bd281ab034c00e801b002a000434d815125060d5c57780910806021c28680dd08a20364b3280d481bb034c06dc01d00360054358800081b31d9443040d5a50617a425d8dec81a7006c00e801502a2000401b80a9a8ea021a032c2ad01de407a00ac01b071a034c00e96fb00ca006c0058015006e02a4164801d1a2e0e0c06a928306760364082953b1116096a06cc01b07060cec032801525060e9c3728f828153019400a80a900360e0c0699283003a5ca419d80d9074e1b946a440d981a65ca4941953b01b65ebc04840a9806e034c941801b001600740039729010e0b2405493310dca111c145953a802b00dc069801b003a036400a80072e52021ca9d8ab6802b0364032876f003a034c06d80152df5036e00d801d1219036600d8383003a019401b95f912320afc1d8928314de02ec005835723e2474433686710b9e) (ReplayFast.packedGroup 6 0x47d203bc6af01fe1c24385870d0e3a1c6c38087590d6200143b780b3018e056401d80b91dca033c04b8cf105e20c440688077000e032203bc1591dca068c7b3859303ee0e0423e81fb033a390c300807700f6033453640d196a22ae2059c70d0e3a1ac40028159007602e477280b3034500ee0ac803a819f2b0c09f8b5a818f363c5c8815902f62bd205cc3b307822d6a04bc39d256e2e3a046cb4103263352032c0050379015602a913c80c33a3c07b405d83e63ada02dc31302d9016606381f0802304dc02c400380420a7c008809700de000c0058429053e0044005806f052a4c6436396f300b600e413985db02a218f436291d90d961dccae898e123f2588c030849f044d004601e806f00161bec7398011001601bc0018fd5012a05fa008c06f0171000e010800300220c1c00586912cba4c64005954c8023017409a80190006002c010829f0022023403281e728f2093a008c12d0016008414f80112f3a447c19c8f71245602fe7dd808a811b008414f81dd01f5017601e800b03ba3dc4001800b04e60d6a001c003007b0a7c0104003804200f404683490006017405cc00b014709f4828405d8d1a20147c685af02e1000e046805d06920084005803d000604e412495070d1a05c47c6408d80de002c010803d011a09e4828408d804200f40058b1c80df6364010403d801600f43658466807b002c9e781a50bee0d4c0fb819924b50086005803d039601bc277802104b20234002800101ce084405185e10416504c73b829c814701bc000808d03960844292851b007a5f2c45e800b020a006cb6085db023644cc24d820103fa0342046c02100de072c0058334804300f4010806f0d5a178400580050e661cc4be591d901ce1e0416388e30a223dcc09d8b44804300f4005808d00420132046c00b0df6053c1ef406f8002072c01e800b2f960014073806f11ae3ab431e913304420842037c06f007a001407381e5004639e40db91b903c101be00580b1011a12ec25f806e80c7069c112836f06ba018a04bc03902c102261ac8f70807b00f40e54081925a3b32039d52f0dfa546c147815080cb0c0c1828019282100be09680ca805b00b4018923d0afe045c07385750ee2183c86793b3319252ac38491390062056c91c8117211a3eec027802f135e2a9c07480791ca100be0838b7319de0eec6ab402da47a056c00b87270e3648f409893ab26d6001c723923d037a15fc01680e7054e001c34d800b06ae020200bc0170e1a001c018800b000a087c098811701ce080cb5b82c9005e09dc05583ab320607f403283310ee2126c00d406584ee5adc4a6962f1e5a43d2017c00b002e00c400280e710be5adc386802f0706002c032893702322242032d03b039500be00b870d0545005e018800b02e600140988117286a005c017986b05924924b2582a5282a16bc1c282532b5d00be00b8173000a04c40038031001600bc3b880b930d60b2413b9249091100eea4f935f1dc900be00b8173000a045ca1a803100160b24c8181ec802f00ec0b98005022e50d41f183830dd21abc354801712f600942d7802f03f207fc0518591003500ee0028117286a05d400383e3151e580407a4031800a045c0b181bd006200ec0ad8065043a532491c90ef04ee16a49f980731c9a0d14b16979101f101ce9989483038d019601d815b006209640de80e7054e002c1ab8089019e043404b80730d3602040328f991f9638dc7d288af315e26fc0a08b3a80cb02240678065011200ec0ad8031019e01cc05f82770262095cb1785ff01ad025e01d8031019e056c0448277037a045c0988097017e02aa039c031019e01ca086c03b0062033c0ad808904ee058c032899e819f022401d815b2ddd022601d815b2dbe00c40038073837a0f7201dc03104b206f401d8073000e0712039c0310076188c08b816d00924d9c03a83ff2f22006a01dc00b00e63f0407381bd00620964153800b1d9200ec32a81e8807705b407382a702c61ee4425803b1e7e4e347a3403b81ce0a9c31a82590076195c33c8fbe80e7108c01880e7022e002c03980891f8202fe169816323a2058c07382a7037a00c412c8277017e033c23d955c819f172cb348f97311a08d40d781a0817f06f4073803104b20a9c0b1811727e63c3ca3f85b71f76450cc5798e681574004387409784b2039c153811700160d5c7cc98af012e5074a3f827680e7108c01880a704ee4d94032c0e70062058c0de80a704ee172c12c82a700160cbc1c0812900ca01cc0c7831708f61e2a039c73500e50196055955d2cd23cecc468064815755747cc40a786ae025a044c26b144100c600181bd01ce0a9c08b8089014200c40558e4d00161954b3482350f7a200c1ab8459014e111434d947f161a02045e1814726166232055c08901ce02840de80310006058c05f80ab2a76112420840bf80065bba055c2a7014f002c32a84591f261a6c0538e0b1d6a08fc76640a7b15e13bc5838e3119423c7a018c0a10112000c073816302da00c4053800b054e38c478f8fa91f8209847df40a7aa764744067818d036100c6050800300620124c238089037a039c15384471c9a2c345e18ec9275a08a47d3813f137d028604480a126ce5e440d540a18112039c15381bd00060284003845881433b24003800b2dba38dc7168e3908f6555a044c0310006)))) (q (q (ReplayFast.packedGroup 6 0x2c8309729046a1ed486598af04ee2fd47168f1700d2097a039c00b0a32145c039888d0a320572039c00b25ed014e33c8e1b016d01260398089009264949b5805a809302242418e7926d6532421c804926e2022c01881d91f2a014c08b83ff035d022e9b580490bbe4dc410a8ee9074206fa044c47f1f79016e02d8031000a085202dc0a30102022402d820f1d91016e051843b08460204b6086fb00023f047b882ed020a01fc234805b1f623eb47ce832304ca17aa044c13d2a0d021e1598e5c810300047e0992505d901fe153817280fb0b440028ee900f700840ac407780620194774402180ee45dc0f28021013901e61cb933c80ef00143b8857f000620fa039c0031f8101c608a821c80d350a49354067879a0072031d3e7009d014e05680e280a31dac1f9403b818a31cc2628028806f11240038fba804b086c91e8023006e35e40128d81006605a401d80251b0200dc6bc803304361aec98784cb00a25fa46bd81cf00e5014610d81f500a22194027405183ea00dc6bc8033004a360410d86bb039e43546bd403b904e1e94028803a804b086c91e80251ad2086c031804f007a15fc0294037842e00cc034804f00ce360401b90f5099601c4011814100f201dc3d4881d0a0a1a7401d407780ee01e610d877100d2013c0338037256200f403880230daa157c2b485931af607d438584e1126e0394015984880ef019c6c08069009e01c40118141006e086c87a807700760564a998f070aea03ca03bc02306f6352c5ab91b280cf086c0338073af22013a033c21b00e2019a034d791043500de0ed821b1afe347401b814d1ad201a403e8d8080d3086c0a68068804b009401b4071a47a086a034c037004a35a2033c03d00ce007400a978502a6253a033c06900ce01be00a86fa80cf01a403380150aea523c35c835709de0564a4f803d01022dac5678d970f3a3652034c4ef02b2527c031803d0c46007400a806901420642034c39103a24c62033c4ef02b2527c031803d0ee61b240a680670c4615d422d801d002a0a541c180a125621e2472f4067802a5f1a031c0230076051c2778c8880a70654319403b99ce038425f8cdc804b009425c8032804b108c002801d002a1dbc03c803b0006009402998e10df61ce401c80630afe072a031c159234633a40b2809a80a7108c0e597c9003a108c00280790076072c1ab83b10abe15fc0ac8ec92b56527c4e5876b016900ee00284b900450096018815b037a221a00ec01500064d440f58153003a14dc0e5401d802a000c9a881eb02a600140ac91a327ce02c477480e9098a33ba00ac76f0d621abc01d801d002a01bc012873f03de1c2c0a985f5024a416c6be83732e8a05e2012c015000e1b9c02986a90d5e1ac4002876f00561c7406b94cb004a019cafe976300e216ac0314067802a188c357801d00761ac400283f902b2066a031c19d02ae3b8200ac6af002a1c740378071003a00ec358819b211e05e200ac05300de007435786b10ede1cfc031806700d2096413e82770dd250548c6908f002a03ac217406980a601c435880052dda06747644067803a014c037876f0e7e1abc07a818504fa01cc3a740638d6200140ac801d033600ea029c01d00761ac4002815903361ac49a2401d803a1cd47c1401d800a1ac40ac801d00a600ec0a18ec880a71aa43578053024e05f200ec6a90d5e014c093801d01ba2ab42598aa4803b1aa43578053024e001400e8069169212cc59f401d800a1ac40ac86a90d5e014c093803b0282018c2e780870aea01b4b92844d0039018e35486af00a6049c03181af19ed018e35786a900a6049c2598d09094e3402029c6b10e361dbc3af86c90e6a018c35781512f621aa476b86492fea5d8403d807100a65054398803b000a01dc033888900fe0f0c07e407f99c6527cb4d407781ce1a9c0bb40638e361dbc00294152f622d5c66c8f71097e018a038c6b10561014e357871b0ede5054bd88735000a014c1df83b3078201ec0448b4a80a71c6c3b7875f0d8e5054bd887350d521abc358800500a6152c0ac8391293e0c3476c40538d5e1c6c3b7875f02a21b24a0a97b10e6a00ec35486b1000a2d4c76b827f0c920a5cbfa8053078a019c1c84053804e30b406d820d189231a463580ed02d6062c3d780991052151201dc6b10076014c3b794152f6201c415b8f7080e300ec3b78053282a5ec4358800501160e42029c6b10d521abc09380b1011a1ac400280970abe01fc10386af0d52049c001803b0ede1cfc01583b1004a02c4038875d00ee1dac1eb87ed0f9e027c05d80d301de03c4334823b04fe164c0fa81f70d060d5404980530151027e35880b1097e013a03fc6af0d52049c358807e812f1ac435486af0162049c046809f012e1ac435486af004a02c40388127000a08248fb87f50fda1eac3e780b301a619a413f815903463b940d991b50056061c34180928167027c35886a90d5e02c43b5812700ee026c0dc8212813f1ac435486af024e00140e640978d621aa435780b1024e001404b8b89094a013a04bc6b10d521abc058812700ee0f04046c09f0966360a03dd7b10ebe5b94149815080ef1ac402780b1097e03a201dc6b1000a1c34385803b168203a466a8cdf01621dac04687f50f5615541db8189017900ee03b87e30fda1c3438e86b1000a081c01d80b10172) (q (ReplayFast.packedGroup 6 0x510402e8fc1008e056402084ef0a2e018406f831f1d2e3dea014c01313860042009c0050072004c0144039810600a2016d0bf0b624acc12b92650211004e00990b100f60042009c001005a004c19d8017adf6003a009c02d005200040268083005200040268013250a000c0eb8017002a113a016c005005200b4008808300a500b60148159005a13bc014800104e6060c13e82590082004400191111f8201841918039084600ac03c4039aff63f0a016c0290f1e0562013c33b004d0056000800f0b561ffc67f85dd233e00543144029805600b2000c001002200a401c80731ee20c7c7c14039800200de00880359f060c9c764403382023dc2014c001002200a4001806500f900a6000801b9dd20042000c041002200a40048001006a006c019843b006e01cc7b8830f213603148379855078e074ca608237025d00de0148035003600441b38f71006200a401a8033084610d400d8001001200447e0895705661d0c7e6401b808a00040089285025a146404a843b0dfe0084c34910b059608dc34a869100364bb42a84035806a00c40148037005600e421180010012004421a8fc11fda0acc52c8e5c807300a45a380378022520c01a8029006e00c421180010012004421a8fc10452420c0434037806a00c40148045000200441fd9369004216a4c3481dd061100d60088f71061e0c8476c80111ee200ac7684029808210d401984230052010c01b8073006a62bc27795170dbd00d601a8029006e01cc7f08010806f00d40088f71061e3d7201ac0330846010421a80290086371494240298066108c02084351f2662bc014955c806700cc04a85a1002100ce0158095005b45dc00840299d9213e401e919d23ce13fc02b8fb2804f5ca4007c00f0355005e0e98c54802b00e40088027002e00540474017802e004c31180410c2e00f4211800905a204ac01481c903ae122cbb6801b127a017c2d997c10b5500a601e82cb010605641118428804f00547ca40178c460132004c017004e188c0048049126500260048f70804f00247b2802d0013001c00880770066012c0198e6d002e10e401380070bbe00a498b803d0596012471e84ef0a2a00d400440338022001c8bb4029800e009c7e1801124f61074096804b00ce0552013c0590082012401480170092010406284b3004e4bb469291ef19024bcc0ef4027a68e039c74e4017802e01049a380270075005e9a38017000e00b4088401788ea0044774804f0066005c37586f30016177c0288381006e43bcc3440378bbe00da028c5df03022a7c17a404f802211d4a414037953e0c0a00bc475002d00ce2ef93472ebe616423a85df006600440d494828067002c23a80110216520a016c04904e900960358234804723040b340179f2a00460e1800faf2248f40ac97c900aa01243b89791247a0564bfe806f0006003c00b91e701ce04c408b82a70022007401882950df235ac27386cb017e4042008c0032f92005c8f38011005a044c7b84011a47a1dc4001806f2f225ff4007801723ce045c0ac8449088617d4008941d1f765a2c273847b1daa05340d740118a72004439d80a50e12188489c838d0961005e0079791247a0564031400faf2248f40ac97c90abe5ff40378003002a1cd400780171d32078c012893300a2013c1f683c105de03cc680806d006e13149344017af92003c00a97910006467400b4011816200c425f8010802f48f4011837b004a045c84680e70066272c4998ee100ea00c43f883ed02f61e845ab91610c1e005c67d4075a7b25b346f3406f807248f403a80a700de3dc4089893280eb5f2491e979102b2000cc93923d00ab01547644051809e0144019403b816e00ec25f80d480a3008c0a0802516ae0f9c6f380911ace014202fc0130ce6040c95588412126263a02cc04103c9015e2a480ad26de07549bd86492726086202ac57f029501060208005054e051400282a701ce39e2020c003008200141538055004256147e086530265015602080550642001415383271ece002c07389e480ab010409e800500561ccc45782b9055a0c6479a81631cdd010600282a700aa015ca2f81592c1a008428b8003002a14644468cc700660ddc020405780aa3b8402b830f063e3aec0158ee480af3e5402ac00b054e014c03f98ac80a70014039807a808304dcade8a29000a2db4060813f078a0a9c73c8f8311d23b22013c0412dde0004211802680830484b6f805300ea0154b6f80530f1209642ef800b1f82108c0a4977703ee53247f48e03122200349a78a8f1a6e4bdc020405588465b7c02485df04ea5d7a029cf9f085a38c2020cb8b1cf1009e7e080531f7d003e02b87270e6a009c02a804126d6075400784490395010601387270e6a0154007873100b201040f240598e621cd41684057804e15e400a92810e4e1cd42a7800f0e361cc401c935b112602bc346805700b2115c00d4059927e640c6c382af03c9015e9b580ad00be110a013d4090e6a1cc41649409001e079439a87312911003e39a8731002a15fc2ba923d2812009c02b9281292a11848be800f003e5184c2382cf055e067c5a980c31875015e2ba9409247a1cd439882c901cd009e2ba857f002a015c00385750e4e1cd43989409247a165c0fa917d059a50241578027018a3f0445b867916ae016473e407380ca0014039815880d3) (ReplayFast.packedGroup 4 0x5e2006c0030012000413e800b000a0b440088ee900960084942400580060024000827d001a00ac0188004801b000c004800104fa09dc19d804b025a0704942802d1e6604a2002c0030012000413e801104ee0cec00582590082380c01287b51026003c0428005071e0032007c0030012000413e82770676002c0b782cb30d20a3ca3685a909b6429a006cfc121063ae41448e5c800b0e644c54003800600140398011002600d2002c01100260062001c011002600a40098011000600041398241138642c40194003802600040018005001e003400b400f8022000c009800f000e00667c183291f85003e00880050006004c00c812d00e64e84007801a8033010400280110006004c000803f1dd2008c034945d003251fa011c0012c9a0c9c7ef400f8002388c007401b8002387400740058022000c005801300020014277800d04ee001c01c800104ee001c00d400d89de0044787833b1eae0074011812d250a0034055401d803a4b2a01cc12d0e2601f2002c003000a01cc09680110016004c065807c800b00440018013000a001c77440058002010412c80110006004c13b92591c8e62bc00283271d8100160208644800700140098011000600a600a89c28007004c000827d000609cc2fb8259002200a434685dd2a9203640918fe50066))) (q (ReplayFast.packedGroup 2 0xc6c039800d0016421a006c1bb1d61002600880030b4100167ae8003800a000c004800d0006003c004805a801b003400a400f800602040028003001200360138382800b00140018009000209f413b8011001a00bc774947f02be51fc00f80710005003600280030012000413e800b001a1794866801d0a26) (q (ReplayFast.packedGroup 1 0x42000c0110002000ca4180071fd90026001927a800300040088003001201cc8294009806e0006018800900e600040088005063638e40048011000a) (ReplayFast.packedGroup 0 0x2200047b8830f0009000600080730012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38707 : (runProg 6 (evenMask 217) (s38707,get4 s38707 0) p38707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h76 h82 h88 h90 h96 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u104 := (R u40 Z2030 40)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7642,(R u1 Z3 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4788 u96 96),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1763 u102 102),Z5275,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),(R Z5869 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z165,Z3986,(R (R Z7843 u44 44) u108 108),Z165⟩,⟨Z1025,(R Z4930 u76 76),Z1025,Z1025⟩,⟨(R u40 Z1939 40),(R Z5382 u102 102),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2921 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4246,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R Z5052 u76 76),Z1280,Z1280⟩,⟨Z2155,(R (R (R Z5556 u90 90) u102 102) u120 120),Z2155,Z2155⟩,⟨Z3124,(R (R Z7158 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z589 u44 44),Z4574,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1429,(R Z5160 u102 102),Z1429,Z1429⟩,⟨Z2387,(R (R Z5723 u96 96) u102 102),Z2387,Z2387⟩,⟨Z3327,(R (R Z7516 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R (R Z7681 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4820 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5299,Z1817,Z1817⟩,⟨Z2689,Z6776,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z201 1),(R Z4038 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1072,(R (R Z4969 u76 76) u90 90),Z1072,Z1072⟩,⟨(R u40 Z2031 40),(R Z5415 u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2988 u62 62),Z6999,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4302 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1302 18),Z5076,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2186 u108 108),(R Z5601 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3212 126),(R (R Z7316 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,Z5196,Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R Z5754 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R (R Z7535 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7725 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z948,Z4864,Z948,Z948⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5334 u90 90),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),Z6830,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,(R Z4096 u76 76),Z261,Z261⟩,⟨Z1111,(R (R Z4993 u76 76) u102 102),Z1111,Z1111⟩,⟨(R u40 Z2047 40),(R (R Z5512 u90 90) u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3035 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z472,(R Z4392 u90 90),Z472,Z472⟩,⟨Z1375,(R Z5108 u90 90),Z1375,Z1375⟩,⟨Z2300,Z5636,Z2300,Z2300⟩,⟨(R u126 Z3228 126),(R (R Z7405 u24 24) u88 88),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z705,(R Z4733 u76 76),Z705,Z705⟩,⟨Z1512,(R (R Z5224 u90 90) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2539 113),(R Z5786 u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3498,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,Z7766,(R u65 Z126 65)⟩,⟨Z980,(R Z4905 u76 76),Z980,Z980⟩,⟨(R Z1922 u102 102),(R Z5363 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6893,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z294,(R Z4156 u102 102),Z294,Z294⟩,⟨Z1168,(R (R Z5022 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2125,(R (R Z5536 u90 90) u96 96),Z2125,Z2125⟩,⟨(R Z3095 u44 44),(R (R Z7113 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R Z4502 u120 120),Z512,Z512⟩,⟨Z1399,(R Z5138 u96 96),Z1399,Z1399⟩,⟨Z2349,(R (R Z5677 u102 102) u120 120),Z2349,Z2349⟩,⟨Z3264,(R (R Z7498 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z721,(R Z4759 u102 102),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z5808 u102 102) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R (R Z7592 u44 44) u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7648,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4792,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,(R Z5281 u102 102),Z1789,Z1789⟩,⟨Z2665,(R (R Z6726 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z177,Z3998,Z7852,Z177⟩,⟨(R Z1048 u17 17),(R (R Z4938 u76 76) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1943,(R Z5386 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2943 113),Z6971,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4262,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1286 u90 90),Z5061,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2168,(R (R Z5563 u90 90) u120 120),Z2168,Z2168⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7164 u44 44) u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4595 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5165,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2454,(R Z5730 u96 96),Z2454,Z2454⟩,⟨Z3359,(R (R Z7520 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7692 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u18 Z878 18),(R Z4824 u90 90),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1822,Z5308,Z1822,Z1822⟩,⟨(R Z2696 u120 120),(R (R Z6794 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4054 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1081 18),(R (R Z4973 u76 76) u90 90),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 Z2035 40),(R Z5464 u102 102),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2992 126),Z7014,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z1306 18),Z5080,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5608 u102 102),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u126 Z3216 126),Z7340,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z689,(R Z4663 u120 120),Z689,Z689⟩,⟨(R Z1495 u95 95),Z5201,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R (R Z7743 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z952,(R Z4872 u102 102),Z952,Z952⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5341 u96 96),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z269,(R (R Z4110 u76 76) u120 120),Z269,Z269⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5004 u76 76) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u40 Z2053 40),(R Z5517 u90 90),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3050 127),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z482,(R Z4408 u90 90),Z482,Z482⟩,⟨Z1382,(R (R Z5112 u90 90) u120 120),Z1382,Z1382⟩,⟨Z2326,(R Z5653 u96 96),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,(R Z4738 u76 76),Z709,Z709⟩,⟨(R u126 Z1535 126),(R Z5228 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2543 49),(R (R Z5793 u102 102) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3527,(R (R Z7563 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R (R Z7787 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z995 u24 24),(R Z4911 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1927 40),(R Z5367 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2826 63),Z6921,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4190,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2133,(R (R Z5540 u90 90) u96 96),Z2133,Z2133⟩,⟨Z3101,Z7125,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4520 u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,(R Z5144 u96 96),Z1403,Z1403⟩,⟨Z2355,(R (R Z5708 u96 96) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4771,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5259 u96 96) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z5819,Z2594,Z2594⟩,⟨Z3595,(R (R Z7618 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7657,(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4797,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,Z5288,Z1799,Z1799⟩,⟨Z2671,Z6737,Z2671,Z2671⟩⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,⟨Z1057,(R (R Z4943 u76 76) u102 102),Z1057,Z1057⟩,⟨Z2015,(R Z5394 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6980,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,(R Z4279 u102 102),Z390,Z390⟩,⟨Z1291,Z5066,Z1291,Z1291⟩,⟨Z2172,(R (R Z5574 u90 90) u120 120),Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4604 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,Z5174,Z1464,Z1464⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z5735 u96 96) u120 120),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3380,(R (R Z7525 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3760,Z7702,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z885 u17 17) 18),Z4842,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u40 Z1830 40),Z5320,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2700,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4068 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1085,(R (R Z4980 u76 76) u96 96),Z1085,Z1085⟩,⟨(R u40 Z2039 40),(R Z5474 u102 102),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u126 Z3003 126),(R (R Z7030 u44 44) u108 108),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4370 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5085 u120 120),Z1343,Z1343⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R u126 Z3220 126),(R (R Z7391 u44 44) u108 108),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z693,(R Z4682 u120 120),Z693,Z693⟩,⟨Z1500,(R Z5208 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z5765 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R (R Z7545 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,Z7755,(R u1 Z90 1)⟩,⟨Z965,Z4879,Z965,Z965⟩,⟨Z1894,(R Z5352 u96 96),Z1894,Z1894⟩,⟨Z2766,(R (R Z6858 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z273,Z4127,Z273,Z273⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5010 u76 76) u96 96),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2107,(R Z5522 u90 90),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R Z4434 u102 102),Z492,Z492⟩,⟨(R Z1390 u95 95),Z5120,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,(R Z5658 u96 96),Z2338,Z2338⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7481 u44 44) u108 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z713,(R Z4744 u76 76),Z713,Z713⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5236 u96 96),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2547 49),(R Z5798 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,Z7567,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z149,Z3880,(R (R Z7808 u44 44) u108 108),Z149⟩,⟨Z1016,(R (R Z4918 u76 76) u120 120),Z1016,Z1016⟩,⟨Z1931,(R Z5371 u96 96),Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4210 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R (R Z5033 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2141,(R Z5546 u90 90),Z2141,Z2141⟩,⟨Z3112,(R (R Z7132 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4542 u96 96) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,Z5149,Z1407,Z1407⟩,⟨Z2363,(R (R Z5714 u96 96) u120 120),Z2363,Z2363⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4775 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,(R Z5264 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2621 113),Z5833,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,(R (R Z7626 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R (R Z7673 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4816 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z5293,Z1812,Z1812⟩,⟨Z2682,(R (R Z6765 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R Z191 u76 76),Z4026,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1065,(R Z4950 u76 76),Z1065,Z1065⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5405 u120 120),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2961,Z6993,Z2961,Z2961⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4290,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u18 Z1296 18),Z5071,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2182,(R (R Z5584 u90 90) u120 120),Z2182,Z2182⟩,⟨(R u126 Z3208 126),(R (R Z7311 u24 24) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4614 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R Z5187 u120 120),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R (R Z5747 u96 96) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7529 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R (R Z7718 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4856 u96 96) u120 120),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1847,(R Z5330 u90 90),Z1847,Z1847⟩,⟨(R u113 Z2727 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,(R Z4084 u76 76),Z244,Z244⟩,⟨(R u18 Z1095 18),(R Z4984 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u40 Z2043 40),(R Z5491 u120 120),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3018,(R (R Z7068 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4380 u90 90) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1366 u31 31),(R (R Z5104 u90 90) u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5628,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u126 Z3224 126),(R (R Z7400 u24 24) u88 88),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨Z1505,Z5217,Z1505,Z1505⟩,⟨(R u113 Z2535 113),Z5779,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R (R Z7555 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R (R Z7761 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z970,(R Z4898 u120 120),Z970,Z970⟩,⟨Z1913,Z5356,Z1913,Z1913⟩,⟨Z2776,(R (R Z6877 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5017 u76 76),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2113,(R (R Z5529 u90 90) u120 120),Z2113,Z2113⟩,⟨Z3071,(R (R Z7102 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4470 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1395,Z5130,Z1395,Z1395⟩,⟨(R Z2344 u111 111),Z5668,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3253 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,Z4752,Z717,Z717⟩,⟨(R (R Z1631 u24 24) u31 31),Z5243,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5803 u102 102),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3561,Z7584,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,(R Z3974 u76 76),(R (R Z7833 u44 44) u108 108),Z159⟩,⟨(R Z1020 u82 82),(R (R Z4926 u76 76) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u40 Z1935 40),Z5376,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u40 Z2871 40),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z335 79),Z4226,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u17 17),(R Z5040 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2145,(R (R Z5552 u90 90) u102 102),Z2145,Z2145⟩,⟨(R Z3120 u108 108),(R (R Z7140 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,(R Z4554 u102 102),Z579,Z579⟩,⟨Z1411,(R Z5154 u120 120),Z1411,Z1411⟩,⟨(R u126 Z2380 126),(R (R Z5719 u96 96) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R (R Z7511 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R Z4781 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1759 u102 102),Z5269,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2632 113),(R Z5844 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z7637,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7643,(R u1 Z4 1)⟩,⟨Z758,Z4789,Z758,Z758⟩,⟨Z1765,(R Z5277 u102 102),Z1765,Z1765⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨Z167,Z3990,(R (R Z7844 u44 44) u108 108),Z167⟩,⟨Z1031,(R Z4933 u76 76),Z1031,Z1031⟩,⟨(R u40 Z1940 40),(R Z5383 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4254,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R Z5054 u76 76) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,(R (R Z5557 u90 90) u102 102),Z2156,Z2156⟩,⟨(R u63 Z3137 63),Z7159,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4578 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5161 u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u126 Z2390 126),(R Z5725 u96 96),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7683,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4821 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨Z2693,Z6778,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1074,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1074,Z1074⟩,⟨(R u40 Z2032 40),(R Z5424 u90 90),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2989,(R (R Z7004 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),Z4306,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1303 18),(R Z5077 u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2187,(R Z5604 u96 96),Z2187,Z2187⟩,⟨(R u126 Z3213 126),(R (R Z7317 u24 24) u88 88),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z669,Z4656,Z669,Z669⟩,⟨Z1490,(R Z5197 u96 96),Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5755 u102 102),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3437,(R (R Z7536 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R Z7726 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z949,(R Z4865 u120 120),Z949,Z949⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5335 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,(R Z4104 u76 76),Z262,Z262⟩,⟨Z1112,(R Z4995 u76 76),Z1112,Z1112⟩,⟨(R u40 Z2048 40),(R Z5513 u90 90),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z3037 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z475,(R Z4394 u90 90),Z475,Z475⟩,⟨Z1376,(R Z5109 u90 90),Z1376,Z1376⟩,⟨Z2301,(R Z5647 u120 120),Z2301,Z2301⟩,⟨(R u126 Z3229 126),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z706,(R Z4734 u76 76),Z706,Z706⟩,⟨Z1514,(R Z5225 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2540 113),(R Z5789 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7767,(R u65 Z127 65)⟩,⟨(R u18 Z984 18),(R (R Z4907 u76 76) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1923,(R (R Z5364 u96 96) u102 102),Z1923,Z1923⟩,⟨Z2806,(R (R Z6896 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z4164,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R (R Z5023 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2128,(R (R Z5537 u90 90) u96 96),Z2128,Z2128⟩,⟨(R Z3096 u44 44),Z7115,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4506,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,(R (R Z5139 u96 96) u102 102),Z1400,Z1400⟩,⟨Z2350,Z5689,Z2350,Z2350⟩,⟨(R u63 Z3269 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z722,Z4761,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,Z7596,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3647,Z7649,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z762 15),Z4794,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R (R Z5282 u102 102) u120 120),Z1796,Z1796⟩,⟨Z2666,(R (R Z6734 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z179,Z4002,Z179,Z179⟩,⟨Z1051,(R Z4939 u76 76),Z1051,Z1051⟩,⟨Z1944,(R (R Z5387 u102 102) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z6972,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4266,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1287,(R Z5062 u96 96),Z1287,Z1287⟩,⟨Z2169,(R Z5567 u90 90),Z2169,Z2169⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7165 u44 44) u108 108),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4596 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5168,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u40 Z2468 40),(R Z5732 u96 96),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3372,(R (R Z7521 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7693,Z35⟩,⟨(R u18 Z879 18),(R Z4827 u96 96),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u40 Z1824 40),(R Z5310 u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2697,(R (R Z6795 u24 24) u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z226 65),(R Z4058 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1082 18),(R (R Z4975 u76 76) u90 90),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 Z2036 40),Z5466,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2994,(R (R Z7022 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),(R Z4334 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1308 18),Z5081,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5609,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u126 Z3217 126),Z7350,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z690,(R Z4664 u120 120),Z690,Z690⟩,⟨(R Z1496 u95 95),Z5203,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),(R Z5759 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z7542 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,Z7744,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4873 u102 102) u120 120),Z960,Z960⟩,⟨Z1871,Z5345,Z1871,Z1871⟩,⟨Z2750,Z6845,Z2750,Z2750⟩⟩,⟨⟨Z270,(R Z4116 u76 76),Z270,Z270⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5005 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2083,(R (R Z5518 u90 90) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z483,(R (R Z4410 u90 90) u120 120),Z483,Z483⟩,⟨Z1383,Z5115,Z1383,Z1383⟩,⟨Z2327,(R (R Z5654 u96 96) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R (R Z4740 u76 76) u96 96),Z710,Z710⟩,⟨(R u126 Z1536 126),(R Z5230 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2544 49),(R Z5794 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,(R (R Z7564 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7788 u44 44) u108 108),Z139⟩,⟨Z1004,(R (R Z4912 u76 76) u102 102),Z1004,Z1004⟩,⟨(R u40 Z1928 40),(R Z5368 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2846 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4198 u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5027 u76 76) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2134,(R (R Z5542 u90 90) u102 102),Z2134,Z2134⟩,⟨Z3106,Z7127,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),(R Z4524 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z5145 u96 96) u120 120),Z1404,Z1404⟩,⟨Z2357,(R Z5709 u96 96),Z2357,Z2357⟩,⟨(R u63 Z3273 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4772,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5260 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5820 u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,(R (R Z7623 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7662 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4806,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,(R Z5289 u120 120),Z1800,Z1800⟩,⟨Z2672,Z6738,Z2672,Z2672⟩⟩,⟨⟨(R Z188 u76 76),(R Z4014 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1058,(R Z4945 u76 76),Z1058,Z1058⟩,⟨Z2016,Z5398,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6982,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4280 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1292,Z5068,Z1292,Z1292⟩,⟨Z2179,(R Z5577 u90 90),Z2179,Z2179⟩,⟨(R u127 Z3164 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4606 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,(R Z5175 u120 120),Z1465,Z1465⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z5736 u96 96),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3397,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R Z7707 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R (R Z4850 u96 96) u102 102),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u40 Z1831 40),(R Z5327 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2706 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4070 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1086,(R Z4981 u76 76),Z1086,Z1086⟩,⟨(R u40 Z2040 40),Z5481,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3005,Z7032,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),(R Z4374 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨Z2235,(R Z5618 u102 102),Z2235,Z2235⟩,⟨(R u126 Z3221 126),Z7396,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z694,Z4694,Z694,Z694⟩,⟨Z1501,(R Z5211 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z5769,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7758,(R u1 Z91 1)⟩,⟨Z966,(R Z4880 u120 120),Z966,Z966⟩,⟨Z1896,Z5353,Z1896,Z1896⟩,⟨Z2769,(R (R Z6874 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z275,Z4130,Z275,Z275⟩,⟨Z1129,(R (R Z5012 u76 76) u102 102),Z1129,Z1129⟩,⟨Z2108,(R (R Z5523 u90 90) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4454,Z503,Z503⟩,⟨(R Z1392 u95 95),(R Z5127 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,(R Z5659 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,(R Z4747 u76 76),Z714,Z714⟩,⟨(R (R Z1628 u24 24) u31 31),Z5237,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5799 u102 102) u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3540,(R (R Z7573 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3881,(R (R Z7810 u44 44) u108 108),Z152⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4921 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1932,(R Z5373 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2852 127),(R (R Z6948 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4214,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1236,(R Z5034 u76 76),Z1236,Z1236⟩,⟨Z2142,(R Z5547 u90 90),Z2142,Z2142⟩,⟨Z3115,Z7133,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4544 u96 96) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,Z5150,Z1408,Z1408⟩,⟨Z2366,(R Z5715 u96 96),Z2366,Z2366⟩,⟨(R u127 Z3296 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4776,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1737,(R (R Z5265 u96 96) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R Z5835 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,Z7629,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R (R Z7678 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R (R Z4817 u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,Z5294,Z1813,Z1813⟩,⟨Z2683,Z6767,Z2683,Z2683⟩⟩,⟨⟨(R Z192 u76 76),Z4032,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1069,(R Z4959 u76 76),Z1069,Z1069⟩,⟨(R (R Z2027 u104 104) u111 111),Z5408,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2965,(R (R Z6996 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4296,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u18 Z1297 18),Z5073,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2183 u108 108),(R Z5598 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),(R (R Z7312 u24 24) u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4616 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,(R Z5190 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z5748 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R (R Z7530 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3771,Z7722,(R u18 (R u1 Z43 1) 18)⟩,⟨Z917,(R Z4857 u96 96),Z917,Z917⟩,⟨Z1848,(R (R Z5331 u90 90) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2731 113),Z6817,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,(R (R Z4086 u76 76) u102 102),Z247,Z247⟩,⟨Z1096,(R Z4987 u76 76),Z1096,Z1096⟩,⟨(R u40 Z2044 40),Z5492,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z3024 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4384 u90 90),Z455,Z455⟩,⟨Z1369,(R Z5105 u90 90),Z1369,Z1369⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5629 u120 120),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u126 Z3225 126),(R (R Z7401 u24 24) u88 88),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨Z1506,(R Z5219 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2536 113),(R Z5780 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R (R Z7556 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R (R Z7762 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u18 Z972 18),Z4899,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1918 u102 102),Z5358,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u62 62),Z6882,(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z285,(R Z4146 u96 96),Z285,Z285⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5018 u76 76) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2115,(R (R Z5532 u90 90) u96 96),Z2115,Z2115⟩,⟨Z3086,Z7104,Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4476,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1396,Z5131,Z1396,Z1396⟩,⟨(R Z2345 u111 111),(R Z5669 u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3254 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R Z4754 u90 90),Z718,Z718⟩,⟨Z1659,(R Z5244 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R (R Z5804 u102 102) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3564,Z7585,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z160,(R Z3976 u76 76),(R (R Z7834 u44 44) u108 108),Z160⟩,⟨(R Z1021 u88 88),(R Z4927 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u40 Z1936 40),Z5377,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2881 u24 24),(R (R Z6955 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4230,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,(R Z5043 u76 76),Z1273,Z1273⟩,⟨Z2146,(R (R Z5553 u90 90) u102 102),Z2146,Z2146⟩,⟨(R Z3121 u108 108),Z7144,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z586,Z4564,Z586,Z586⟩,⟨Z1412,(R Z5157 u102 102),Z1412,Z1412⟩,⟨Z2381,(R (R Z5720 u96 96) u102 102),Z2381,Z2381⟩,⟨Z3320,(R (R Z7512 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4782,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1760 u102 102),Z5270,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2633 113),(R Z5847 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z7638 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7644,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4790 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1770,(R Z5278 u102 102),Z1770,Z1770⟩,⟨Z2647,(R (R Z6717 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z173,(R Z3994 u90 90),(R (R Z7845 u44 44) u108 108),Z173⟩,⟨Z1032,(R (R Z4934 u76 76) u120 120),Z1032,Z1032⟩,⟨Z1941,(R Z5384 u102 102),Z1941,Z1941⟩,⟨(R u49 Z2932 49),Z6961,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,(R Z4258 u90 90),Z349,Z349⟩,⟨(R Z1283 u90 90),Z5057,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2159 u44 44),(R Z5559 u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3140 63),Z7162,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4584,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5162 u102 102) u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u126 Z2393 126),(R Z5728 u96 96),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R (R Z7518 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z7689,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4822 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1819 40),(R Z5304 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2694 u120 120),(R (R Z6779 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4971 u76 76) u90 90),Z1075,Z1075⟩,⟨(R u40 Z2033 40),Z5436,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2990 u62 62),(R (R Z7011 u44 44) u108 108),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4314 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,Z5078,Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R (R Z5605 u96 96) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3214 126),(R (R Z7318 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z671,Z4658,Z671,Z671⟩,⟨Z1492,Z5198,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z5756 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3439,(R (R Z7537 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,Z7729,(R u65 Z65 65)⟩,⟨Z950,(R Z4868 u102 102),Z950,Z950⟩,⟨(R Z1868 u108 108),(R Z5336 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2743 113),Z6836,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z263,(R Z4106 u76 76),Z263,Z263⟩,⟨Z1122,(R (R Z5002 u76 76) u96 96),Z1122,Z1122⟩,⟨(R u40 Z2049 40),(R Z5514 u90 90),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3045 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z476,(R Z4396 u90 90),Z476,Z476⟩,⟨Z1377,(R Z5110 u90 90),Z1377,Z1377⟩,⟨(R Z2318 u47 47),Z5648,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3232 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z707,(R Z4735 u76 76),Z707,Z707⟩,⟨Z1517,(R (R Z5226 u90 90) u102 102),Z1517,Z1517⟩,⟨Z2541,(R Z5790 u102 102),Z2541,Z2541⟩,⟨Z3510,(R (R Z7561 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7768,(R u65 Z128 65)⟩,⟨(R u18 Z985 18),(R Z4908 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z1925 40),(R Z5365 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2814 63),Z6897,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4174,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1174,(R (R Z5024 u76 76) u102 102),Z1174,Z1174⟩,⟨Z2130,(R (R Z5538 u90 90) u96 96),Z2130,Z2130⟩,⟨(R Z3097 u44 44),(R (R Z7123 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4516 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨Z2352,(R Z5690 u120 120),Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z723,Z4768,Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5255 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5812 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7650,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4795,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,(R Z5283 u102 102),Z1797,Z1797⟩,⟨Z2667,Z6735,Z2667,Z2667⟩⟩,⟨⟨Z180,(R Z4006 u96 96),Z180,Z180⟩,⟨Z1052,(R (R Z4941 u76 76) u96 96),Z1052,Z1052⟩,⟨Z1977,(R Z5388 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6974,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4270 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1289,Z5063,Z1289,Z1289⟩,⟨Z2170,(R Z5568 u90 90),Z2170,Z2170⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7166 u44 44) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4598 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5169 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z5733 u96 96),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3375,(R (R Z7522 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7695,(R u1 Z36 1)⟩,⟨(R u18 Z881 18),Z4831,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u40 Z1825 40),(R Z5316 u96 96),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2698 u120 120),(R (R Z6796 u24 24) u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4062 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1083 18),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 Z2037 40),Z5469,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u126 Z2997 126),(R (R Z7027 u44 44) u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1311,Z5082,Z1311,Z1311⟩,⟨(R (R Z2214 u44 44) u47 47),Z5613,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u126 Z3218 126),(R (R Z7357 u44 44) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z691,Z4678,Z691,Z691⟩,⟨(R Z1497 u95 95),Z5204,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),Z5761,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7543 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7746,Z88⟩,⟨Z961,(R Z4874 u102 102),Z961,Z961⟩,⟨Z1873,(R Z5349 u120 120),Z1873,Z1873⟩,⟨Z2753,(R (R Z6851 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z271,Z4122,Z271,Z271⟩,⟨(R Z1126 u88 88),(R (R Z5008 u76 76) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2084,(R Z5519 u90 90),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,(R Z4426 u96 96),Z484,Z484⟩,⟨(R Z1388 u95 95),(R Z5116 u96 96),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2329,(R Z5655 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z7442,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R (R Z4742 u76 76) u102 102),Z711,Z711⟩,⟨(R u126 Z1546 126),(R Z5231 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5796 u102 102),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3531,(R (R Z7565 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7789 u44 44) u108 108),Z141⟩,⟨Z1005,(R Z4914 u76 76),Z1005,Z1005⟩,⟨Z1929,(R Z5369 u96 96),Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6935,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4202,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5029 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2135,(R Z5543 u90 90),Z2135,Z2135⟩,⟨Z3108,Z7129,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4538 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1405,(R Z5146 u96 96),Z1405,Z1405⟩,⟨Z2359,(R Z5710 u96 96),Z2359,Z2359⟩,⟨(R u63 Z3274 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4773 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1733,(R Z5261 u96 96),Z1733,Z1733⟩,⟨(R u49 Z2598 49),(R Z5825 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,(R (R Z7624 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7663,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4813 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5290,Z1808,Z1808⟩,⟨Z2673,(R (R Z6743 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R Z189 u76 76),Z4018,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1063,(R Z4948 u76 76),Z1063,Z1063⟩,⟨Z2019,Z5399,Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4282,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u18 Z1293 18),Z5069,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2180,(R (R Z5581 u90 90) u120 120),Z2180,Z2180⟩,⟨(R u127 Z3165 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4608 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1470 u31 31),(R Z5180 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z5740 u96 96) u120 120),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3412,(R (R Z7527 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7708,(R u1 Z40 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4852 u96 96),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1834,(R Z5328 u90 90),Z1834,Z1834⟩,⟨(R u49 Z2707 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4078 u76 76) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1093 18),(R (R Z4982 u76 76) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u40 Z2041 40),Z5488,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3008 126),(R (R Z7054 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4376 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5102 u90 90),Z1356,Z1356⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5622 u102 102) u120 120),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u126 Z3222 126),(R (R Z7398 u24 24) u88 88),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨Z1502,Z5212,Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z5770,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R (R Z7553 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R (R Z7759 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z967,Z4885,Z967,Z967⟩,⟨Z1911,(R Z5354 u102 102),Z1911,Z1911⟩,⟨(R Z2774 u62 62),(R (R Z6875 u44 44) u108 108),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨Z276,(R Z4134 u90 90),Z276,Z276⟩,⟨Z1141,(R Z5013 u76 76),Z1141,Z1141⟩,⟨Z2110,(R Z5525 u90 90),Z2110,Z2110⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4456,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),Z5128,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z5660 u96 96) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3249 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,(R (R Z4748 u76 76) u120 120),Z715,Z715⟩,⟨(R Z1629 u31 31),(R Z5238 u102 102),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2549 49),(R Z5800 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,Z7577,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z155,Z3885,(R (R Z7811 u44 44) u108 108),Z155⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4923 u76 76) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1933,Z5374,Z1933,Z1933⟩,⟨(R Z2855 u120 120),(R (R Z6949 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4216,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1254,(R Z5038 u76 76),Z1254,Z1254⟩,⟨Z2143,(R (R Z5548 u90 90) u120 120),Z2143,Z2143⟩,⟨(R Z3118 u108 108),Z7135,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4546 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,Z5152,Z1409,Z1409⟩,⟨(R u126 Z2377 126),(R (R Z5717 u96 96) u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,(R (R Z7509 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4777,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1752,(R Z5266 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2623 113),(R Z5840 u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3618,Z7633,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R (R Z7679 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),(R Z4818 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1814,(R Z5295 u120 120),Z1814,Z1814⟩,⟨Z2687,Z6768,Z2687,Z2687⟩⟩,⟨⟨(R Z193 u76 76),Z4034,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1070,(R (R Z4966 u76 76) u90 90),Z1070,Z1070⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5409 u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2981,Z6997,Z2981,Z2981⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4298,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1298,(R Z5074 u90 90),Z1298,Z1298⟩,⟨(R Z2184 u108 108),(R (R Z5599 u96 96) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3210 126),(R (R Z7314 u24 24) u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4634,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,(R Z5194 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R (R Z7531 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z7723 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z922,(R Z4859 u102 102),Z922,Z922⟩,⟨Z1854,(R Z5332 u90 90),Z1854,Z1854⟩,⟨(R u113 Z2732 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z249,(R (R Z4088 u76 76) u102 102),Z249,Z249⟩,⟨(R Z1100 u24 24),(R (R Z4988 u76 76) u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2045 40),(R (R Z5510 u90 90) u96 96),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z3025 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4386 u90 90) u102 102),Z459,Z459⟩,⟨Z1370,(R (R Z5106 u90 90) u102 102),Z1370,Z1370⟩,⟨(R Z2241 u111 111),Z5630,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3226 126),(R (R Z7402 u24 24) u88 88),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z703,(R Z4722 u120 120),Z703,Z703⟩,⟨Z1508,(R Z5222 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R Z5783 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,Z7764,(R u65 Z117 65)⟩,⟨(R u18 Z973 18),(R Z4901 u120 120),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1919 u102 102),Z5359,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2788 126),(R (R Z6887 u24 24) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z287,Z4152,Z287,Z287⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5019 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2116,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2116,Z2116⟩,⟨(R Z3092 u44 44),Z7106,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4478 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1397,Z5134,Z1397,Z1397⟩,⟨(R Z2347 u111 111),(R Z5673 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,Z4756,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5805 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,Z7587,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3978,(R (R Z7836 u44 44) u108 108),Z161⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4928 u76 76) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u40 Z1937 40),Z5378,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2912,(R (R Z6956 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4238,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,(R (R Z5044 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2153,(R (R Z5554 u90 90) u102 102),Z2153,Z2153⟩,⟨(R Z3122 u108 108),(R (R Z7147 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4568,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1413,(R Z5158 u102 102),Z1413,Z1413⟩,⟨(R u126 Z2384 126),(R (R Z5721 u96 96) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3324,(R (R Z7513 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4785 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1761 u102 102),Z5273,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2634 113),(R Z5850 u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R (R Z7647 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4791,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,(R Z5279 u102 102),Z1788,Z1788⟩,⟨Z2664,Z6721,Z2664,Z2664⟩⟩,⟨⟨Z174,(R Z3996 u90 90),(R (R Z7848 u44 44) u108 108),Z174⟩,⟨(R Z1046 u17 17),(R Z4935 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1942,(R Z5385 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2940 113),Z6963,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,(R Z4260 u90 90),Z353,Z353⟩,⟨(R Z1285 u90 90),(R Z5059 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,(R Z5562 u90 90),Z2167,Z2167⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7163 u44 44) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z618,(R Z4594 u102 102),Z618,Z618⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5163 u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2396 u102 102),(R (R Z5729 u96 96) u120 120),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3357,(R (R Z7519 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,Z7691,(R u65 Z32 65)⟩,⟨(R u18 Z875 18),(R (R Z4823 u90 90) u120 120),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1821,(R Z5307 u120 120),Z1821,Z1821⟩,⟨(R Z2695 u120 120),(R (R Z6793 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R (R Z4972 u76 76) u90 90),Z1076,Z1076⟩,⟨(R u40 Z2034 40),(R Z5457 u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2991 u62 62),Z7012,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1305 18),(R Z5079 u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2189,(R Z5606 u96 96),Z2189,Z2189⟩,⟨(R u126 Z3215 126),(R (R Z7319 u24 24) u88 88),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z688,Z4660,Z688,Z688⟩,⟨(R Z1494 u95 95),Z5200,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5757 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7538 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R Z7736 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z951,(R Z4869 u102 102),Z951,Z951⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5337 u90 90) u120 120),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z6839,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z267,(R Z4108 u76 76),Z267,Z267⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5003 u76 76) u96 96) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u40 Z2050 40),(R Z5515 u90 90),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3049 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,(R Z4406 u90 90),Z478,Z478⟩,⟨Z1381,(R Z5111 u90 90),Z1381,Z1381⟩,⟨(R Z2319 u47 47),(R Z5650 u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3233 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,(R (R Z4737 u76 76) u90 90),Z708,Z708⟩,⟨Z1534,(R Z5227 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2542 49),(R Z5792 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7562 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R (R Z7782 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u18 Z986 18),(R (R Z4910 u76 76) u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u40 Z1926 40),(R Z5366 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2815 63),Z6899,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4178 u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5025 u76 76) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2131,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2131,Z2131⟩,⟨Z3099,Z7124,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4518 u96 96) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R Z5141 u96 96),Z1402,Z1402⟩,⟨Z2353,Z5700,Z2353,Z2353⟩,⟨(R u63 Z3271 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4770 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5258 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z5814 u102 102) u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3593,(R (R Z7607 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7655 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4796 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z5285,Z1798,Z1798⟩,⟨Z2670,Z6736,Z2670,Z2670⟩⟩,⟨⟨Z183,(R Z4008 u96 96),Z183,Z183⟩,⟨Z1053,(R Z4942 u76 76),Z1053,Z1053⟩,⟨(R u40 Z1978 40),Z5393,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z380,(R Z4278 u102 102),Z380,Z380⟩,⟨(R u18 Z1290 18),(R Z5064 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2171,(R (R Z5569 u90 90) u120 120),Z2171,Z2171⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4600 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,Z5173,Z1447,Z1447⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R Z5734 u96 96),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3378,(R (R Z7523 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7696,(R u1 Z37 1)⟩,⟨(R u18 Z882 18),Z4836,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1828,(R Z5318 u102 102),Z1828,Z1828⟩,⟨(R Z2699 u120 120),(R (R Z6798 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4066 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1084,(R (R Z4977 u76 76) u90 90),Z1084,Z1084⟩,⟨(R u40 Z2038 40),(R Z5470 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z3002 126),(R (R Z7029 u44 44) u108 108),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4358 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5084,Z1341,Z1341⟩,⟨Z2229,(R Z5614 u120 120),Z2229,Z2229⟩,⟨(R u126 Z3219 126),(R (R Z7365 u44 44) u108 108),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z692,Z4680,Z692,Z692⟩,⟨(R Z1499 u95 95),(R Z5205 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),Z5764,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R (R Z7544 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R (R Z7754 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z964,Z4876,Z964,Z964⟩,⟨Z1885,Z5350,Z1885,Z1885⟩,⟨Z2765,Z6853,Z2765,Z2765⟩⟩,⟨⟨Z272,Z4126,Z272,Z272⟩,⟨(R Z1127 u82 82),(R (R (R Z5009 u76 76) u96 96) u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2095,(R (R Z5521 u90 90) u96 96),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,Z4432,Z485,Z485⟩,⟨(R Z1389 u95 95),(R Z5118 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,(R Z5656 u96 96),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R Z4743 u76 76),Z712,Z712⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5232 u90 90) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z5797 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R (R Z7566 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R (R Z7790 u44 44) u108 108),Z146⟩,⟨Z1006,(R Z4917 u76 76),Z1006,Z1006⟩,⟨Z1930,(R (R Z5370 u96 96) u120 120),Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4206,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1181 u95 95),(R Z5032 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2136,(R Z5544 u90 90),Z2136,Z2136⟩,⟨Z3110,Z7131,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4540 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R Z5148 u102 102),Z1406,Z1406⟩,⟨Z2361,(R Z5713 u96 96),Z2361,Z2361⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7506 u24 24) u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4774,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1735,(R Z5263 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2610 49),(R Z5832 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,(R (R Z7625 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7665,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R (R Z4815 u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,Z5292,Z1809,Z1809⟩,⟨Z2681,Z6747,Z2681,Z2681⟩⟩,⟨⟨Z190,Z4022,Z190,Z190⟩,⟨Z1064,(R (R Z4949 u76 76) u120 120),Z1064,Z1064⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5400 u120 120),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),Z6990,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4288,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1294,(R Z5070 u120 120),Z1294,Z1294⟩,⟨Z2181,(R Z5582 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3166 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4610 u102 102) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1471 u31 31),Z5183,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z5744 u96 96) u120 120),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3417,(R (R Z7528 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3765,Z7710,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4855 u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u40 Z1837 40),(R (R Z5329 u90 90) u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2719 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4080 u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1094 18),(R Z4983 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u40 Z2042 40),Z5490,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z3015 u90 90),(R (R Z7063 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4378 u90 90) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1364 u31 31),(R Z5103 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5623 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u126 Z3223 126),(R (R Z7399 u24 24) u88 88),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z696,(R Z4710 u120 120),Z696,Z696⟩,⟨Z1503,Z5215,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R Z5771 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R Z7554 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R (R Z7760 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z969,(R Z4886 u120 120),Z969,Z969⟩,⟨Z1912,Z5355,Z1912,Z1912⟩,⟨(R Z2775 u62 62),(R (R Z6876 u44 44) u108 108),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z281,(R Z4136 u90 90),Z281,Z281⟩,⟨Z1142,(R Z5014 u76 76),Z1142,Z1142⟩,⟨Z2112,(R Z5528 u90 90),Z2112,Z2112⟩,⟨Z3068,Z7098,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),(R Z4458 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,(R Z5129 u102 102),Z1394,Z1394⟩,⟨(R Z2343 u111 111),Z5665,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3250 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,(R Z4749 u76 76),Z716,Z716⟩,⟨(R (R Z1630 u24 24) u31 31),Z5239,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5802 u102 102),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3553,(R (R Z7583 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3886,Z7813,Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4924 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1934,Z5375,Z1934,Z1934⟩,⟨(R u40 Z2865 40),(R (R Z6951 u24 24) u88 88),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4218 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u17 17),(R (R Z5039 u76 76) u120 120),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2144,(R (R Z5551 u90 90) u102 102),Z2144,Z2144⟩,⟨Z3119,Z7136,Z3119,Z3119⟩⟩,⟨⟨(R Z562 u76 76),(R Z4548 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,Z5153,Z1410,Z1410⟩,⟨Z2378,(R (R Z5718 u96 96) u102 102),Z2378,Z2378⟩,⟨Z3318,(R (R Z7510 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4780,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1753,(R Z5268 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2624 113),Z5843,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3619,Z7635,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R (R Z7680 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4819 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1815,Z5296,Z1815,Z1815⟩,⟨Z2688,(R (R Z6774 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z200 1),Z4036,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1071,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1071,Z1071⟩,⟨(R Z2029 u111 111),(R Z5412 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2986 u62 62),Z6998,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z406,Z4300,Z406,Z406⟩,⟨(R u18 Z1299 18),Z5075,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2185 u108 108),(R Z5600 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3211 126),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4638 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z5195,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z5753 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3433,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3774,(R (R Z7724 u44 44) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z941 u17 17),Z4861,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1860,(R Z5333 u90 90),Z1860,Z1860⟩,⟨(R u113 Z2733 113),Z6826,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z258,(R Z4092 u76 76),Z258,Z258⟩,⟨Z1110,(R Z4989 u76 76),Z1110,Z1110⟩,⟨(R u40 Z2046 40),(R Z5511 u90 90),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3030 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z471,(R (R Z4388 u90 90) u102 102),Z471,Z471⟩,⟨Z1371,(R Z5107 u90 90),Z1371,Z1371⟩,⟨Z2295,(R Z5635 u120 120),Z2295,Z2295⟩,⟨(R u126 Z3227 126),(R (R Z7403 u24 24) u88 88),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z704,(R Z4724 u120 120),Z704,Z704⟩,⟨Z1511,(R Z5223 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2538 113),Z5784,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z7765,(R u65 Z118 65)⟩,⟨(R u18 Z974 18),(R Z4904 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1920 u102 102),(R Z5360 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2797 126),Z6891,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z290,(R Z4154 u102 102),Z290,Z290⟩,⟨Z1167,(R (R Z5021 u76 76) u102 102),Z1167,Z1167⟩,⟨Z2119,(R (R Z5535 u90 90) u96 96),Z2119,Z2119⟩,⟨(R Z3094 u44 44),Z7107,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4498,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1398,(R Z5135 u120 120),Z1398,Z1398⟩,⟨Z2348,(R Z5674 u102 102),Z2348,Z2348⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7497 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z720,(R Z4757 u96 96),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5247 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5807 u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3575,Z7589,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3982,Z7839,Z164⟩,⟨Z1023,(R Z4929 u76 76),Z1023,Z1023⟩,⟨(R u40 Z1938 40),(R Z5379 u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2920 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4242 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,(R (R Z5051 u76 76) u120 120),Z1277,Z1277⟩,⟨Z2154,(R (R Z5555 u90 90) u102 102),Z2154,Z2154⟩,⟨(R Z3123 u108 108),Z7150,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4572,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1414,(R Z5159 u102 102),Z1414,Z1414⟩,⟨(R u126 Z2386 126),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3325,(R (R Z7514 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),Z4787,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1762,(R Z5274 u120 120),Z1762,Z1762⟩,⟨(R u113 Z2635 113),(R Z5857 u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,Z7641,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38707 ok38707)
