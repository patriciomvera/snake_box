import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s11009 : Store4 := (node (node (node (node (node (lf 90119) (lf 8120901719) (lf 136354072559706) (lf 90119)) (node (lf 85772108734610) (lf 1941739) (lf 1004411579695415334) (lf 85772108734610)) (node (lf 1351813) (lf 2105583) (lf 1351813) (lf 1351813)) (node (lf 2072765) (lf 3473751) (lf 2072765) (lf 2072765))) (node (node (lf 10000375941) (lf 8389369885) (lf 1004406080123928584) (lf 10000375941)) (node (lf 48932092846089) (lf 16846315731) (lf 1044957721042681906) (lf 48932092846089)) (node (lf 127555698196616) (lf 3326211) (lf 127555698196616) (lf 127555698196616)) (node (lf 5839052807) (lf 3506539) (lf 5839052807) (lf 5839052807))) (node (node (lf 2885787659) (lf 860261) (lf 1004421473555382284) (lf 2885787659)) (node (lf 1286173) (lf 16712130775) (lf 1062972120894373958) (lf 1286173)) (node (lf 103365502861452) (lf 3522847) (lf 103365502861452) (lf 103365502861452)) (node (lf 128657491845258) (lf 3441023) (lf 128657491845258) (lf 128657491845258))) (node (node (lf 1204243) (lf 8121032805) (lf 1099000914557960212) (lf 1204243)) (node (lf 1319063) (lf 8389615675) (lf 1099000919121363032) (lf 1319063)) (node (lf 101717107957927) (lf 3547567) (lf 101717107957927) (lf 101717107957927)) (node (lf 1522279351986053138) (lf 119857237147676) (lf 1522279351986053138) (lf 1522279351986053138)))) (node (node (node (lf 1204359) (lf 16711885015) (lf 122606552866852) (lf 1204359)) (node (lf 5838675991) (lf 1958119) (lf 1004423674323501094) (lf 5838675991)) (node (lf 1499303) (lf 2056415) (lf 1499303) (lf 1499303)) (node (lf 17248526497) (lf 3375457) (lf 17248526497) (lf 17248526497))) (node (node (lf 1543577607) (lf 23623073880) (lf 1004421473286946824) (lf 1543577607)) (node (lf 101715094446217) (lf 1675405039932162148) (lf 1004421476508172344) (lf 101715094446217)) (node (lf 1400971) (lf 3326221) (lf 1400971) (lf 1400971)) (node (lf 126458200121478) (lf 3309941) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 5033517067) (lf 7852564517) (lf 1004392886789505044) (lf 5033517067)) (node (lf 51131384569877) (lf 66528440393833) (lf 1004423676739420234) (lf 51131384569877)) (node (lf 16040419495) (lf 3309861) (lf 16040419495) (lf 16040419495)) (node (lf 15906463885) (lf 100065759117336) (lf 15906463885) (lf 15906463885))) (node (node (lf 3422773267) (lf 2040041) (lf 1004406082002976804) (lf 3422773267)) (node (lf 1269903) (lf 2072701) (lf 1062977070374420584) (lf 1269903)) (node (lf 1515703) (lf 3293509) (lf 1515703) (lf 1515703)) (node (lf 119861130453138) (lf 1490998) (lf 119861130453138) (lf 119861130453138)))) (node (node (node (lf 73733) (lf 67626072694859) (lf 122609640030271) (lf 73733)) (node (lf 14429659287) (lf 7852679219) (lf 1004423674591936554) (lf 14429659287)) (node (lf 15637733541) (lf 1153058960071049438) (lf 15637733541) (lf 15637733541)) (node (lf 17181376672) (lf 3490145) (lf 17181376672) (lf 17181376672))) (node (node (lf 4765048839) (lf 876647) (lf 1099000913752653832) (lf 4765048839)) (node (lf 6789122479188201341064) (lf 136355885498596) (lf 1099000916973879352) (lf 6789122479188201341064)) (node (lf 12684976293) (lf 3326229) (lf 12684976293) (lf 12684976293)) (node (lf 14564253833) (lf 3449251) (lf 14564253833) (lf 14564253833))) (node (node (lf 1155085) (lf 16443547813) (lf 1004406080929234964) (lf 1155085)) (node (lf 121506572181645) (lf 66527500640313) (lf 1004421478253002834) (lf 121506572181645)) (node (lf 15973269646) (lf 3309863) (lf 15973269646) (lf 15973269646)) (node (lf 15906611341) (lf 138548666662936) (lf 15906611341) (lf 15906611341))) (node (node (lf 12013707411) (lf 8255266891) (lf 1004421475165995044) (lf 12013707411)) (node (lf 1826959) (lf 14020088513050138345532) (lf 7969732104954111623176) (lf 1826959)) (node (lf 94905178124558541550600218) (lf 3342667) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 65426781003847) (lf 1753174) (lf 65426781003847) (lf 65426781003847)))) (node (node (node (lf 2483200005) (lf 1810525) (lf 1004392885984198664) (lf 2483200005)) (node (lf 13745439023113) (lf 7718199347) (lf 1004413779524010034) (lf 13745439023113)) (node (lf 15637880997) (lf 3187075) (lf 15637880997) (lf 15637880997)) (node (lf 21744091140) (lf 3260771) (lf 21744091140) (lf 21744091140))) (node (node (lf 1188963496369373188) (lf 1990885) (lf 1004400582834143244) (lf 1188963496369373188)) (node (lf 7969822190145161560200) (lf 8121147447) (lf 1004418178912763974) (lf 7969822190145161560200)) (node (lf 12684927117) (lf 3391773) (lf 12684927117) (lf 12684927117)) (node (lf 127557845958792) (lf 3391869) (lf 127557845958792) (lf 127557845958792))) (node (node (lf 1171595) (lf 7047274535) (lf 1004421474092253204) (lf 1171595)) (node (lf 8117414155484147122316) (lf 136905641107641) (lf 1099000918718709842) (lf 8117414155484147122316)) (node (lf 133053122240658) (lf 3424567) (lf 133053122240658) (lf 133053122240658)) (node (lf 63228026216531) (lf 100066027552796) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 10182728842672787832836) (lf 15906726091) (lf 1099000915631702052) (lf 10182728842672787832836)) (node (lf 1351717) (lf 9445872513899808129212) (lf 8117306059743079727116) (lf 1351717)) (node (lf 68723570860061) (lf 3162451) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076798002144061571222) (lf 138552827412566) (lf 9076798002144061571222) (lf 9076798002144061571222))))) (node (node (node (node (lf 155655) (lf 5973401625) (lf 138553095848026) (lf 155655)) (node (lf 83572884127876) (lf 1941733) (lf 1004413778718703654) (lf 83572884127876)) (node (lf 1368103) (lf 2105567) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 3490135) (lf 16980091037) (lf 16980091037))) (node (node (lf 11074183301) (lf 138553297944732) (lf 1004411577682149384) (lf 11074183301)) (node (lf 10330573011789929414664) (lf 16309182643) (lf 1004411580903374904) (lf 10330573011789929414664)) (node (lf 1400875) (lf 3211529) (lf 1400875) (lf 1400875)) (node (lf 1468229559387742214) (lf 3285391) (lf 1468229559387742214) (lf 1468229559387742214))) (node (node (lf 5033271307) (lf 7047258149) (lf 1004423672578670604) (lf 5033271307)) (node (lf 15944730714125) (lf 16577880279) (lf 1099000917913403462) (lf 15944730714125)) (node (lf 129753781928076) (lf 3178789) (lf 129753781928076) (lf 129753781928076)) (node (lf 1810635) (lf 3506559) (lf 1810635) (lf 1810635))) (node (node (lf 3422724115) (lf 1621361843598311524) (lf 1004393987374891044) (lf 3422724115)) (node (lf 1319055) (lf 8255266907) (lf 1044957723861254236) (lf 1319055)) (node (lf 1107986675685179542) (lf 3178821) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1522279352254488594) (lf 136349911810076) (lf 1522279352254488594) (lf 1522279352254488594)))) (node (node (node (lf 80273610948740) (lf 136354006220952) (lf 122606687084582) (lf 80273610948740)) (node (lf 3691175955) (lf 893033) (lf 1062972118746890278) (lf 3691175955)) (node (lf 1892519) (lf 2023663) (lf 1892519) (lf 1892519)) (node (lf 12617973920) (lf 3408225) (lf 12617973920) (lf 12617973920))) (node (node (lf 2617319431) (lf 2883676) (lf 1004423672310235144) (lf 2617319431)) (node (lf 119307280490633) (lf 1675407238955417700) (lf 1004423675531460664) (lf 119307280490633)) (node (lf 1925291) (lf 3457297) (lf 1925291) (lf 1925291)) (node (lf 1777863) (lf 3342709) (lf 1777863) (lf 1777863))) (node (node (lf 13624254603) (lf 827429) (lf 1004393986301149204) (lf 13624254603)) (node (lf 51131384569869) (lf 66528306077785) (lf 1044957722653294666) (lf 51131384569869)) (node (lf 11409866894) (lf 3326245) (lf 11409866894) (lf 11409866894)) (node (lf 1941725) (lf 102264782405656) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 1925227) (lf 1004411579561197604) (lf 5570256915)) (node (lf 1826971) (lf 68727732084845) (lf 1099005867393450088) (lf 1826971)) (node (lf 1515673) (lf 3342661) (lf 1515673) (lf 1515673)) (node (lf 1089990970954113170) (lf 138550679928886) (lf 1089990970954113170) (lf 1089990970954113170)))) (node (node (node (lf 1409392645) (lf 50033349713947) (lf 127558314950719) (lf 1409392645)) (node (lf 14429642899) (lf 7986896979) (lf 1044957720505810986) (lf 14429642899)) (node (lf 12416508041) (lf 2105597) (lf 12416508041) (lf 12416508041)) (node (lf 2654308) (lf 3514795) (lf 2654308) (lf 2654308))) (node (node (lf 13356032135) (lf 942183) (lf 1004384090159480844) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 138554908754148) (lf 1004418178241675324) (lf 7969714099905612644488)) (node (lf 11476967565) (lf 3375385) (lf 11476967565) (lf 11476967565)) (node (lf 1908953) (lf 3539321) (lf 1908953) (lf 1908953))) (node (node (lf 1206980094170578948) (lf 1892455) (lf 1004411578487455764) (lf 1206980094170578948)) (node (lf 121508719730837) (lf 13872496543863466033208) (lf 1004423677276291154) (lf 121508719730837)) (node (lf 1378164161762451474) (lf 3162411) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 129757137682572) (lf 117657945423896) (lf 129757137682572) (lf 129757137682572))) (node (node (lf 14161191059) (lf 7181262891) (lf 1004423674189283364) (lf 14161191059)) (node (lf 999887088542466190) (lf 139104664527037) (lf 8117306057544056471560) (lf 999887088542466190)) (node (lf 1126003273486450842) (lf 3457359) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12618104419557713788950) (lf 1785946) (lf 12618104419557713788950) (lf 12618104419557713788950)))) (node (node (node (lf 172037) (lf 8389369947) (lf 1004393985495842824) (lf 172037)) (node (lf 31337759301653) (lf 16443662547) (lf 1004418177570586674) (lf 31337759301653)) (node (lf 101166211170440) (lf 3219847) (lf 101166211170440) (lf 101166211170440)) (node (lf 21744091140) (lf 3309923) (lf 21744091140) (lf 21744091140))) (node (node (lf 1122437) (lf 1990887) (lf 1004403881369075724) (lf 1122437)) (node (lf 3959660571) (lf 7986667575) (lf 1004421477447696454) (lf 3959660571)) (node (lf 15906349221) (lf 3359007) (lf 15906349221) (lf 15906349221)) (node (lf 7181393995) (lf 3416479) (lf 7181393995) (lf 7181393995))) (node (node (lf 1171591) (lf 6912794663) (lf 1004423673115541524) (lf 1171591)) (node (lf 8117414157133615890572) (lf 9445854497302812360920) (lf 1004423677678944344) (lf 8117414157133615890572)) (node (lf 133053390676114) (lf 3506487) (lf 133053390676114) (lf 133053390676114)) (node (lf 50033618214931) (lf 1277980) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 1243006692703223812) (lf 15772246187) (lf 1004396186532397094) (lf 1243006692703223812)) (node (lf 19596607525) (lf 210014909153342) (lf 8117540260117842952228) (lf 19596607525)) (node (lf 1548475) (lf 3277139) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061472918) (lf 117659958689846) (lf 9076798002144061472918) (lf 9076798002144061472918))))) (node (node (node (node (lf 1161938600137375748) (lf 66526426882073) (lf 138555109113976) (lf 1161938600137375748)) (node (lf 85772108734596) (lf 2072813) (lf 1004418176765280294) (lf 85772108734596)) (node (lf 161635054706694) (lf 2056439) (lf 161635054706694) (lf 161635054706694)) (node (lf 516155) (lf 3539291) (lf 516155) (lf 516155))) (node (node (lf 738671712145571973) (lf 1827035) (lf 1004413776705437704) (lf 738671712145571973)) (node (lf 10330573028832560988180) (lf 2007157) (lf 1004413779926663224) (lf 10330573028832560988180)) (node (lf 163834346430474) (lf 3293449) (lf 163834346430474) (lf 163834346430474)) (node (lf 15503909063) (lf 3482023) (lf 15503909063) (lf 15503909063))) (node (node (lf 2885902347) (lf 893029) (lf 1044957718492545036) (lf 2885902347)) (node (lf 33537050976269) (lf 16577781975) (lf 1004418179181199434) (lf 33537050976269)) (node (lf 129754989887628) (lf 3195173) (lf 129754989887628) (lf 129754989887628)) (node (lf 1941707) (lf 3539327) (lf 1941707) (lf 1941707))) (node (node (lf 5570207763) (lf 1908967) (lf 1004400584444756004) (lf 5570207763)) (node (lf 1826977) (lf 16980599003) (lf 1062972122370768988) (lf 1826977)) (node (lf 1515577) (lf 3195205) (lf 1515577) (lf 1515577)) (node (lf 133605092909203) (lf 138548935098396) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 1409359877) (lf 51133398278219) (lf 122608834625599) (lf 1409359877)) (node (lf 5838659603) (lf 1990771) (lf 1099000915765919782) (lf 5838659603)) (node (lf 12416508069) (lf 2023647) (lf 12416508069) (lf 12416508069)) (node (lf 17181409464) (lf 3440993) (lf 17181409464) (lf 17181409464))) (node (node (lf 4764803079) (lf 2883672) (lf 1044957718224109576) (lf 4764803079)) (node (lf 119309428007061) (lf 1135043461982863588) (lf 1044957721445335096) (lf 119309428007061)) (node (lf 12550758539) (lf 3277077) (lf 12550758539) (lf 12550758539)) (node (lf 1908935) (lf 3375481) (lf 1908935) (lf 1908935))) (node (node (lf 13624500363) (lf 15906709733) (lf 1004396185324437524) (lf 13624500363)) (node (lf 10478020865789331144716) (lf 66528306077753) (lf 1062972121162809418) (lf 10478020865789331144716)) (node (lf 15973302438) (lf 3162407) (lf 15973302438) (lf 15973302438)) (node (lf 1810573) (lf 1245208) (lf 1810573) (lf 1810573))) (node (node (lf 5570453523) (lf 7315742795) (lf 1004413778584485924) (lf 5570453523)) (node (lf 1237135) (lf 68727329366109) (lf 1099008066416705644) (lf 1237135)) (node (lf 2039993) (lf 3162439) (lf 2039993) (lf 2039993)) (node (lf 48934106587207) (lf 1523770) (lf 48934106587207) (lf 48934106587207)))) (node (node (node (lf 2483134469) (lf 67626072694811) (lf 1004379691844468744) (lf 2483134469)) (node (lf 14429642887) (lf 8255332435) (lf 1099000916034355242) (lf 14429642887)) (node (lf 15637880999) (lf 2105593) (lf 15637880999) (lf 15637880999)) (node (lf 2654212) (lf 3539297) (lf 2654212) (lf 2654212))) (node (node (lf 1122313) (lf 942187) (lf 1004392886252634124) (lf 1122313)) (node (lf 7969822186296669536392) (lf 138555110105316) (lf 1044957721713770556) (lf 7969822186296669536392)) (node (lf 15906201765) (lf 3424537) (lf 15906201765) (lf 15906201765)) (node (lf 1777801) (lf 3187075) (lf 1777801) (lf 1777801))) (node (node (lf 1155205) (lf 7986815079) (lf 1004413777510744084) (lf 1155205)) (node (lf 8117288054694580748428) (lf 13872496543862660726840) (lf 1044957723190165586) (lf 8117288054694580748428)) (node (lf 1378164162030886930) (lf 3162419) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 2736202) (lf 119856968712216) (lf 2736202) (lf 2736202))) (node (node (lf 14161436819) (lf 13355992207901063725098) (lf 1044957720103157796) (lf 14161436819)) (node (lf 1319069) (lf 139104664395965) (lf 6789140486433576091660) (lf 1319069)) (node (lf 1126003273486385306) (lf 3490127) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12618104419557713690646) (lf 2031736) (lf 12618104419557713690646) (lf 12618104419557713690646)))) (node (node (node (lf 303109) (lf 6241869853) (lf 1004400582565707784) (lf 303109)) (node (lf 31337759285257) (lf 16443662515) (lf 1004421476105519154) (lf 31337759285257)) (node (lf 127554490237064) (lf 3285391) (lf 127554490237064) (lf 127554490237064)) (node (lf 1630279) (lf 3211625) (lf 1630279) (lf 1630279))) (node (node (lf 1253513) (lf 133056612319460) (lf 1004411577950584844) (lf 1253513)) (node (lf 6107144219) (lf 16712130803) (lf 1004423676470984774) (lf 6107144219)) (node (lf 15906152589) (lf 3440927) (lf 15906152589) (lf 15906152589)) (node (lf 6107521035) (lf 3359103) (lf 6107521035) (lf 6107521035))) (node (node (lf 106505) (lf 15503777959) (lf 1044957719029415956) (lf 106505)) (node (lf 157234323734550) (lf 9445854497302812360888) (lf 1044957723592818776) (lf 157234323734550)) (node (lf 93696104730989123407855638) (lf 3522875) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 63228026183699) (lf 117658213859356) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 1243008891726479364) (lf 1941613) (lf 1004400584578973734) (lf 1243008891726479364)) (node (lf 160535408844804) (lf 2105595) (lf 160535408844804) (lf 160535408844804)) (node (lf 139100906021021) (lf 3359063) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076798001593970114710) (lf 119861129461846) (lf 9076798001593970114710) (lf 9076798001593970114710))))) (node (node (node (node (lf 1204357) (lf 8120901657) (lf 122605479125012) (lf 1204357)) (node (lf 3691192343) (lf 1958123) (lf 1004421475300212774) (lf 3691192343)) (node (lf 1324114369164140550) (lf 2056431) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 516151) (lf 3318163) (lf 516151) (lf 516151))) (node (node (lf 1105927) (lf 1827031) (lf 1004418174752014344) (lf 1105927)) (node (lf 10330573028832560988168) (lf 13724936103172250681444) (lf 1004418177973239864) (lf 10330573028832560988168)) (node (lf 1532075) (lf 3326217) (lf 1532075) (lf 1532075)) (node (lf 14430036103) (lf 3277173) (lf 14430036103) (lf 14430036103))) (node (node (lf 5033385995) (lf 958565) (lf 1062972117002059788) (lf 5033385995)) (node (lf 51129237020685) (lf 2039929) (lf 1004421477716131914) (lf 51129237020685)) (node (lf 11476983951) (lf 3260709) (lf 11476983951) (lf 11476983951)) (node (lf 1663117) (lf 85772107743256) (lf 1663117) (lf 1663117))) (node (node (lf 5570224147) (lf 1908965) (lf 1004403882979688484) (lf 5570224147)) (node (lf 1269911) (lf 16846315707) (lf 1099000919389798492) (lf 1269911)) (node (lf 66524279136281) (lf 3260741) (lf 66524279136281) (lf 66524279136281)) (node (lf 133055538446547) (lf 102266795671606) (lf 133055538446547) (lf 133055538446547)))) (node (node (node (lf 2483101701) (lf 67626206978123) (lf 122609103093823) (lf 2483101701)) (node (lf 5838921751) (lf 7852679251) (lf 1004403883382341674) (lf 5838921751)) (node (lf 11208532105) (lf 1958111) (lf 11208532105) (lf 11208532105)) (node (lf 17181409440) (lf 3473761) (lf 17181409440) (lf 17181409440))) (node (node (lf 4764917767) (lf 843877) (lf 1062972116733624328) (lf 4764917767)) (node (lf 119309428007049) (lf 138555110105330) (lf 1062972119954849848) (lf 119309428007049)) (node (lf 15772115115) (lf 3293461) (lf 15772115115) (lf 15772115115)) (node (lf 1630345) (lf 3424633) (lf 1630345) (lf 1630345))) (node (node (lf 7453250302387237781643) (lf 16443613413) (lf 1004400583371014164) (lf 7453250302387237781643)) (node (lf 10478164980977407000588) (lf 66528305946681) (lf 1099000918181838922) (lf 10478164980977407000588)) (node (lf 15973302414) (lf 3260711) (lf 15973302414) (lf 15973302414)) (node (lf 1941645) (lf 117657945423896) (lf 1941645) (lf 1941645))) (node (node (lf 10403094675) (lf 7315742763) (lf 1004418176631062564) (lf 10403094675)) (node (lf 1826967) (lf 68727329366077) (lf 6789140484234552836104) (lf 1826967)) (node (lf 16711622809) (lf 3162443) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 117660227125306) (lf 48934106587159) (lf 48934106587159)))) (node (node (node (lf 106501) (lf 12765696388745191374874) (lf 1004384089891045384) (lf 106501)) (node (lf 1253401) (lf 8255332403) (lf 1004411580500721714) (lf 1253401)) (node (lf 12416491657) (lf 3162371) (lf 12416491657) (lf 12416491657)) (node (lf 21744091140) (lf 3162467) (lf 21744091140) (lf 21744091140))) (node (node (lf 1677795333) (lf 1594336947366314084) (lf 1004393985764278284) (lf 1677795333)) (node (lf 7969822190145161576584) (lf 8121147479) (lf 1004413780866187334) (lf 7969822190145161576584)) (node (lf 15906349227) (lf 3522841) (lf 15906349227) (lf 15906349227)) (node (lf 1908873) (lf 3219847) (lf 1908873) (lf 1908873))) (node (node (lf 1286285) (lf 7047274567) (lf 1004418175557320724) (lf 1286285)) (node (lf 8117414157133615939724) (lf 136905641238713) (lf 1062972121699680338) (lf 8117414157133615939724)) (node (lf 133603213598867) (lf 3277107) (lf 133603213598867) (lf 133603213598867)) (node (lf 2736198) (lf 136349643374616) (lf 2736198) (lf 2736198))) (node (node (lf 1220629) (lf 16846266603) (lf 1062972118612672548) (lf 1220629)) (node (lf 1319065) (lf 9445872513900345000124) (lf 7969732107153134878732) (lf 1319065)) (node (lf 1548349) (lf 3539279) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 2064508) (lf 9076798002144061571270) (lf 9076798002144061571270)))) (node (node (node (lf 10000343173) (lf 68725718605853) (lf 1004403881100640264) (lf 10000343173)) (node (lf 48929945329673) (lf 16577880275) (lf 1004423675128807474) (lf 48929945329673)) (node (lf 127555698213000) (lf 3318163) (lf 127555698213000) (lf 127555698213000)) (node (lf 6912925767) (lf 3309929) (lf 6912925767) (lf 6912925767))) (node (node (lf 1138699) (lf 7852597349) (lf 1004418175020449804) (lf 1138699)) (node (lf 12550627475) (lf 16712130791) (lf 1044957722384859206) (lf 12550627475)) (node (lf 15906349197) (lf 3490079) (lf 15906349197) (lf 15906349197)) (node (lf 1486246157188947978) (lf 3383707) (lf 1486246157188947978) (lf 1486246157188947978))) (node (node (lf 18253709320) (lf 1908841) (lf 1062972117538930708) (lf 18253709320)) (node (lf 1319067) (lf 9445854497302006923448) (lf 1062972122102333528) (lf 1319067)) (node (lf 93696104730989123407757334) (lf 3350935) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522279352254513235) (lf 117658213859356) (lf 1522279352254513235) (lf 1522279352254513235))) (node (node (lf 702645114753925252) (lf 16980484331) (lf 1004403883113906214) (lf 702645114753925252)) (node (lf 160535408844804) (lf 2105591) (lf 160535408844804) (lf 160535408844804)) (node (lf 1548445) (lf 3424599) (lf 1548445) (lf 1548445)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753))))))
set_option maxRecDepth 524288 in
private def p11009 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13a417784b501a6001a13cc1cb09c5088e112820d043e0bb426584e9039209e40e08445007e014a10bc1df09d6091c0cc836707420d8c05c836b0a7a104c113822509aa01d4250854105220cc4123836100c60aac05e816f02a6087c10b8087067a0e120efc4eb048e06641b383a106d60cc4113822503be135403a84a10522088c271843d08ba0d8411082aa85d30dfc19d422389d60d9c1d0836b0662091c19982e9044e089403a84a1087a088c22e80c106c10cce2758227044a01d425082910a7a025c15382c707fa082c2a14321858e081429c42298a0a08a20efc4eb048e06641b18379051e078c032806b0a7a077c044809708260c0c186854304060e1c16e8165014a0c841994543844a0c0c18684dd05b608042004541887a117229fc065076d0f9611283e5043a100a29ec3cd06060ee213dc0f1009a0c3c0a7404d844a013413d81c085eb0bd4111453b85d2088a29cc38709b910ce113822500e90a5e18180e50321000e22282410006110414b82d1087610cc0cc8363065614e41b5834b01fa10d229cc10d022e10dc20a852d84b200ac0824433803a004421a811708290a5e22282410a5a0a5a170c07303d5000e222824105c210cc00d819906ca0c6c14b82c7003606641b58327070e025c1db803d000600e420a42e1888a0904113853903320dac1b2832706360b8414b82c7041510f61138225087914e618180e5003a004421a8415022e064214dc29b03cd10f603981e8856b0ad421e42e1844e025c05584150a4600e421e802b056b00cc21b42978482089c18e843d00660ad421b416f852e0b840aa40f781ee05bc0c84513847e144a29bc1e10006068a1b8c273008206fc1b88535869603f2299c097041514c6124829101fe054c05c83428a5f01b429740fb849603ea297c29903c514b61cf8369032514ae04e83b6874f06641d381e08a53010c10681be863f0c7c0cc4527812e0eda292c01106d60d94193831b0072059c2804345803a0d1407f4523805a00e21a2c34506360c721c8c39101fd1486016809d00710e461a4836907210e0e1c1839a8a3f003c1bd435b81b60d6a28cc23f0a31147612183b187620dea28dc06300f5146614885128a2f006404e807a8a2b0a340f1451385960aa2288c04100a5143e121801d0a1b0dbc1bd450b85960fd2042c0c700f901ee03d808506f50e3e03d808501fd0c7612b8500859f0b3c1fa42f1807a02da15dc2050a1506160c282e1072d07f60f281fc855f0b84178412980160164094410b829e0544095810b047908de18e8236832b03dc0c540c38056004401c831f0329017e1c4838f06420abc061805e82bf05fc0c7408f8576023c0af450982da1422285c089056e07ca284c31503210f160b383c48a0f059c04382b902bd13fe15b82d2878b021c10383a887870a741584395840602241ca822c873b00ac0834377867a0dda0b1c16903220bfc1808162825304a40a7416382120544076816281bf05ec06f430786360d92074c39d0451037e0748127031e037c071830682e302ec0bc817087830b0c18843b184c60c6c1a243138602054206dc0db04590bf6110822a80b70c4c02d40e9824e0bf4180817501d20ec2183c3b1060e05d20b8c2e102e10efe13e81d2875308b41d480a6877b092c1ddc01d03350ee607b816b03210ed615d808f03e90ec6093814e874f0c741b343a581da02da1cec3a307150cfe0cb8369067d0e56190838881bb03741cd4393848e09721aec35d07290dd600884fe86c3006c1ce415f830e057a19ec36106790d761b0835c866f0d8419b40dd872603721afc39306e900161af800486970d7c1a5432986be0ca2193c35f064d0dce1d2837286ff0ec41bf43a387760ee21cbc3bf072d0c861df832086fb0efc1be43a187460e9a1a0c3b506810c5e1da831686f30ed41bc42fb878a0bea1cdc3c305f50e661e082fa872f0ef417d4275874209d211bc399046d0d061cb8236867f0e6c11b40dd867e037219ec34101b90cee19e80dc86430cec06e40058642001218bc317000905c60c2817080eb0a8c03a41fd844e07f20fdc22703f507e611381f883ef089c0fb4505814a0ea61c6833587620cd21c1c39307050d661d8835884bb0aa40cc8369075106a603183b680b703dc0c74033806609740d4405980b6016400543af87620eba1dbc01b00f60edc0cc40b181ca03bc0584387844e082a0f3c225044e079a192c3870649140e07a818a8a0309041314289829a0a1e1448287047913fe120819880ff008c03f4369870e0da2197c387065d0ab612782f3055908e617a8238876f0dac198c35f06610d5618982f881c3089c0d440b9876a0d5205ac0b501c202e203ac07503d505760c3815c863f0c7c1b243918022065a067c22b019e0e2c19cc3bb0671024604880b681b70e4c1c840d981b2037c06d439d80c601f21bdc24301fd0c8e12d803103450c7e1db83228337066c1b4831f069203fa1b7c349063e0da40cb436d86de0ed41b143578036066a196c06500f902161a383a30659020607180e102a20c2c0b14007810a001c0404353876a0dba18cc31906d909be1da8352824b09bc092431d863a0dea18dc31b07390d3618e835686570ed41a642b584b2098a157c3a5065502560498095001508e615a8239055d0566038829d02b113f607180e901ad) (ReplayFast.packedGroup 6 0x95c12c8303061a097c06940d5844e128c019847e81a70b6c28581128183089c15a4067844e019a056c2d9008d02961008207079d000e00281cf0005012e112804b0381023602884490a1e00fa034c1ed07fd01460288005007e0c0c072828b088e04e40c74051800a04f4001400584f6001200ac3070a01001601f8005048600541b78070800b005c028843d007e023403482a5000a135c23b828f014a137c165823f04b90296052805d085d0296181830d022e02ac13c400583960012034c00500a202340e5830301ca13b4034818e811b0a2c01f408b818214ea03fc4c10066122a034c0d3044a0bd2033c25904ae014e231803308d50146002803f0396056a002c051007e089c07280eb00a6001422d8455080e03542308043047e005c0cc836306d60d941958353064e0c6c03381ff00d601fc0df827100d2114c01981b10896105c01583170a0200e4083808b05920b3410b80a480d3118422d823f002e06641b18353008607fc03f81bf046a01ac18c808d00d2068c01681b5082d01a611f801703320d8c0d08069062d023622d805101ca03ac06a80fc80d3023411f801703320d9c1d08407044e089422b8075089e01a405682b7055102b617481f280ff01ac11f801703320d8c1138225041a115c03a844f052206ec1a0406b844e096412b844b0066114a033c46108b600fc181830d044a116416d82cb080208741f14047815a0e1a002c1bd00a600fc023843d0482005c0028067098a133c147819906c60d04113825904ae120c01984b680cf005c01f8241087a089c021807f08221364035837506c60dac1b2831906560d4c193831b037e083c03384b9006614b4242406784ae00b403381a280ff005c294836d033101ae21e806a800b011c21e800500ba01ae0da842680cf098c01c82c907060aea002c235008e005c01f824103320d8c1bc807f081e087c212800503c6019c03581d386ee0752002c2e3002e09040cc836306f20c641b581db000a01040e941db83be06ac25b4005844e076c0ee8005096e00ac019848283a701440e9421f836a011a0e9c1d304fa088a10bc33705f5077e11a82310a6d07760ed81a1062d01fe0298017007e09040cc826d04e601fc2768495026a11e41b5834b00e101fe00b803f00fe090428640db86d60d2c1bd407f837a011c11a8017007e09040cc836306f20974139826d03fe00fc166807f015a12bc2338135091d01fe01f82c9046a08340f1806100a201fc20480da80ff0394075807f01ae04ec0e940db84e2036c1cd4073806606e2023c30d00a60c0c16d81bd007e090400b819906d60d2c0398047059a0b2c25481dd00ba10a20eec11706f611c2089c227090e00cc25d4073807e01cc12c825702f901ce01f84e1002e09040cc8363099e0c64186830305b6011c16884b103ba01cc11d81df033a085c24681130371085e100832283bf0cac0be84c301c2009c08241dd89c2089c11284d9041a08041fe417d844e123401984c2808f011c267843d044a1364106840080e7089c11282e0808f005c1208309060608940cc8367074201cc200821b043a0a9c20283e3051a0a4414782f702fa011c24d40738482089c112807303d60a3415441bd80a6005c273803f00a2074c21e84d3051e06f411f84c903320d8c1b5834b068209cc248813500e211ca0dec22704b2095c0cfc489006612f2029c051007e067c0ef805303a6005c1208043044a06641b183f3049e00fc120829b09a606f40dd821700da077424f8341053a094c159827f0479085e1bc829b09a60c0c186831703c2032c14c84bd093e00b40188159078610ac24481b502c20b7a0dec1db062e032c25e81ed005a136c0da842a8197089c0198489035e00ac215405380a2074c0ef8043053606f41068241002e06641b5832900a60304065821f09660bcc1f241bd83be010c120801703320dac194805300a206f40e941df85361314120801703320d8c1bc81df099a093c10b852f09320a7414282b2842f085c266422383aa0d7c13a42178992086c0f3c28507ed077e02883be837b089411082850805067e14d805101ca03ac22d845501aa115c07ec20d01fa056e145845e81fb056c06584510276112412180fc82b708941f040fd802a04dc1b8844c80e3090c00a80fc808f01c40ad4045840e089c10183fe807f14f404b830301ca011401f801b08ba057c0034045848a092c2748475052e04f4222811700ba10b201fc1df0536135429e809703320dac1a5803f00c2019422e8083004603fc23a403f842e06641b181ab097e089c112803f07fa068418b81bd008a011c0cf41bd844a089c1fe853d08260e5201fc21703320d8c0d584bf03be0a6c26a81e703b200fa0cfc223099500fe11281a1033e0c5c1a0803f037a09ac0e084ca842f13740f4c53d0406079e11383f08013089c11281e903ce002411d80e083bf077c00e801108ea10b410b81170959085e10b84dd0a7a025c181830d02ca09e616e8386842f077c2758303061a07fc16d8217059e12b210bc011085a007408b847483bf13ac123819906ce0e8410b828f03be0aa2111c04d0925077e29e84eb042e0a3c123819906c60de40ef806503c2025c19041df8a7a025c0ef82c7070e081c26e41df88ba13ac10b828f03be091c0cc836707420dac194853d012e0a9c11184e304f2)) (q (ReplayFast.packedGroup 6 0x12ac06780d107bd00ce004825f001a004c028808d087a00bc0ac8161004e0c3418182df044e0b44019806908dd00ce16880298482011400e83b0804f09041dd84708027004c0138241001a00a40d4849c8053009c0068241086614fc2684013802600f401380090482006c0cc83650636089c1e982010639009e00680270026090400d819906d60d2c017828b09be043c23881cf00e21102013c0090482006c0cc83650636081c18e4013801a00240ce8026801b0034014805300660904017825f0026014400d806500ce06641b58331021e108403584148027003402980330482097c0308005036a10d4009801d07210186120801b00ca06641b58331069603fc030400d805200cc0068073036a004a039c24104be00440338005072210d2033c0110012090418f85208027090412f841508320014009819a801b00a40b2805300660024120802f008a097c028810f003601940cc836b06ca0cc4193831b0a42098c20a82c7047202140064061886a01ac23440298a1e00cc0048241005e097c014843500a2043c00d841503320dac1b2832706360182014c02f0052119c033810f083d01ae062807c80cf0114120825f000a004c0cc83650636098c1638077006a02c41c3402980120114120825f000a004c0cc83650636098c1b5832706c60de418c805300ca07fc1528067081200a420c802d0a46068c04c81f109fe0eb41d9833d072e085414a81e280cf04340174061808a098c1638523012e0e1a029c0330012090414d81ff054a00bc022825f087e0014009819906c60dac1b28319064e0d2c18d805304c601c4237810f084e00b429181a3057613fc1be83ac80a7097c0028013001209040cc836b06960c9c01780130a42109c07f810f08dd00ce019829b0516073c26b403380120a2c029806100a60a2c00d824103320d9418d836b06960cc41b18379008a098c16380330482006c0cc836b069603fc23b40338392019403e80ff08da07442398033041a145415640618482089c12f808d000611dc00e80ff068a0d2416383250416025c0558523085d014e1458009048200bc12f8051003606641b58327021a043c09e842f0a4212ba019c473019211a2017c25f005e014423182430066066a017c00904be00cc120819906ca0c6c029802f090e0edc04b8387058e0c72029c227044a0194031848500ea11f2019c01b003a0144231402f848200cc2418009044e08940178437039a12240c983670742014c24281ed041a0ff2029c227044a014a017c2410012097c0198483081601141138225000a004c0cb836306ce0c641bc83a1005e1214029c075053611f428c848c805f01940f683fd034607841098211005e0a4c06e4033838600ca01cc23703c100ce12f81c7086e0014244804d08f6090400d8199038e0dac21b8329018e1442014c22705b202bc105400d895610ac006852080130904004402784be06e2004c00904be01ac0dc806b031e0dd41b2831b008a089c01380670415009e12f803900a601440308526801300e4029825f00a200a40be8251001204e4035818f001a01141ba836306d60d941988327063600cc0398387012e0ac411d802680e70114033c2c70a0100ce030818f001a01dc01980ef044e039411281130166027c1e983d500f207640f78341017a06ec0e94029801204e404d825f0072014c028806100d6063c006803300ce0b1c16582c902260e1c04b837506c60dac1bc8331064e07840f18079017a00a2033c04504c601ac0c7839f06d20dd2029c22700a500e6035818f04be090c01c813900ce05f4145807300f600140e780c080f70a3c007806101fe0e3c1a38097013e0e8408982a9058e0e1a039c22700fd019e12f806700d6023403d80f9044e01cc12f811c80f703e4056812080cf01ac0c780610a2e0354069806700d6063c030800f00f5034e035818f00c2003c1218113013e0e3a01cc039053605f201cc227044a01d401c80d300d6063c28f83470742003c0308531068602e4148824300660aa4155851b0592141c0b783590731034e12f815a80c30194031806102720a8c01c4067812e019a035c1af00d50186113822500c201940f581388137089c112828f052204e403a803880d71204287810f08d500e611380e0805300e401482e903e9019e11382d90415011604d801b01fa019c12b825900d6044c022810d03561202019c227081a00cc205406b84ae0964035817d03fe034a035c25704b201ac14d813880d708bc12f806b00a20eec033406b845e08cc032801b076e06641b1837904060782022c25904ae035412f806b02260b44186830305be03bc072804505e20f5a0adc43d0119038624b803308f901ae12c825701aa08bc070843300d6063c04d813900ca14aa09cc227090a00cc25c409b84be04e2035c0e104ae056c035825901aa10cc12b81b10972006c032840d03fe0954117823303320edc1b1836b01360de419881e303c201f40fa80bd05d1038612c825701aa056c03581a10902038400c800d00ce043c21140e184b2095c06a815b00d6068424080fd00ce043c12c825701aa056c035818f013a03841e641a184b208bc1138033036211f420d80630a55038601e80b0804f03840138038831f089c21180330835056e12f807702730144033801d01fb08bc07f834906d208bc0cb40d3854a) (ReplayFast.packedGroup 6 0x741fa802f040e0f441108072803b0fd40178077045a00fc00e4017877a005c278401b839e00c40b6801a805f0f6402983c6803701fc0e5816900c20a0c021801b026a043408081ab051200bc02c404385020a0c0dc81a5034e02c4161804300ea04d4086810100b1020e1e683f707b60fb4019803e80b301640a54075828204740128149025101861428099041606e40ce827d01be0fd4069807500c20e041b981d680c301841da83c8810300cc1e6407f839601fc011800701ea01ba03fc16d02d2006e08e8103003501de1f38053079501d61fc83ef007e0f72039c0c500ba0ef427c406f810601bc06b404f809e0252034c3db0442079a001c2ff060a0c2c001405580aa0092033c0e30749014602883f48093021c1fd404783020512022c3cd00ce0fa200ac131002900a61de84fa802302fc0ba812f002205ca001c029000500fe0bc80688067081c1fa400f862a003a016c27705ce08f2014c02d058a08f2013c3eb02ce0f4200ec38d06b20fd41e8850707d5006e1fa8019879a014c1f4401780ba13da00ac18b031a038c189401182ae08f2007c2c104120b7a002c1af036a07ea000c0010159000e188800183d2003c07880ef01ca03ac00b81af036e12ec01f80450482000c26880050a7e00cc1b1836506560c6c00880010a1e11c408b80ab0a02059c039401180221382002c0d5004e00140e6844080230904019836b06ce0cc41d080148007003c0f48017036e00fc01a829b087a10cc2708459093a00cc008829106c6020405c83c50005005e0da800e802b006c06a8027044a0cb4045808480230a6c21984e100921272007c3bd001e059405480ef01ca106400880b7014211c2008c0c301521064007804504be005405782cd08f1003e05480170832003c0688019058e0b6400840198152005c00780d10186011c22482270a66007200bc00f002e06cc00c4017812e105400b836b069603ea00ec2410a7e11bc14d843308f20124232401980fe00fa007c00f01520ef4238400f81a2003c00c8431013e02a420c82c705ae00a401f401981521064077822701ca007420b80b30032029403b8291051e01d203bc0a908320924154853507550076152843d084e0a3c03b80a908320074046400f81a2003c04fc3f500ef089c028c20107e1003e163800f05ae0ef4054801188f2036c008400f858e03bc18180e5061a00fc16d8045001e014403b809f01660f32007c00f0a39034605483bd08cd030e0d9803e815302a414b40a181420f32054c10d01e20c3c0a8409781aa0734013408d872610c203ac227044a107403a842680a303540138051011a0014000843501a2001c04b80a90186106206dc28f052211bc2198464815f00fc00080af06e9035606a822507e608741ed40d5844a0fcc10d83f70306035406d821b07ed036e11283f281ab086407280eb01ae0c2418181cf05f1034e05283f4819f05240a140cb82da0302064c14b0602038c0c840c784d2047a062c3bd09e5030618a818c80e7096c03940bd81ea142205ac179055d029e103808702ce029a058c283050208f2049c0e300cb0c040a7405b82fe140a026c18100b5012612381a88087069404981f903ca08f200ac01506e900c60b58194805b089c1e040178496005a015c03d0169009e016803f04820ef423980510036065c1b1802b0856009c26480310886010c24880490099010e1de813308e500c6016803f04820ef423980510036065c1b180270992010c018810f091100c61de8473005a014400d8065062e032c01884bc809b0ef4239802d00a2006c032803f008a090413983170682032c05e84bd09ce00c4000402784de01340e381c50922110c01384e4805700ac016803f04820ef423980510036065c1b1832b008a02c408280008163139c05e836707420ef4239802d00a2019401f8241044e0edc1548513012e0b1c10584da805b0ef4239830f01e204440a8402b844e00ac016819e80cb019403180b0817b0a4414780b1893e10cc26940af84b200ac1b1852506560e72056c2a1053e0c42055c4a901e5026e15f82bd04790186044820500c1026602b80d88003000401f400d82ce0032017c093005d00460088392810b0a3c155408180360e4a03fc01101b60dd203dc2fd06ba05c203cc03d023501ce018810680e30604142835480d30884034406d82d2058c084808080d7021c114406981d20aba033c08707510036043800c80c30adc0fa40538a0e081c1ad404b8572059c16a404185d60e5a001c063000500e6143810a80170b0c005403384820d5a00bc017033100be16181fc804f0104092400b812a002c0d381fa802703d40af400d85720572004c31501ed000e148815280030034022825f0482004c0028051011a000c21e80010012110423884df09a2127400e8299067e09ac136804b098d0026000825f0026023421e8051000a09040048027087210fc21a829900da07b400e83a6804f000412f8013011a10f4004800300a2090402281c707761194237847708da07b414c806d04da00e2000c25f002602340068051000a00bc0ac8161004e00041208045086a10ec00e82d1002a0662000c009001a097c009800500a2000c046802f02b2058421e80270482011411381c70066119c25384af094a00740f6826d03320d8c18c8353034600040df820d0426))) (q (q (ReplayFast.packedGroup 4 0x8c00580068003008c0108005008e007c011812104ce046c01080050286051c01c80cf0022000c000818900b6007c0118121023600840028143024e048c00d8025020606cc0138091002d000e00f80230242009400280210286099c09581ad0366000c00bc051002d009600f80230049002e005805a804f0fd403b802f00f6009a012c2690241006e00d805d077a13ba00ec0890091006e1de84f48007000c0fb4011800a0512005c01b02fe0512002c00504d2006c14182810136002c18a82de800b004400281370016006c0bf8007007a019c03283b8800b002c008813b003600ac09f813702fe0a0414181c5039600740698003000a00cc01d80548017004409d81b500160092008c02900620042014c01b018100460168135003600a2002c00500220482016c01b039600b402d8081003900ce07380ed009d00b600d8025026a00a60c68093031500960da81b30241006e005803d001600d40b2816d02d2006a00ec0690051006e1e680330089004e03780d88017073c00d81b3001500460d681fa8017006c132828502da05ac08c8115001605ec0bf801c8017002c009830102a2072c27e400b828202c41268007004a0074016812d0022002c0698016803b09f4041401b82d6006c09d811d02da05a40bf817b030204fc081827d0396) (ReplayFast.packedGroup 3 0x40c1fa8003079a05ac005807880070ae40c3822b07160e8c1c683af06b20cd41c4820702ce0034053806b000e012c1488063006e09842968351069e0cbc1d0834d00fa0aac0aa80410169000602b80f5000605fc04c80010025002e00a80c90299001605e83db00120f34002800b07e2080c116838d06b205b403683e9001e00d404e808f0206031a007c009079a001400583f1040608b403683e9030e022402f400b879a032c036801d07e2080c116838d07160cd419c80a302ee017406680bb01be0fb2003c2b902ce0b4a002c26902da003a001c16b00b5000600180010046007c084811a80030004001c16b0042)) (q (ReplayFast.packedGroup 1 0x410c83db043a08841f983f705ca01c2001c06d07d2000c00380190009001e06f822b0712013400483f505720fdc0c283ec800b00141fa4003800a) (ReplayFast.packedGroup 0 0x30432))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11009 : (runProg 5 (evenMask 217) (s11009,get4 s11009 0) p11009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  intro h24 h26 h34 h42 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u39 := (R (R (R (R (R Z5559 u26 26) u42 42) u90 90) u103 103) u106 106)
  have u48 := (R (R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106) u112 112)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u23 := (R u56 (R u24 (R u8 Z1192 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1198 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1202 8) 24) 56)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u86 := (R (R (R (R (R Z5333 u22 22) u26 26) u42 42) u90 90) u106 106)
  have u87 := (R (R (R (R (R Z5424 u23 23) u26 26) u42 42) u90 90) u106 106)
  have u96 := (R (R (R (R (R Z5535 u26 26) u32 32) u42 42) u90 90) u106 106)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s11009 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u48 Z2248 48),(R (R Z5845 u42 42) u106 106),(R u1 Z8 1)⟩,⟨(R (R Z508 u90 90) u106 106),(R u102 (R u86 Z2789 86) 102),Z6260,(R (R Z508 u90 90) u106 106)⟩,⟨(R u86 (R u84 Z902 84) 86),(R u127 Z3250 127),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z3721,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩⟩,⟨⟨(R u65 Z66 65),(R u48 Z2364 48),Z5988,(R u65 Z66 65)⟩,⟨Z585,(R u113 Z2955 113),Z6440,Z585⟩,⟨(R (R u84 Z1022 84) u88 88),Z3327,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u39 Z1783 39),Z3808,(R u39 Z1783 39),(R u39 Z1783 39)⟩⟩,⟨⟨(R u1 Z200 1),(R u49 (R u34 Z2544 34) 49),Z6084,(R u1 Z200 1)⟩,⟨Z671,(R u127 Z3050 127),Z6596,Z671⟩,⟨(R (R u86 Z1123 86) u88 88),Z3467,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R (R Z1923 u97 97) u103 103),Z3883,(R (R Z1923 u97 97) u103 103),(R (R Z1923 u97 97) u103 103)⟩⟩,⟨⟨Z406,(R u56 Z2658 56),Z6168,Z406⟩,⟨(R u79 Z743 79),(R u63 Z3128 63),Z6688,(R u79 Z743 79)⟩,⟨Z1369,Z3620,Z1369,Z1369⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z5173 u42 42) u106 106),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z2276 100),Z5886,(R u65 Z25 65)⟩,⟨(R u15 Z519 15),(R u127 (R u87 Z2850 87) 127),Z6280,(R u15 Z519 15)⟩,⟨(R u87 (R u84 Z948 84) 87),(R u127 Z3255 127),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u96 Z1648 96),Z3758,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z6012,(R u1 Z90 1)⟩,⟨Z605,(R (R Z2989 u26 26) u42 42),Z6476,Z605⟩,⟨(R u87 (R u86 Z1052 86) 87),Z3380,(R u87 (R u86 Z1052 86) 87),(R u87 (R u86 Z1052 86) 87)⟩,⟨(R (R Z1817 u97 97) u103 103),Z3848,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R u49 Z2550 49),Z6104,(R u1 Z213 1)⟩,⟨Z690,Z3073,Z6616,Z690⟩,⟨(R u87 Z1168 87),Z3495,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u102 Z1960 102),(R (R Z4966 u26 26) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩⟩,⟨⟨(R u1 Z423 1),(R u100 (R u84 Z2693 84) 100),Z6192,(R u1 Z423 1)⟩,⟨(R u79 Z748 79),Z3177,Z6704,(R u79 Z748 79)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z3639,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z2312,Z5930,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z545 79),(R u49 Z2921 49),Z6336,(R u79 Z545 79)⟩,⟨(R u84 Z1000 84),(R u127 (R Z3263 u95 95) 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z3762,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u49 Z2514 49),Z6028,(R u1 Z104 1)⟩,⟨Z612,(R (R Z3015 u90 90) u106 106),Z6492,Z612⟩,⟨(R u86 Z1107 86),Z3420,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u100 Z1853 100),Z3861,(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨Z247,(R u113 Z2576 113),Z6128,Z247⟩,⟨Z715,Z3091,Z6656,Z715⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z3505,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u102 Z1970 102),(R (R Z4978 u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩⟩,⟨⟨(R u65 Z440 65),(R u49 Z2717 49),Z6216,(R u65 Z440 65)⟩,⟨(R u79 Z755 79),(R Z3201 u64 64),Z6759,(R u79 Z755 79)⟩,⟨Z1471,Z3670,Z1471,Z1471⟩,⟨Z2203,(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),Z2203,Z2203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2348,Z5964,(R u1 Z43 1)⟩,⟨Z567,(R u49 Z2932 49),Z6420,Z567⟩,⟨(R u84 Z1011 84),Z3318,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z3771,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u113 Z2527 113),Z6052,(R (R Z165 u20 20) u36 36)⟩,⟨Z617,(R u63 Z3025 63),Z6580,Z617⟩,⟨(R u86 Z1119 86),Z3452,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z3874,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u49 Z2598 49),Z6152,(R u87 (R u79 Z340 79) 87)⟩,⟨Z722,Z3113,Z6672,Z722⟩,⟨(R (R Z1285 u81 81) u90 90),Z3575,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2095,(R (R Z5102 u26 26) u90 90),Z2095,Z2095⟩⟩,⟨⟨(R Z481 u42 42),(R u113 Z2732 113),Z6232,(R Z481 u42 42)⟩,⟨Z864,Z3227,Z6913,Z864⟩,⟨Z1510,Z3697,Z1510,Z1510⟩,⟨Z2238,(R (R Z5576 u26 26) u90 90),Z2238,Z2238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u48 Z2249 48),(R (R Z5846 u42 42) u106 106),(R u1 Z9 1)⟩,⟨(R (R Z509 u90 90) u106 106),(R u102 (R u86 Z2798 86) 102),Z6264,(R (R Z509 u90 90) u106 106)⟩,⟨Z917,(R u127 Z3251 127),Z917,Z917⟩,⟨(R u86 Z1546 86),Z3722,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2397 u106 106) u112 112),Z5996,(R u65 Z69 65)⟩,⟨(R Z587 u16 16),(R u113 Z2958 113),Z6460,(R Z587 u16 16)⟩,⟨Z1023,Z3352,Z1023,Z1023⟩,⟨(R (R Z1789 u33 33) u36 36),Z3823,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),(R u49 Z2545 49),Z6088,(R u1 Z201 1)⟩,⟨Z676,(R u127 Z3056 127),Z6600,Z676⟩,⟨(R (R u86 Z1125 86) u88 88),Z3488,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z3885,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2671 u20 20) u36 36),Z6172,(R u1 Z414 1)⟩,⟨(R u79 Z744 79),(R u63 Z3138 63),Z6692,(R u79 Z744 79)⟩,⟨(R Z1392 u95 95),Z3632,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z5176 u42 42) u106 106),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z2291 u106 106) u112 112),Z5890,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z524 15),(R u56 (R u24 Z2872 24) 56),Z6288,(R u15 Z524 15)⟩,⟨(R u87 (R u84 Z950 84) 87),(R u127 Z3257 127),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z3759,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48) u64 64),Z6016,(R u1 Z91 1)⟩,⟨Z606,(R (R Z2990 u26 26) u42 42),Z6480,Z606⟩,⟨(R u87 (R u86 Z1053 86) 87),Z3395,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z3849,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩⟩,⟨⟨(R u65 Z227 65),(R u49 (R u34 Z2551 34) 49),Z6108,(R u65 Z227 65)⟩,⟨Z691,Z3085,Z6620,Z691⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z3496,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z4967 u26 26) u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩⟩,⟨⟨(R u1 Z424 1),Z2700,Z6200,(R u1 Z424 1)⟩,⟨(R u79 Z750 79),Z3182,Z6708,(R u79 Z750 79)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z3641,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R Z2135 u97 97),(R (R Z5520 u26 26) u90 90),(R Z2135 u97 97),(R Z2135 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2313,Z5942,(R u1 Z40 1)⟩,⟨(R u79 Z551 79),(R u49 Z2926 49),Z6340,(R u79 Z551 79)⟩,⟨(R u84 Z1004 84),(R u127 (R u96 Z3294 96) 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z3763,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩⟩,⟨⟨(R u65 Z130 65),(R u49 Z2515 49),Z6032,(R u65 Z130 65)⟩,⟨Z613,(R (R Z3016 u90 90) u106 106),Z6512,Z613⟩,⟨(R u86 Z1108 86),Z3432,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z3864,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z2594,Z6136,(R (R Z272 u22 22) u38 38)⟩,⟨Z716,(R Z3094 u64 64),Z6660,Z716⟩,⟨(R (R Z1259 u17 17) u26 26),Z3517,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z5036 u42 42) u106 106),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩⟩,⟨⟨(R u65 Z441 65),(R u49 Z2719 49),Z6220,(R u65 Z441 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z3221,Z6760,(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1496 u95 95),Z3684,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2212 u47 47),(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u48 Z2351 48),Z5968,(R u34 (R u1 Z44 1) 34)⟩,⟨Z568,(R u113 Z2946 113),Z6428,Z568⟩,⟨(R (R u84 Z1017 84) u88 88),Z3320,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z3773,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u113 Z2531 113),Z6056,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u15 Z621 15),(R u63 Z3037 63),Z6584,(R u15 Z621 15)⟩,⟨(R u86 Z1120 86),Z3460,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u39 Z1885 39),Z3875,(R u39 Z1885 39),(R u39 Z1885 39)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u49 Z2610 49),Z6156,(R u87 (R u79 Z343 79) 87)⟩,⟨Z723,Z3118,Z6676,Z723⟩,⟨(R (R Z1286 u81 81) u90 90),Z3578,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2096,(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),Z2096,Z2096⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R u113 Z2745 113),Z6236,(R (R Z483 u26 26) u42 42)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R u63 (R (R Z3247 u47 47) u55 55) 63) u64 64),Z7283,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z3703,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2240,(R (R Z5632 u42 42) u106 106),Z2240,Z2240⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2252,(R (R Z5852 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z511 u90 90) u106 106),(R u102 (R u86 Z2799 86) 102),Z6272,(R (R Z511 u90 90) u106 106)⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),(R u127 Z3253 127),(R (R (R Z940 u17 17) u20 20) u23 23),(R (R (R Z940 u17 17) u20 20) u23 23)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3741,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R Z87 u98 98),(R u127 (R u79 Z2443 79) 127),Z6000,(R Z87 u98 98)⟩,⟨(R Z588 u16 16),Z2965,Z6464,(R Z588 u16 16)⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z3357,(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨(R u100 Z1799 100),Z3830,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z211 1),(R u49 (R u34 Z2547 34) 49),Z6092,(R u1 Z211 1)⟩,⟨Z688,(R u127 Z3061 127),Z6608,Z688⟩,⟨(R (R u86 Z1128 86) u88 88),Z3489,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z3886,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩⟩,⟨⟨(R u1 Z415 1),(R u100 (R u84 Z2683 84) 100),Z6184,(R u1 Z415 1)⟩,⟨(R u79 Z746 79),(R u127 Z3153 127),Z6696,(R u79 Z746 79)⟩,⟨Z1394,Z3633,Z1394,Z1394⟩,⟨Z2125,(R (R Z5177 u42 42) u106 106),Z2125,Z2125⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2300,Z5918,(R u1 Z37 1)⟩,⟨(R u15 Z525 15),Z2912,Z6292,(R u15 Z525 15)⟩,⟨(R u84 Z998 84),(R u127 Z3258 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z3760,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩⟩,⟨⟨(R u1 Z92 1),(R (R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48) u64 64),Z6020,(R u1 Z92 1)⟩,⟨Z607,(R Z3013 u90 90),Z6484,Z607⟩,⟨(R u86 Z1057 86),Z3417,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z3858,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2568 113),Z6112,(R u65 Z239 65)⟩,⟨(R Z692 u16 16),Z3086,Z6624,(R Z692 u16 16)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z3498,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩⟩,⟨⟨(R u1 Z426 1),(R u49 Z2706 49),Z6204,(R u1 Z426 1)⟩,⟨(R u79 Z751 79),Z3194,Z6712,(R u79 Z751 79)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z3642,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2191,(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),Z2191,Z2191⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2314,Z5956,(R u1 Z41 1)⟩,⟨(R u79 Z556 79),(R u49 Z2929 49),Z6348,(R u79 Z556 79)⟩,⟨(R u84 Z1005 84),(R u127 (R u96 Z3297 96) 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z3764,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩⟩,⟨⟨Z141,(R u49 Z2518 49),Z6036,Z141⟩,⟨Z615,(R (R Z3017 u90 90) u106 106),Z6524,Z615⟩,⟨(R u86 Z1109 86),Z3434,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z3866,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R u49 Z2596 49),Z6140,(R u102 (R u86 Z292 86) 102)⟩,⟨Z719,(R Z3096 u64 64),Z6664,Z719⟩,⟨(R (R Z1260 u17 17) u26 26),Z3553,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47) u55 55),(R (R Z5037 u42 42) u106 106),(R (R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47) u55 55),(R (R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47) u55 55)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2724 u55 55),Z6224,(R u65 Z452 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z3222,Z6905,(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1497 u95 95),Z3686,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2214 u47 47),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u48 Z2352 48),Z5980,(R u34 (R u1 Z45 1) 34)⟩,⟨Z579,(R u113 Z2947 113),Z6432,Z579⟩,⟨(R (R u84 Z1019 84) u88 88),Z3324,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1765,Z3794,Z1765,Z1765⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6068,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u15 Z622 15),(R u127 Z3045 127),Z6588,(R u15 Z622 15)⟩,⟨(R u86 Z1121 86),Z3463,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u39 Z1886 39),Z3880,(R u39 Z1886 39),(R u39 Z1886 39)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R u113 Z2636 113),Z6160,(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47),Z3119,Z6680,(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47)⟩,⟨Z1364,Z3596,Z1364,Z1364⟩,⟨Z2102,(R (R Z5109 u26 26) u90 90),Z2102,Z2102⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z2753,Z6244,(R (R Z484 u26 26) u42 42)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R u127 Z3248 127),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1536,Z3716,Z1536,Z1536⟩,⟨Z2241,(R (R Z5838 u42 42) u106 106),Z2241,Z2241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u48 Z2261 48),Z5882,(R u65 Z21 65)⟩,⟨(R u15 Z518 15),(R u127 (R u87 Z2847 87) 127),Z6276,(R u15 Z518 15)⟩,⟨(R (R Z941 u17 17) u20 20),(R u127 Z3254 127),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3756,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨Z88,(R u127 (R u79 Z2446 79) 127),Z6008,Z88⟩,⟨(R Z590 u16 16),(R Z2986 u42 42),Z6472,(R Z590 u16 16)⟩,⟨(R u87 (R u86 Z1051 86) 87),Z3359,(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,⟨(R u100 Z1800 100),Z3847,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u1 Z212 1),(R u49 (R u34 Z2549 34) 49),Z6096,(R u1 Z212 1)⟩,⟨Z689,Z3071,Z6612,Z689⟩,⟨(R u87 Z1167 87),Z3493,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z4907 u26 26) u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩⟩,⟨⟨(R u1 Z421 1),(R u100 (R u84 Z2689 84) 100),Z6188,(R u1 Z421 1)⟩,⟨(R u79 Z747 79),(R u127 Z3163 127),Z6700,(R u79 Z747 79)⟩,⟨Z1404,Z3637,Z1404,Z1404⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z5509 u26 26) u90 90),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2303,Z5922,(R u1 Z38 1)⟩,⟨(R u15 Z531 15),(R u49 Z2920 49),Z6304,(R u15 Z531 15)⟩,⟨(R u84 Z999 84),(R u127 Z3260 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z3761,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u49 Z2509 49),Z6024,(R u1 Z103 1)⟩,⟨Z611,(R (R Z3014 u90 90) u106 106),Z6488,Z611⟩,⟨(R u86 Z1058 86),Z3418,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z3860,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩⟩,⟨⟨Z244,(R u113 Z2572 113),Z6120,Z244⟩,⟨(R Z693 u16 16),Z3087,Z6628,(R Z693 u16 16)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z3503,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z4973 u26 26) u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩⟩,⟨⟨(R u65 Z437 65),(R u49 Z2707 49),Z6212,(R u65 Z437 65)⟩,⟨(R u79 Z753 79),Z3195,Z6752,(R u79 Z753 79)⟩,⟨(R u96 Z1439 96),Z3661,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2193,(R (R Z5526 u26 26) u90 90),Z2193,Z2193⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z2318 u47 47),Z5960,(R u34 (R u1 Z42 1) 34)⟩,⟨Z565,(R u49 Z2930 49),Z6416,Z565⟩,⟨(R u84 Z1010 84),Z3317,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z3765,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩⟩,⟨⟨(R u8 Z152 8),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6040,(R u8 Z152 8)⟩,⟨Z616,(R u63 Z3024 63),Z6572,Z616⟩,⟨(R u86 Z1111 86),Z3439,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z3868,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R u49 Z2597 49),Z6148,(R u102 (R u86 Z293 86) 102)⟩,⟨Z721,Z3112,Z6668,Z721⟩,⟨Z1280,Z3559,Z1280,Z1280⟩,⟨(R (R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47) u55 55),(R (R Z5040 u42 42) u106 106),(R (R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47) u55 55),(R (R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47) u55 55)⟩⟩,⟨⟨Z459,(R u113 Z2731 113),Z6228,Z459⟩,⟨(R u96 (R u79 Z790 79) 96),Z3226,Z6912,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1500,Z3688,Z1500,Z1500⟩,⟨Z2236,(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2358,Z5984,(R u65 Z63 65)⟩,⟨Z580,(R u113 Z2952 113),Z6436,Z580⟩,⟨(R (R u84 Z1021 84) u88 88),Z3326,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u39 Z1782 39),Z3799,(R u39 Z1782 39),(R u39 Z1782 39)⟩⟩,⟨⟨Z194,(R u49 Z2543 49),Z6080,Z194⟩,⟨(R u79 Z656 79),(R u127 Z3049 127),Z6592,(R u79 Z656 79)⟩,⟨(R u86 Z1122 86),Z3465,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z1896 u33 33) u38 38),Z3881,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z2647,Z6164,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨(R u79 Z742 79),Z3122,Z6684,(R u79 Z742 79)⟩,⟨Z1366,Z3613,Z1366,Z1366⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z5172 u42 42) u106 106),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩⟩,⟨⟨(R Z506 u90 90),(R u102 Z2787 102),Z6248,(R Z506 u90 90)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R u127 Z3249 127),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u96 (R u86 Z1540 86) 96),Z3719,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨Z2242,(R (R Z5841 u42 42) u106 106),Z2242,Z2242⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11009 ok11009)
